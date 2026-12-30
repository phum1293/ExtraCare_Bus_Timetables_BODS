#!/usr/bin/env python3
"""Build departure times for chosen bus stops from BODS timetable data.

Usage:
  set BODS_API_KEY=your_key            (Windows: set / PowerShell: $env:BODS_API_KEY="...")
  export BODS_API_KEY=your_key         (Mac/Linux)
  python bods_timetables.py --config config.json --days 21

The key is read from the environment (or typed at a hidden prompt) and is never
written to any file. Output: bods_data.js (read by the departure board page).
Standard library only (Python 3.9+).
"""
import time, argparse, csv, urllib.error, datetime as dt, getpass, io, json, os, re, sys, urllib.parse, urllib.request, zipfile
import xml.etree.ElementTree as ET

API = "https://data.bus-data.dft.gov.uk/api/v1/dataset/"
NAPTAN = "https://naptan.api.dft.gov.uk/v1/access-nodes?dataFormat=csv"

# ---------- bank holidays (England & Wales) ----------
def easter(y):
    a=y%19;b=y//100;c=y%100;d=b//4;e=b%4;f=(b+8)//25;g=(b-f+1)//3;h=(19*a+b-d-g+15)%30
    i=c//4;k=c%4;l=(32+2*e+2*i-h-k)%7;m=(a+11*h+22*l)//451;mo=(h+l-7*m+114)//31;da=(h+l-7*m+114)%31+1
    return dt.date(y,mo,da)
def nth_weekday(y,mo,wd,n):
    d=dt.date(y,mo,1); d+=dt.timedelta((wd-d.weekday())%7); return d+dt.timedelta(7*(n-1))
def last_weekday(y,mo,wd):
    d=dt.date(y,mo+1,1)-dt.timedelta(1) if mo<12 else dt.date(y,12,31)
    return d-dt.timedelta((d.weekday()-wd)%7)
def bank_holidays(y):
    """Map TransXChange bank-holiday names -> dates for year y."""
    e=easter(y); H={}
    H["NewYearsDay"]=dt.date(y,1,1); H["GoodFriday"]=e-dt.timedelta(2); H["EasterMonday"]=e+dt.timedelta(1)
    H["MayDay"]=nth_weekday(y,5,0,1); H["SpringBank"]=last_weekday(y,5,0); H["LateSummerBankHolidayNotScotland"]=last_weekday(y,8,0)
    H["ChristmasDay"]=dt.date(y,12,25); H["BoxingDay"]=dt.date(y,12,26)
    H["ChristmasEve"]=dt.date(y,12,24); H["NewYearsEve"]=dt.date(y,12,31)
    # substitute ("holiday") days
    ny=H["NewYearsDay"]; H["NewYearsDayHoliday"]=ny+dt.timedelta(2 if ny.weekday()==5 else 1) if ny.weekday()>=5 else ny
    xd=H["ChristmasDay"]; bd=H["BoxingDay"]
    H["ChristmasDayHoliday"]=xd+dt.timedelta(2 if xd.weekday()==5 else 1) if xd.weekday()>=5 else xd
    if bd.weekday()>=5: H["BoxingDayHoliday"]=bd+dt.timedelta(2 if bd.weekday()==5 else 1)
    else: H["BoxingDayHoliday"]=bd
    if xd.weekday()==4 and bd.weekday()==5: H["BoxingDayHoliday"]=dt.date(y,12,28)
    return H
def all_bank_dates(y):
    H=bank_holidays(y); return {H[k] for k in ("NewYearsDay","NewYearsDayHoliday","GoodFriday","EasterMonday","MayDay","SpringBank","LateSummerBankHolidayNotScotland","ChristmasDay","ChristmasDayHoliday","BoxingDay","BoxingDayHoliday")}
def bh_dates(name,y):
    H=bank_holidays(y)
    if name in ("AllBankHolidays","HolidayMondays","AllHolidaysExceptChristmas"):
        s=all_bank_dates(y)
        if name=="AllHolidaysExceptChristmas": s-={H["ChristmasDay"],H["ChristmasDayHoliday"],H["BoxingDay"],H["BoxingDayHoliday"]}
        if name=="HolidayMondays": s={d for d in s if d.weekday()==0}
        return s
    if name=="Christmas": return {H["ChristmasDay"],H["BoxingDay"],H["ChristmasDayHoliday"],H["BoxingDayHoliday"]}
    if name in ("DisplacementHolidays",): return {d for d in all_bank_dates(y) if d.weekday()==0 and d.month in (12,1)}
    if name in H: return {H[name]}
    return set()

# ---------- TransXChange parsing ----------
def strip_ns(root):
    for el in root.iter():
        if isinstance(el.tag,str) and "}" in el.tag: el.tag=el.tag.split("}",1)[1]
    return root
def txt(el,path,default=None):
    x=el.find(path); return x.text.strip() if x is not None and x.text else default
def dur(s):
    if not s: return 0
    m=re.fullmatch(r"P(?:\d+D)?T?(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?",s.strip())
    if not m: return 0
    h,mi,se=[int(x or 0) for x in m.groups()]; return h*3600+mi*60+se
def tsec(s):
    h,m,*r=[int(x) for x in s.split(":")]; return h*3600+m*60+(r[0] if r else 0)
def dparse(s): return dt.date.fromisoformat(s[:10]) if s else None
DOW={"Monday":0,"Tuesday":1,"Wednesday":2,"Thursday":3,"Friday":4,"Saturday":5,"Sunday":6}
def days_of_week(rdt):
    out=set()
    dw=rdt.find("DaysOfWeek") if rdt is not None else None
    if dw is None: return None
    for c in dw:
        n=c.tag
        if n in DOW: out.add(DOW[n])
        elif n=="MondayToFriday": out|={0,1,2,3,4}
        elif n=="MondayToSaturday": out|={0,1,2,3,4,5}
        elif n=="MondayToSunday": out|=set(range(7))
        elif n=="Weekend": out|={5,6}
        elif n=="NotSaturday": out|={0,1,2,3,4,6}
        elif n=="HolidaysOnly": out|=set()   # handled by bank holiday rules
    return out

def date_ranges(el):
    ds=[]
    for r in el.findall("DateRange"):
        s,e=dparse(txt(r,"StartDate")),dparse(txt(r,"EndDate"))
        if s and e: ds.append((s,e))
    return ds
def in_ranges(d,rs): return any(s<=d<=e for s,e in rs)

class Profile:
    def __init__(self,op,orgs):
        self.dow=None; self.hol_only=False; self.sp_on=[];self.sp_off=[];self.bh_on=set();self.bh_off=set()
        self.bh_on_names=[];self.bh_off_names=[]; self.org_on=[];self.org_off=[];self.orgs=orgs;self.org_dow_only=False
        if op is None: return
        rd=op.find("RegularDayType")
        if rd is not None:
            self.dow=days_of_week(rd); self.hol_only=rd.find("HolidaysOnly") is not None
        so=op.find("SpecialDaysOperation")
        if so is not None:
            d=so.find("DaysOfOperation"); n=so.find("DaysOfNonOperation")
            if d is not None: self.sp_on=date_ranges(d)
            if n is not None: self.sp_off=date_ranges(n)
        bo=op.find("BankHolidayOperation")
        if bo is not None:
            for tag,lst in (("DaysOfOperation",self.bh_on_names),("DaysOfNonOperation",self.bh_off_names)):
                x=bo.find(tag)
                if x is not None: lst.extend(c.tag for c in x)
        sd=op.find("ServicedOrganisationDayType")
        if sd is not None:
            for tag,lst in (("DaysOfOperation",self.org_on),("DaysOfNonOperation",self.org_off)):
                x=sd.find(tag)
                if x is not None:
                    for t in ("WorkingDays","Holidays"):
                        for w in x.findall(t):
                            for ref in w.findall("ServicedOrganisationRef"): lst.append((t,ref.text.strip()))
    def runs(self,d):
        y=d.year
        for r in (self.sp_off,):
            if in_ranges(d,r): return False
        if in_ranges(d,self.sp_on): return True
        offs=set()
        for n in self.bh_off_names: offs|=bh_dates(n,y)
        if d in offs: return False
        ons=set()
        for n in self.bh_on_names: ons|=bh_dates(n,y)
        if d in ons: return True
        if self.hol_only and not ons: return False
        # serviced organisations (school terms)
        def org_hit(lst):
            for kind,ref in lst:
                o=self.orgs.get(ref)
                if o is None: continue
                if in_ranges(d,o.get(kind,[])): return True
            return False
        if self.org_off and org_hit(self.org_off): return False
        if self.org_on and not org_hit(self.org_on): return False
        if self.dow is None: return False if (self.hol_only or self.bh_on_names or self.sp_on) else True
        return d.weekday() in self.dow

def parse_file(xml_bytes,wanted):
    """Return {(atco,date)->[(line,dest,seconds)]} builder inputs for the wanted stops."""
    root=strip_ns(ET.fromstring(xml_bytes))
    names={}
    for s in root.findall("StopPoints/AnnotatedStopPointRef"): names[txt(s,"StopPointRef")]=txt(s,"CommonName")
    orgs={}
    for so in root.findall("ServicedOrganisations/ServicedOrganisation"):
        code=txt(so,"OrganisationCode"); o={}
        for tag in ("WorkingDays","Holidays"):
            x=so.find(tag); o[tag]=date_ranges(x) if x is not None else []
        orgs[code]=o
    sections={}
    for sec in root.findall("JourneyPatternSections/JourneyPatternSection"):
        links=[]
        for l in sec.findall("JourneyPatternTimingLink"):
            links.append(dict(frm=txt(l,"From/StopPointRef"),to=txt(l,"To/StopPointRef"),run=dur(txt(l,"RunTime")),
                              fw=dur(txt(l,"From/WaitTime")),tw=dur(txt(l,"To/WaitTime"))))
        sections[sec.get("id")]=links
    services={}
    for sv in root.findall("Services/Service"):
        code=txt(sv,"ServiceCode"); op=sv.find("OperatingPeriod")
        per=(dparse(txt(op,"StartDate")) if op is not None else None, dparse(txt(op,"EndDate")) if op is not None else None)
        lines={l.get("id"):txt(l,"LineName") for l in sv.findall("Lines/Line")}
        jps={}
        for jp in sv.findall("StandardService/JourneyPattern"):
            jps[jp.get("id")]=dict(secs=[x.text.strip() for x in jp.findall("JourneyPatternSectionRefs")],
                                   dest=txt(jp,"DestinationDisplay") or txt(sv,"StandardService/Destination"),
                                   direction=txt(jp,"Direction"))
        services[code]=dict(period=per,lines=lines,jps=jps,prof=Profile(sv.find("OperatingProfile"),orgs))
    out=[]  # (atco, line, dest, date, seconds)
    for vj in root.findall("VehicleJourneys/VehicleJourney"):
        sv=services.get(txt(vj,"ServiceRef"));
        if not sv: continue
        jp=sv["jps"].get(txt(vj,"JourneyPatternRef"))
        if not jp: continue
        line=sv["lines"].get(txt(vj,"LineRef")) or next(iter(sv["lines"].values()),"?")
        links=[l for r in jp["secs"] for l in sections.get(r,[])]
        if not any((l["frm"] in wanted or l["to"] in wanted) for l in links): continue
        dep=tsec(txt(vj,"DepartureTime","00:00:00"))
        t=dep; seq=[]
        for i,l in enumerate(links):
            if i==0: t+=l["fw"]; seq.append([l["frm"],t,t])
            else: seq[-1][2]=t   # departure after wait handled below
            t+=l["run"]; seq.append([l["to"],t,t+l["tw"]]); t+=l["tw"]
        prof=sv["prof"]
        if vj.find("OperatingProfile") is not None:
            prof=Profile(vj.find("OperatingProfile"),orgs); base=sv["prof"]
            # a journey that does not mention bank holidays / special days inherits the service's rules
            if not prof.bh_on_names and not prof.bh_off_names: prof.bh_on_names,prof.bh_off_names=base.bh_on_names,base.bh_off_names
            if not prof.sp_on and not prof.sp_off: prof.sp_on,prof.sp_off=base.sp_on,base.sp_off
            if prof.dow is None and not prof.hol_only: prof.dow,prof.hol_only=base.dow,base.hol_only
        per=sv["period"]
        for atco,arr,depart in seq:
            if atco not in wanted: continue
            out.append((atco,line,jp["dest"] or "",prof,per,depart))
    return out,names

# ---------- BODS fetching ----------
RETRY_DELAYS=[5,20,60]   # seconds to wait before each retry of a failed request
def http(url,key=None,binary=False):
    """GET a URL. The key is sent as BODS's api_key parameter and also as a Token header.
    Errors are re-raised WITHOUT the key so nothing secret is ever printed."""
    full=url
    if key and "bus-data.dft.gov.uk" in url:
        full=url+("&" if "?" in url else "?")+urllib.parse.urlencode({"api_key":key})
    hdr={"User-Agent":"bods-board/1.0"}
    if key and "bus-data.dft.gov.uk" in url: hdr["Authorization"]="Token "+key
    req=urllib.request.Request(full,headers=hdr)
    delays=RETRY_DELAYS
    for attempt in range(len(delays)+1):
        try:
            with urllib.request.urlopen(req,timeout=120) as r:
                b=r.read(); return b if binary else b.decode("utf-8","replace")
        except urllib.error.HTTPError as e:
            body=e.read()[:300].decode("utf-8","replace")
            err=RuntimeError("HTTP %s from %s -- %s"%(e.code,url.split("?")[0],body))
            retry=e.code in (429,500,502,503,504)
        except urllib.error.URLError as e:
            err=RuntimeError("Network problem for %s -- %s"%(url.split("?")[0],e.reason)); retry=True
        except (TimeoutError,ConnectionError,OSError) as e:
            err=RuntimeError("Network problem for %s -- %s"%(url.split("?")[0],type(e).__name__)); retry=True
        if not retry or attempt==len(delays): raise err from None
        print("  (attempt %d failed: %s -- retrying in %ds)"%(attempt+1,str(err)[:90],delays[attempt]),flush=True)
        time.sleep(delays[attempt])
def list_datasets(key,searches,admin_areas,noc):
    seen={}
    queries=[]
    for s in searches: queries.append({"search":s})
    for a in admin_areas: queries.append({"adminArea":a})
    for n in noc: queries.append({"noc":n})
    if not queries: queries=[{}]
    for q in queries:
        url=API+"?"+urllib.parse.urlencode(q|{"status":"published","limit":100})
        while url:
            j=json.loads(http(url,key))
            for d in j.get("results",[]): seen[d["id"]]=d
            url=j.get("next")
    return list(seen.values())
def xml_blobs(data):
    if data[:2]==b"PK":
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            for n in z.namelist():
                if n.lower().endswith(".xml"): yield n,z.read(n)
    else: yield "dataset.xml",data
def naptan_map(key=None):
    raw=http(NAPTAN,None,True).decode("utf-8-sig","replace"); m={}
    for r in csv.DictReader(io.StringIO(raw)):
        c=(r.get("NaptanCode") or r.get("NaPTANCode") or "").strip().upper(); a=(r.get("ATCOCode") or "").strip()
        if c and a: m[c]=a
    return m

def main():
    ap=argparse.ArgumentParser(); ap.add_argument("--config",default="config.json"); ap.add_argument("--days",type=int,default=21)
    ap.add_argument("--from",dest="start"); ap.add_argument("--out",default="bods_data.js"); ap.add_argument("--keep-xml",help="folder to cache downloaded files")
    ap.add_argument("--offline",help="folder of already downloaded XML/zip files (no key needed)")
    a=ap.parse_args()
    cfg=json.load(open(a.config,encoding="utf-8"))
    stops={s["code"].upper():s for s in cfg["stops"]}
    key=os.environ.get("BODS_API_KEY") or (None if a.offline else getpass.getpass("BODS API key (hidden): ").strip())
    if key:
        key=key.strip().strip('"').strip("'").strip()
        print("Key received: %d characters (BODS keys are normally 40)."%len(key))
    nmap={}
    need=[c for c,s in stops.items() if not s.get("atco")]
    if need and not a.offline:
        print("Looking up stop codes in NaPTAN..."); nmap=naptan_map()
    atco={}
    for c,s in stops.items():
        v=s.get("atco") or nmap.get(c)
        if not v: print("!! no ATCO code found for",c,"- add \"atco\" in config.json"); continue
        atco[v]=c
    wanted=set(atco)
    print('Looking for stops:',', '.join('%s=%s'%(c,a) for a,c in atco.items()))
    rawhits={a:0 for a in wanted}; nxml=0; nres=0; skipped=0
    files=[]
    if a.offline:
        for fn in sorted(os.listdir(a.offline)):
            p=os.path.join(a.offline,fn); files.append((fn,open(p,"rb").read()))
    else:
        ds=list_datasets(key,cfg.get("search",[]),cfg.get("admin_areas",[]),cfg.get("noc",[]))
        print(len(ds),"datasets matched. Downloading...")
        for d in ds: print("   dataset",d.get("id"),"|",d.get("operatorName"),"|",str(d.get("name"))[:50],"|",d.get("status"),"| modified",d.get("modified"))
        for d in ds:
            url=d.get("url") or d.get("dataset_url")
            try: data=http(url,key,True)
            except Exception as e: print("  skip",d.get("id"),d.get("name"),e); skipped+=1; continue
            if a.keep_xml:
                os.makedirs(a.keep_xml,exist_ok=True); open(os.path.join(a.keep_xml,f"{d['id']}.bin"),"wb").write(data)
            files.append((str(d.get("id")),data))
    start=dt.date.fromisoformat(a.start) if a.start else dt.date.today()
    dates=[start+dt.timedelta(i) for i in range(a.days)]
    recs={}
    for fn,data in files:
        for name,xml in xml_blobs(data):
            nxml+=1
            for a_ in wanted: rawhits[a_]+=xml.count(a_.encode())
            try: res,_=parse_file(xml,wanted)
            except Exception as e: print("  could not read",fn,name,e); continue
            nres+=len(res)
            if res: print('  stop calls matched in dataset',fn,':',len(res),'lines',sorted({r[1] for r in res}))
            for at,line,dest,prof,per,depart in res:
                for d in dates:
                    if per[0] and d<per[0]: continue
                    if per[1] and d>per[1]: continue
                    # journeys after midnight belong to the service day before
                    for off in (0,1):
                        sd=d-dt.timedelta(off)
                        if off==1:
                            if depart<86400: continue
                            if not prof.runs(sd): continue
                            s=depart-86400; ov=True; day=d
                        else:
                            if not prof.runs(d): continue
                            if depart>=86400: continue  # handled as overnight on next date
                            s=depart; ov=False; day=d
                        hh,mm=s//3600,(s%3600)//60
                        recs[(atco[at],line,dest,day.isoformat(),f"{hh:02d}:{mm:02d}",ov)]=1
    if skipped: print("WARNING: %d dataset(s) could NOT be downloaded, so some services may be missing."%skipped)
    print("Checked %d XML file(s)."%nxml)
    for a_,n in rawhits.items(): print("  stop %s (%s): appears %d time(s) in the raw data"%(atco[a_],a_,n))
    print("Stop calls matched before date filtering:",nres)
    rows=[dict(code=k[0],route=k[1],destination=k[2],date=k[3],time=k[4],overnight=k[5]) for k in sorted(recs,key=lambda k:(k[3],k[4],k[0],k[1]))]
    meta=dict(generated=dt.datetime.now().isoformat(timespec="minutes"),from_=dates[0].isoformat(),to=dates[-1].isoformat(),count=len(rows),skipped=skipped)
    if not rows and os.path.exists(a.out):
        # Safety: never replace a good file with an empty one.
        try:
            prev=json.loads(open(a.out,encoding="utf-8").read().split("=",1)[1].rstrip().rstrip(";"))
            if prev.get("records") and prev["meta"]["to"]>=dates[0].isoformat():
                print("WARNING: no departures found this run. KEEPING the existing",a.out,"(%d departures, covers up to %s)."%(len(prev["records"]),prev["meta"]["to"]))
                return
        except Exception as e:
            print("Could not read the existing file to protect it:",e)
    with open(a.out,"w",encoding="utf-8") as f: f.write("window.BODS_DATA="+json.dumps(dict(meta=meta,records=rows),separators=(",",":"))+";\n")
    print("Wrote",a.out,"with",len(rows),"departures for",dates[0],"to",dates[-1])
if __name__=="__main__":
    try: main()
    except RuntimeError as e:
        print("\nERROR:",e)
        if "401" in str(e): print("BODS rejected the key. Check: it is the full key from your BODS account page (Settings > API key), no spaces or quotes, and your BODS account email is verified.")
        sys.exit(1)
