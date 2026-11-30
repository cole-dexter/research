import sys,subprocess,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from build2 import build
k=int(sys.argv[1]); pres=sys.argv[2:]
here=os.path.dirname(os.path.abspath(__file__))
cert=os.path.join(here,"h%d.cert"%k)
with open(cert,"w") as f:
    r=subprocess.run([os.path.join(here,"g2"),"185","12","91","101","64","800"]+pres,stdout=f,stderr=subprocess.PIPE,text=True)
print(r.stderr.strip()); assert r.returncode==0
presets=[(int(p[1:]),p[0]=="+") for p in pres]
names=" ".join("p%d"%i for i in range(len(pres)))
red="OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1_H3_R1"
build(cert,"/home/user/open-math-agents/proofs/Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1.H%d.lean"%k,185,91,101,red,"OMA.W314C",
      "OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H3_R1.H%d"%k,
      "  intro c anchor red %s blue\n  exact OMA.W314C.sliced c anchor red %s blue\n"%(names,names),presets=presets)
