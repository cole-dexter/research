import subprocess,json,time
dep={'a195204':70519,'a369802':69862,'a365093':69684,'a054394':71343,'a329512':73873,'a353657':78169,'a293559':77377,'a335571':77635,'a284790':77349,'a335435':77634,'a339054':79453,'a339053':79454,'a338615':77640,'a386915':78820,'a386257':78826,'a347769':79034,'a385591':78825,'a186232':80269,'a342645':80620,'a293756':81069,'a228781':81627,'a290694':81711,'a244009':75482}
for a,n in dep.items():
    r=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q=repo:lefttosolve2/open-math-agents is:pr in:title oeis-{a}','--jq','[.items[] | "\\(.number):\\(.state):\\(.user.login)"] | join(" ")'],capture_output=True,text=True)
    s=r.stdout.strip()
    flag='' if f'{n}:open' in s else '  <-- STATEMENT NOT OPEN'
    print(f'{a} stmt#{n} | {s}{flag}',flush=True)
    time.sleep(2.1)
