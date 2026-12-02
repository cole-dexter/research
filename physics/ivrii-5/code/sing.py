"""Helpers: push ideals to Singular."""
import subprocess, time
def run_singular(script, timeout=7200):
    t = time.time()
    r = subprocess.run(['Singular', '-q'], input=script + '\nquit;\n', capture_output=True, text=True, timeout=timeout)
    return r.stdout + r.stderr, time.time() - t
def ideal_script(varnames, polys, body, order='dp', char='0'):
    s = 'ring R=%s,(%s),%s;\noption(redSB);\n' % (char, ','.join(varnames), order)
    s += 'ideal I=\n' + ',\n'.join(str(p) for p in polys) + ';\n'
    return s + body
