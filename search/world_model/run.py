"""Runs every job in order. Safe to stop with Ctrl-C and start again: finished jobs are skipped. Log: results.log"""
import os, sys, time, traceback, torch
os.chdir(os.path.dirname(os.path.abspath(__file__)))
import check
from train import train, device
SCALE = float(sys.argv[1]) if len(sys.argv) > 1 else 1.
BIG = dict(c=32, h=512, batch=96)
JOBS = [('near3', 30, dict(k=3, near=1., **BIG)),   # judgement 1: can it hold the pendulum near upright?
        ('mix3', 90, dict(k=3, near=.5, **BIG)),    # judgement 2: can it also swing up?
        ('mix1', 30, dict(k=1, near=.5, **BIG))]    # one picture only, for the comparison


def log(s):
    s = time.strftime('%H:%M:%S ') + str(s); print(s, flush=True); open('results.log', 'a').write(s + '\n')


log(f'start: torch {torch.__version__}, device {device()}')
if not os.path.exists('selftest.ok'):
    check.QUICK = 50; train('selftest', .3, k=3, near=.5, log=log, **BIG); check.report('selftest', log=lambda s: None); check.QUICK = 1
    open('selftest.ok', 'w').write('ok'); log('self-test passed')
for name, minutes, kw in JOBS:
    if os.path.exists(name + '.done'): continue
    try:
        if not os.path.exists(name + '.trained'): train(name, minutes * SCALE, log=log, **kw); open(name + '.trained', 'w').write('ok')
        check.report(name, log=log); open(name + '.done', 'w').write('ok')
    except Exception: log(name + ' failed\n' + traceback.format_exc())
log('all jobs finished')
