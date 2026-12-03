"""Compare an independent recount (recount.c output) with the authors' released data
for arXiv:2611.10969v1.

Usage: python compare_with_authors.py recount.csv <authors_data_dir>
<authors_data_dir> is the data/ folder of github.com/yairchn/ca_lifelike_rulespace
(commit ec3757a9), holding still_life_enumeration.parquet and oscillator_enumeration.csv.
The two files number rules differently (rule_id), so everything is joined on B_mask and S_mask.
Needs pandas and pyarrow."""
import os
import sys
import pandas as pd

mine = pd.read_csv(sys.argv[1])
d = os.path.join(sys.argv[2], '')
sl = pd.read_parquet(d + 'still_life_enumeration.parquet')
osc = pd.read_csv(d + 'oscillator_enumeration.csv')
m = (mine.merge(sl[['B_mask', 'S_mask', 'still_life_orbits', 'oscillator2_orbits', 'has_unstable_vacuum']],
                on=['B_mask', 'S_mask'])
         .merge(osc[['B_mask', 'S_mask', 'Omega', 'Omega_2', 'min_period_osc']], on=['B_mask', 'S_mask']))
assert len(m) == 2**18
b0 = (m.B_mask & 1) == 1
fmt = lambda b, s: 'B' + ''.join(str(i) for i in range(9) if b >> i & 1) + '/S' + ''.join(str(i) for i in range(9) if s >> i & 1)

def line(name, rules):
    print(f'{name:<44} {rules.sum():>7,} rules, {m.B_mask[rules].nunique():>3} birth sets')

print('Authors\' data')
line('  still_life_orbits > 0', m.still_life_orbits > 0)
line('  Omega > 0', m.Omega > 0)
print('Recount under the stated protocol')
line('  psi > 0', m.psi > 0)
line('  omega > 0', m.omega > 0)
line('  phi > 0', m.phi > 0)
line('  phi > 0 and omega > 0', (m.phi > 0) & (m.omega > 0))

print('\n1. Still lifes')
gap = (m.still_life_orbits > 0) & ~(m.psi > 0)
print('   rules with still lifes in the data but not in the recount:', gap.sum(),
      '| all contain 0 in B:', bool(b0[gap].all()),
      '| all flagged has_unstable_vacuum:', bool(m.has_unstable_vacuum[gap].all()))
print('   rules without 0 in B where (still_life_orbits > 0) != (psi > 0):',
      int(((m.still_life_orbits > 0) != (m.psi > 0))[~b0].sum()))

print('\n2. Oscillators')
nb = m[~b0]
print('   rules without 0 in B where Omega_2 != still_life_orbits + oscillator2_orbits:',
      int((nb.Omega_2 != nb.still_life_orbits + nb.oscillator2_orbits).sum()), 'of', len(nb))
extra = (m.Omega > 0) & ~(m.omega > 0)
print('   rules with Omega > 0 in the data but omega = 0 in the recount:', extra.sum(),
      f'({(extra & (m.psi > 0)).sum()} of them have a still life)')
print('   rules with omega > 0 in the recount but Omega = 0 in the data:', int(((m.omega > 0) & (m.Omega == 0)).sum()))
for _, r in m[extra & ~(m.psi > 0)].iterrows():
    print('   no still life, no oscillator in the recount, Omega > 0 in the data:',
          fmt(r.B_mask, r.S_mask), f'Omega={r.Omega} min_period_osc={r.min_period_osc}')

print('\n3. Birth-set nesting under the stated protocol')
P, O, L = (set(m.B_mask[m[c] > 0]) for c in ('phi', 'omega', 'psi'))
print(f'   |B_prop|={len(P)}, |B_osc|={len(O)}, |B_sl|={len(L)};',
      'B_prop <= B_osc:', P <= O, '| B_osc <= B_sl:', O <= L,
      '| B_sl - B_osc:', [fmt(b, 0).split('/')[0] for b in sorted(L - O)])
x = m[(m.phi > 0) & (m.omega == 0)]
print(f'   {len(x)} rules with phi > 0 and omega = 0:', ', '.join(fmt(b, s) for b, s in zip(x.B_mask, x.S_mask)))
