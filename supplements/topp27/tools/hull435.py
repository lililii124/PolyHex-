"""Supply the explicit real scalar argument in the new Mathlib convex hull API."""
import json, re
from pathlib import Path
groups=json.loads(Path(__file__).with_name('groups435.json').read_bytes())
late={n for g,ns in groups.items() if g.startswith('PolyHexPart') and int(g[11:])>=9 for n in ns}
def update(n,s):
 if n not in late:return s
 for m in reversed(list(re.finditer(r'\.is(?:Closed|Compact)_convexHull\b',s))):
  i=m.start()
  if s[i-2:i]=='|>':
   s=s[:m.end()]+' ℝ'+s[m.end():]
   continue
  if s[i-1]!=')':raise ValueError((n,s[i-25:i+40]))
  k=0
  for j in range(i-1,-1,-1):
   if s[j] == ')':k+=1
   elif s[j]=='(':k-=1
   if k==0:break
  s=s[:j]+'('+s[j:m.end()]+' ℝ)'+s[m.end():]
 return s
