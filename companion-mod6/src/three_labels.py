"""Every ordered canonical table on three labels, including all orientations."""
from itertools import product
for i,word in enumerate(product("134",repeat=6)):
    a,b,c,d,e,f=word
    print(f"t{i:03} 3 3 0{a}{b} {c}0{d} {e}{f}0")
