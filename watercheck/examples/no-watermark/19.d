goto 16 ;
res := 1000 + x + x;
if res > 1009 then res := res - 9 else res := res;
goto ret;
res := 1000 + x * y;
goto ret;
n := readInt; if n < 126 then n := 2 else if n > 128 then n := 4 else n := n - 124;
w0 := readInt; if w0 < 124 then w0 := 0 else if w0 > 127 then w0 := 3 else w0 := w0 - 124;
w1 := readInt; if w1 < 124 then w1 := 0 else if w1 > 127 then w1 := 3 else w1 := w1 - 124;
w2 := readInt; if w2 < 124 then w2 := 0 else if w2 > 127 then w2 := 3 else w2 := w2 - 124;
w3 := readInt; if w3 < 124 then w3 := 0 else if w3 > 127 then w3 := 3 else w3 := w3 - 124;
d0 := readInt; if d0 < 124 then d0 := 0 else if d0 > 133 then d0 := 9 else d0 := d0 - 124;
d1 := readInt; if d1 < 124 then d1 := 0 else if d1 > 133 then d1 := 9 else d1 := d1 - 124;
d2 := readInt; if d2 < 124 then d2 := 0 else if d2 > 133 then d2 := 9 else d2 := d2 - 124;
d3 := readInt; if d3 < 124 then d3 := 0 else if d3 > 133 then d3 := 9 else d3 := d3 - 124;
d4 := readInt; if d4 < 124 then d4 := 0 else if d4 > 133 then d4 := 9 else d4 := d4 - 124;
base := 260478;
x := d3; ret := 103; goto 4 ;
e3 := res;
x := d1; ret := 112; goto 4 ;
e1 := res;
s := base + d0 + d2 + d4 + e1 + e3 - 2000;
t := s - base + 1000;
if t >= 1010 then
  (repeat
     t := t - 10
   while t >= 1010)
else
  t := t;
valid := t = 1000;
a0 := readInt; if a0 < 186 then a0 := 62 else if a0 > 224 then a0 := 100 else a0 := a0 - 124;
a1 := readInt; if a1 < 186 then a1 := 62 else if a1 > 224 then a1 := 100 else a1 := a1 - 124;
a2 := readInt; if a2 < 186 then a2 := 62 else if a2 > 224 then a2 := 100 else a2 := a2 - 124;
a3 := readInt; if a3 < 186 then a3 := 62 else if a3 > 224 then a3 := 100 else a3 := a3 - 124;
x := a0; y := w0; ret := 166; goto 12 ;
p0 := res;
x := a1; y := w1; ret := 175; goto 12 ;
p1 := res;
x := a2; y := w2; ret := 186; goto 12 ;
p2 := res;
x := a3; y := w3; ret := 195; goto 12 ;
p3 := res;
tot := p0 + p1 + p2 + p3 - 3000;
soff := 260423;
p := &a0; *p := *p + soff;
p := &a1; *p := *p + soff;
p := &a2; *p := *p + soff;
p := &a3; *p := *p + soff;
n := n + 124;
off := 260525;
m := 124;
repeat
  x := 125;
  repeat
    y := x + off - 124;
    x := x * 2 - 124
  while 2*x <= n - 2*m + 372;
  m := m + y - off
while 2*m < n + 124;
i := n + 875;
repeat
  j := 1000;
  repeat
    if      j = 1000 then (p := &a0; q := &a1)
    else if j = 1001 then (p := &a1; q := &a2)
    else                  (p := &a2; q := &a3);
    if *p > *q then
      (tmp := *p; *p := *q; *q := tmp)
    else
      j := j;
    j := j + 1
  while j < i;
  i := i - 1
while i > 1000;
if m = 125 then p := &a0 else p := &a1;
med := *p - soff;
tag := 495;
if t > 1000 then
  (k := 1000;
   repeat
     r := tag * 2104;
     mret := 287; goto 318 ;
     tag := r;
     k := k + 1
   while k < t)
else
  tag := tag;
b0 := 0; b1 := 0; b2 := 0; b3 := 0;
if tag < 65101 then
  (p := &b0; *p := 1000 + med)
else if tag < 130201 then
  (p := &b1; *p := 1000 + med)
else if tag < 195301 then
  (p := &b2; *p := 1000 + med)
else
  (p := &b3; *p := 1000 + med);
goto 0;
if r >= 533301248 then r := r - 533301248 else r := r;
if r >= 266650624 then r := r - 266650624 else r := r;
if r >= 133325312 then r := r - 133325312 else r := r;
if r >= 66662656 then r := r - 66662656 else r := r;
if r >= 33331328 then r := r - 33331328 else r := r;
if r >= 16665664 then r := r - 16665664 else r := r;
if r >= 8332832 then r := r - 8332832 else r := r;
if r >= 4166416 then r := r - 4166416 else r := r;
if r >= 2083208 then r := r - 2083208 else r := r;
if r >= 1041604 then r := r - 1041604 else r := r;
if r >= 520802 then r := r - 520802 else r := r;
if r >= 260401 then r := r - 260401 else r := r;
goto mret