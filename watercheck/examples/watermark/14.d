a := readInt; if a < 125 then a := 1 else if a > 154 then a := 30 else a := a - 124;
b := readInt; if b < 125 then b := 1 else if b > 154 then b := 30 else b := b - 124;
d0 := readInt; if d0 < 124 then d0 := 0 else if d0 > 133 then d0 := 9 else d0 := d0 - 124;
d1 := readInt; if d1 < 124 then d1 := 0 else if d1 > 133 then d1 := 9 else d1 := d1 - 124;
d2 := readInt; if d2 < 124 then d2 := 0 else if d2 > 133 then d2 := 9 else d2 := d2 - 124;
d3 := readInt; if d3 < 124 then d3 := 0 else if d3 > 133 then d3 := 9 else d3 := d3 - 124;
a := a + 124;
b := b + 124;
x := d1; ret := 59; goto 272 ;
u1 := v;
x := d3; ret := 68; goto 272 ;
u3 := v;
s := 260487 + d0 + d2 + u1 + u3 - 2000;
t := s - 260487 + 1000;
if t >= 1010 then
  (repeat
     t := t - 10
   while t >= 1010)
else
  t := t;
if t = 1000 then d4 := 0 else d4 := 1010 - t;
x := d0; y := 1; ret := 91; goto 280 ;
w0 := w;
x := d1; y := 2; ret := 102; goto 280 ;
w1 := w;
x := d2; y := 3; ret := 112; goto 280 ;
w2 := w;
half := w0 + w1 + w2 - 2000;
x := d3; y := 4; ret := 124; goto 280 ;
w3 := w;
x := d4; y := 5; ret := 133; goto 280 ;
w4 := w;
mac := half + w3 + w4 - 2000;
d0 := d0 + 1000;
d1 := d1 + 1000;
d2 := d2 + 1000;
d3 := d3 + 1000;
d4 := d4 + 1000;
x := 0;
y := 0;
s := 0;
t := 0;
base := 66893; e := a; out := &pa; pret := 165; goto 284 ;
base := 66893; e := b; out := &pb; pret := 176; goto 284 ;
base := pb; e := a; out := &s1; pret := 185; goto 284 ;
base := pa; e := b; out := &s2; pret := 196; goto 284 ;
if pa = 1 then
  ok := 0
else if pb = 1 then
  ok := 0
else if s1 = 1 then
  ok := 0
else
  ok := 1;
if ok = 0 then goto 0 else ok := ok;
msg := 203066;
n := msg * s1; dst := &c; mret := 217; goto 322 ;
n := s2 * 66893; dst := &kc; mret := 226; goto 322 ;
t0 := 260401;
t1 := 260401;
t2 := 260401;
t3 := 260401;
hv := c;
if hv < 65101 then
  (p := &t0; *p := *p + hv)
else if hv < 130201 then
  (p := &t1; *p := *p + hv - 66823)
else if hv < 195301 then
  (p := &t2; *p := *p + hv - 136114)
else
  (p := &t3; *p := *p + hv - 203003);
hv := kc;
if hv < 65101 then
  (p := &t0; *p := *p + hv)
else if hv < 130201 then
  (p := &t1; *p := *p + hv - 66823)
else if hv < 195301 then
  (p := &t2; *p := *p + hv - 136114)
else
  (p := &t3; *p := *p + hv - 203003);
goto 0;
v := 1000 + x + x;
if v > 1009 then v := v - 9 else v := v;
goto ret;
w := 1000 + x * y;
goto ret;
res := 1;
repeat
  h := 260510;
  if 2*(h - 260509) <= e - 124 then
    (repeat
       h := h + 1
     while 2*(h - 260509) <= e - 124)
  else
    h := h;
  if e - 124 - 2*(h - 260510) = 1 then n := res * base else n := res;
  dst := &res; mret := 305; goto 322 ;
  if e > 125 then n := base * base else n := base;
  dst := &base; mret := 315; goto 322 ;
  e := h - 260510 + 124
while e > 124;
*out := res;
goto pret;
r := n;
if r >= 260401 then
  (repeat
     d := 260401;
     if d + d <= r then
       (repeat
          d := d + d
        while d + d <= r)
     else
       d := d;
     r := r - d
   while r >= 260401)
else
  r := r;
*dst := r;
goto mret