goto 42 ;
res := 1;
repeat
  h := 260525;
  if 2*(h - 260524) <= e - 124 then
    (repeat
       h := h + 1
     while 2*(h - 260524) <= e - 124)
  else
    h := h;
  if e - 124 - 2*(h - 260525) = 1 then n := res * base else n := res;
  dst := &res; ret := 26; goto 122 ;
  if e > 125 then n := base * base else n := base;
  dst := &base; ret := 35; goto 122 ;
  e := h - 260525 + 124
while e > 124;
*out := res;
goto pret;
a := readInt; if a < 125 then a := 1 else if a > 154 then a := 30 else a := a - 124;
b := readInt; if b < 125 then b := 1 else if b > 154 then b := 30 else b := b - 124;
a := a + 124;
b := b + 124;
base := 66893; e := a; out := &pa; pret := 71; goto 4 ;
base := 66893; e := b; out := &pb; pret := 82; goto 4 ;
base := pb; e := a; out := &s1; pret := 91; goto 4 ;
base := pa; e := b; out := &s2; pret := 102; goto 4 ;
msg := 203066;
ok := 1;
if pa = 1 then
  ok := 0
else if pb = 1 then
  ok := 0
else if s1 = 1 then
  ok := 0
else
  (n := msg * s1; dst := &c; ret := 120; goto 122 );
goto 0;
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
goto ret