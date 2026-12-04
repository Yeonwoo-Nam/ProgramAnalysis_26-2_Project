goto 62 ;

res := 1000 + x + x;
if res > 1009 then res := res - 9 else res := res;
goto ret;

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
goto mret;

d0 := readInt; if d0 < 124 then d0 := 0 else if d0 > 133 then d0 := 9 else d0 := d0 - 124;
d1 := readInt; if d1 < 124 then d1 := 0 else if d1 > 133 then d1 := 9 else d1 := d1 - 124;
d2 := readInt; if d2 < 124 then d2 := 0 else if d2 > 133 then d2 := 9 else d2 := d2 - 124;
d3 := readInt; if d3 < 124 then d3 := 0 else if d3 > 133 then d3 := 9 else d3 := d3 - 124;

base := 260469;
q1 := 1000 + d1 + d3;
x := d0; ret := 103; goto 4 ;
p0 := res - 1000;
x := d2; ret := 112; goto 4 ;
p2 := res - 1000;
q2 := 1000 + p0 + p2;

d4 := readInt; if d4 < 124 then d4 := 0 else if d4 > 133 then d4 := 9 else d4 := d4 - 124;
x := d4; ret := 129; goto 4 ;
p4 := res - 1000;

s := base + (q1 - 1000) + (q2 - 1000) + p4;

d5 := readInt; if d5 < 124 then d5 := 0 else if d5 > 133 then d5 := 9 else d5 := d5 - 124;
s := s + d5;

t := s - base + 1000;
if t >= 1010 then
  (repeat
     t := t - 10
   while t >= 1010)
else
  t := t;
valid := t = 1000;

tag := 495;
if t > 1000 then
  (k := 1000;
   repeat
     r := tag * 2104;
     mret := 165; goto 12 ;
     tag := r;
     k := k + 1
   while k < t)
else
  tag := tag
