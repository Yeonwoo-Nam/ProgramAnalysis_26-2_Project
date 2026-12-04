goto 8 ;

res := 1000 + x * y;
goto ret;

n := readInt; if n < 126 then n := 2 else if n > 128 then n := 4 else n := n - 124;
a0 := readInt; if a0 < 186 then a0 := 62 else if a0 > 224 then a0 := 100 else a0 := a0 - 124;
a1 := readInt; if a1 < 186 then a1 := 62 else if a1 > 224 then a1 := 100 else a1 := a1 - 124;
a2 := readInt; if a2 < 186 then a2 := 62 else if a2 > 224 then a2 := 100 else a2 := a2 - 124;
a3 := readInt; if a3 < 186 then a3 := 62 else if a3 > 224 then a3 := 100 else a3 := a3 - 124;
w0 := readInt; if w0 < 124 then w0 := 0 else if w0 > 129 then w0 := 5 else w0 := w0 - 124;
w1 := readInt; if w1 < 124 then w1 := 0 else if w1 > 129 then w1 := 5 else w1 := w1 - 124;
w2 := readInt; if w2 < 124 then w2 := 0 else if w2 > 129 then w2 := 5 else w2 := w2 - 124;
w3 := readInt; if w3 < 124 then w3 := 0 else if w3 > 129 then w3 := 5 else w3 := w3 - 124;

n := n + 124;

off := 260525;
m := 124;

x := a0; y := w0; ret := 93; goto 4 ;
r0 := res;
x := a1; y := w1; ret := 104; goto 4 ;
r1 := res;
lo := r0 + r1 - 1000;
x := a2; y := w2; ret := 116; goto 4 ;
r2 := res;
x := a3; y := w3; ret := 125; goto 4 ;
r3 := res;
tot := lo + r2 + r3 - 2000;

repeat
  x := 125;
  repeat
    y := x + off - 124;
    x := x * 2 - 124
  while 2*x <= n - 2*m + 372;
  m := m + y - off
while 2*m < n + 124;

i := n - 63;
repeat
  j := 62;
  repeat
    if      j = 62 then (p := &a0; q := &a1)
    else if j = 63 then (p := &a1; q := &a2)
    else                (p := &a2; q := &a3);
    if *p > *q then
      (t := *p; *p := *q; *q := t)
    else
      j := j;
    j := j + 1
  while j < i;
  i := i - 1
while i > 62;

if m = 125 then p := &a0 else p := &a1;
med := *p
