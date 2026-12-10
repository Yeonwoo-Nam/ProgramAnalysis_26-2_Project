goto 24;
if i = 0 then p := &m0
  else if i = 1 then p := &m1
  else if i = 2 then p := &m2
  else if i = 3 then p := &m3
  else if i = 4 then p := &m4
  else if i = 5 then p := &m5
  else if i = 6 then p := &m6
  else if i = 7 then p := &m7
  else p := &m8;
goto ret;
m0 := 87;
m1 := 105;
m2 := 107;
m3 := 105;
m4 := 112;
m5 := 101;
m6 := 100;
m7 := 105;
m8 := 97;
len := 9;
base := 65521;
key := 216005;
a := 1;
b := 0;
i := 0;
repeat
  ret := 60; goto 4;
  a := a + *p;
  if a >= base then a := a - base else a := a;
  b := b + a;
  if b >= base then b := b - base else b := b;
  adler := b * 65536 + a;
  tag := adler + key;
  i := i + 1
while i < len;
ok := adler = 300286872