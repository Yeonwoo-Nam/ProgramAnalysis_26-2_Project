c0 := readInt; if c0 < 124 then c0 := 0 else if c0 > 127 then c0 := 3 else c0 := c0 - 124;
c1 := readInt; if c1 < 124 then c1 := 0 else if c1 > 127 then c1 := 3 else c1 := c1 - 124;
c2 := readInt; if c2 < 124 then c2 := 0 else if c2 > 127 then c2 := 3 else c2 := c2 - 124;
c3 := readInt; if c3 < 124 then c3 := 0 else if c3 > 127 then c3 := 3 else c3 := c3 - 124;
c0 := c0 + 1000; c1 := c1 + 1000; c2 := c2 + 1000; c3 := c3 + 1000;
s0 := 0; s1 := 0; s2 := 0; s3 := 0;
k := 1000;
repeat
  if k = 1000 then c := c0 else if k = 1001 then c := c1 else if k = 1002 then c := c2 else c := c3;
  if c = 1000 then key := 2728
  else if c = 1001 then key := 128307
  else if c = 1002 then key := 77318
  else key := 212140;
  r := key * 160937;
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
  h := r;
  if h < 65101 then
    (p := &s0; *p := h)
  else if h < 130201 then
    (p := &s1; *p := h - 65101)
  else if h < 195301 then
    (p := &s2; *p := h - 130201)
  else
    (p := &s3; *p := h - 195301);
  k := k + 1
while k < 1004