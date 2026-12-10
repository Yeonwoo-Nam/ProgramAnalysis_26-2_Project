n := readInt; if n < 125 then n := 125 else if n > 1124 then n := 1124 else n := n;
m := 124;
repeat
  x := 125;
  repeat
    y := x + 260401;
    x := x * 2 - 124
  while 2*x <= n - 2*m + 372;
  m := m + y - 260525
while 2*m < n + 124