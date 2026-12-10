i := readInt; if i > 150000 then i := 150000 else i := i;
j := 100 - i;
repeat
  i := i + 1;
  j := j - 1
while i < 250000;
i := 1000;
j := 2000