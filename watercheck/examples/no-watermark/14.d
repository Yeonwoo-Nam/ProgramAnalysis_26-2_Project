i := readInt; if i > 150000 then i := 150000 else i := i;
i := 0 - i - 100000;
j := i + 2;
repeat
  i := i + 2;
  j := j + 2
while i < 100;
i := 1000;
j := 2000