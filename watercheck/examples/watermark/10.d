goto 8 ;

res := 1000 + x * y;
goto ret;

a0 := readInt; if a0 < 124 then a0 := 0 else if a0 > 127 then a0 := 3 else a0 := a0 - 124;
a1 := readInt; if a1 < 124 then a1 := 0 else if a1 > 127 then a1 := 3 else a1 := a1 - 124;
a2 := readInt; if a2 < 124 then a2 := 0 else if a2 > 127 then a2 := 3 else a2 := a2 - 124;
a3 := readInt; if a3 < 124 then a3 := 0 else if a3 > 127 then a3 := 3 else a3 := a3 - 124;
a4 := readInt; if a4 < 124 then a4 := 0 else if a4 > 127 then a4 := 3 else a4 := a4 - 124;
b0 := readInt; if b0 < 124 then b0 := 0 else if b0 > 127 then b0 := 3 else b0 := b0 - 124;
b1 := readInt; if b1 < 124 then b1 := 0 else if b1 > 127 then b1 := 3 else b1 := b1 - 124;
b2 := readInt; if b2 < 124 then b2 := 0 else if b2 > 127 then b2 := 3 else b2 := b2 - 124;
b3 := readInt; if b3 < 124 then b3 := 0 else if b3 > 127 then b3 := 3 else b3 := b3 - 124;
b4 := readInt; if b4 < 124 then b4 := 0 else if b4 > 127 then b4 := 3 else b4 := b4 - 124;

s := 1000;
x := a0; y := b0; ret := 97; goto 4 ;
p1 := res;
x := a1; y := b1; ret := 108; goto 4 ;
p2 := res;
s := p1 + p2 - 1000;
x := a2; y := b2; ret := 120; goto 4 ;
p3 := res;
x := a3; y := b3; ret := 129; goto 4 ;
p4 := res;
x := a4; y := b4; ret := 140; goto 4 ;
p5 := res;
s := s + p3 + p4 + p5 - 3000;
ret := 0
