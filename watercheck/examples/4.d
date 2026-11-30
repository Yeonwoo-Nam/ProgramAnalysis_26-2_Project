port := 12; len := 20; pos := 139;
fd := 11; xp := 0; i := &xp;
index := 15;
repeat
  len := len + port;
  pos := pos + *i;
  xp := *i + port + fd + 501;
  *i := *i + 260000;
  if pos < index then xp := xp * 2 else index := index - 1
while pos < index
(* [fd ↦ 11; i ↦ xp; index ↦ 14; len ↦ 32; port ↦ 12; pos ↦ 139; xp ↦ 260524] *)
