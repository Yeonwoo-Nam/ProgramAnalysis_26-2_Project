open Watercheck
module B = Verified_bridge
module C = B.Core
module Z = B.Z

let z = Z.of_int
let width = z Sys.int_size
let ensure name b = if not b then failwith name
let parse text = Parser.prog Lexer.read (Lexing.from_string text)
let parse_file path =
  let ch = open_in path in
  Fun.protect ~finally:(fun () -> close_in ch)
    (fun () -> Parser.prog Lexer.read (Lexing.from_channel ch))
(* Certificate-specific tests use the ascending result; trace tests cover both modes. *)
let checked ?(narrow=false) ?widen_delay ?(residue_limit=32) ?(residue_delay=2) p =
  match B.analyze ~narrow ?widen_delay ~residue_limit ~residue_delay p with
  | C.Checked (i, _, _, _) -> i
  | Unknown -> failwith (B.reason ())
let entry p = C.Normal (z p.Syntax.Cmd.lbl)
let validates p i = C.check_invariant C.exact_width (C.compile4 (B.program p) C.End)
    (entry p) (C.variables (B.program p)) i
let numeric lo hi = C.restrict (C.word_top width) (C.IRange (Some (z lo), Some (z hi)))
let memory bindings = C.{env = List.fold_left (fun m (x,v) -> SMap.add x v m) SMap.empty bindings;
                         relational = RMap.empty}
let filtered a e b = C.abstract_filter width e b (Some a)
let numbers a x = match a with Some a -> (C.get a.C.env x).C.numbers
  | None -> C.bottom
let contains a x v = C.memb (numbers a x) (z v)
let interval a x = (numbers a x).C.vs.C.fi
let last xs = List.hd (List.rev xs)

(* Check the executable representation of every observed state, including all
   stored conditional pair constraints. The proof covers unobserved traces. *)
let covers vars a mem =
  List.for_all (fun x ->
    let c = C.get a.C.env x in
    match mem x with
    | None -> c.C.may_undef
    | Some (C.Int n) -> C.memb c.C.numbers n
    | Some (C.Loc y) -> List.mem y c.C.locations) vars &&
  List.for_all (fun ((x,y), d) -> match mem x, mem y with
    | Some (C.Int u), Some (C.Int v) ->
        C.smemb d.C.sum_info (Z.add u v) && C.smemb d.C.diff_info (Z.sub u v)
    | _ -> true) (C.RMap.elements a.C.relational)

let trace_test source inputs =
  let p = parse source in
  let cp = B.program p in
  let execution = C.execute (B.natural 1000) C.exact_width (C.compile cp C.End)
      (entry p, fun _ -> None) (List.map z inputs) in
  List.iter (fun narrow ->
    let i = checked ~narrow p in
    List.iter (fun (point, mem) ->
      let covered = match C.lookup_state i point with
        | None -> false | Some a -> covers (C.variables cp) a mem in
      ensure ("trace coverage: " ^ source ^ " at " ^ B.point point) covered)
      execution.C.execution_trace) [false; true]

let unit_tests () =
  let arithmetic =
    [ ("add above int max", Z.add, "4611686018427387903", "1", "4611686018427387904");
      ("add below int min", Z.add, "-4611686018427387904", "-1", "-4611686018427387905");
      ("subtract below int min", Z.sub, "-4611686018427387904", "1", "-4611686018427387905");
      ("wide subtraction returns to int", Z.sub, "4611686018427387904", "1", "4611686018427387903");
      ("two machine minima multiply exactly", Z.mul, "-4611686018427387904", "-4611686018427387904",
       "21267647932558653966460912964485513216");
      ("division of int min by -1", Z.div, "-4611686018427387904", "-1", "4611686018427387904");
      ("floor division with negative divisor", Z.div, "5", "-3", "-2");
      ("remainder with negative divisor", Z.modulo, "5", "-3", "-1");
      ("remainder with negative dividend", Z.modulo, "-5", "3", "1");
      ("gcd of int min and zero", Z.gcd, "-4611686018427387904", "0", "4611686018427387904") ]
  in
  List.iter (fun (name, op, lhs, rhs, expected) ->
    let result = op (Z.of_string lhs) (Z.of_string rhs) in
    ensure name (Z.to_string result = expected)) arithmetic;
  let p = parse "x := 123" in
  let i = checked p in
  ensure "valid certificate" (validates p i);
  ensure "empty certificate" (not (validates p C.PMap.empty));
  ensure "missing entry" (not (validates p (C.put i (entry p) None)));
  ensure "missing successor" (not (validates p (C.put i C.End None)));
  ensure "corrupted successor" (not (validates p (C.put i C.End (C.initial ["x"]))));
  (* Widening counts distinct residues in each component independently. *)
  let residues xs ys = C.{vr={rleft=RS.RSet(List.map z xs);rright=RS.RSet(List.map z ys)};
                          vs=(word_top width).vs} in
  let upto n = List.init n Fun.id in
  let size = function C.RS.RAll -> None | C.RS.RSet xs -> Some(List.length xs) in
  let left = C.RS.RSet (List.map (fun n -> z (200+n)) (upto 65)) in
  let right = List.map (fun n -> z (500+n)) (upto 65) in
  let may_sum rs = C.sum_residue_possible (z 2389) (z 123) left (C.RS.RSet rs) in
  ensure "direct P2 check rejects above the residue product cap" (not (may_sum right));
  ensure "direct P2 check retains a complementary residue" (may_sum (z 2312::right));
  let a = residues (upto 32) (upto 32) in
  let same = C.widen_with (Some(B.natural 32)) [] a (residues (List.rev(upto 32)) (upto 32 @ upto 32)) in
  ensure "residue widening keeps exactly 32 distinct residues"
    (size same.C.vr.C.rleft=Some 32 && size same.C.vr.C.rright=Some 32);
  let wide = C.widen_with (Some(B.natural 32)) [] (residues [7] (upto 32)) (residues [7] [32]) in
  ensure "residue widening caps components independently"
    (size wide.C.vr.C.rleft=Some 1 && wide.C.vr.C.rright=C.RS.RAll);
  let wider = C.widen_with (Some(B.natural 32)) [] wide (residues [7] [0]) in
  ensure "residue top remains absorbing" (wider.C.vr.C.rright=C.RS.RAll);
  (* Acyclic control-flow joins retain both 20-element alternatives, even with
     immediate interval widening and a residue ceiling smaller than either. *)
  let rec choices = function
    | [] -> assert false
    | [n] -> Printf.sprintf "x:=%d" n
    | n::ns -> Printf.sprintf "(if readInt>124 then x:=%d else %s)" n (choices ns) in
  let acyclic_source = Printf.sprintf "if readInt>124 then %s else %s"
      (choices(upto 20)) (choices(List.init 20 (fun n -> n+20))) in
  let p = parse acyclic_source in
  let i = checked ~widen_delay:0 ~residue_limit:1 p in
  let joined = numbers (C.lookup_state i C.End) "x" in
  ensure "acyclic union preserves 40 residues independently of the ceiling"
    (size joined.C.vr.C.rleft=Some 40 && size joined.C.vr.C.rright=Some 40);
  ensure "acyclic merge remains inductive" (validates p i);
  let p = parse ("(" ^ acyclic_source ^ "); goto 999") in
  let i = checked ~widen_delay:0 ~residue_limit:1 p in
  let joined = numbers(C.lookup_state i C.End) "x" in
  ensure "acyclic goto does not trigger residue saturation"
    (size joined.C.vr.C.rleft=Some 40 && size joined.C.vr.C.rright=Some 40);
  (* With a short widening delay, small repeated residue growth can reach
     top before the size ceiling. A stable singleton must survive. *)
  let p = parse "y:=7; x:=0; repeat x:=x+1 while x<100" in
  let widen_delay = 3 in
  let early = B.analyze ~widen_delay ~narrow:false p in
  let patient = B.analyze ~widen_delay ~narrow:false ~residue_limit:2389 ~residue_delay:1000 p in
  (match early,patient with
   | C.Checked(i,_,changes,_),C.Checked(j,_,patient_changes,_) ->
       ensure "repeated growth widens well before 32 residues" (Z.lt changes (z 32));
       ensure "growth patience controls the precision/work tradeoff" (Z.lt changes patient_changes);
       ensure "both adaptive policies are inductive" (validates p i && validates p j);
       let body = fst(List.find (fun (_,instruction) -> match instruction with
         | C.ISet("x",C.Binary(C.Add,_,_),_) -> true | _ -> false)
         (C.compile (B.program p) C.End).C.code_entries) in
       let x = numbers(C.lookup_state i body) "x" and y = numbers(C.lookup_state i body) "y" in
       ensure "loop growth reaches residue top" (x.C.vr.C.rleft=C.RS.RAll && x.C.vr.C.rright=C.RS.RAll);
       ensure "stable residue singleton survives" (size y.C.vr.C.rleft=Some 1 && size y.C.vr.C.rright=Some 1);
      let narrowed = checked ~widen_delay ~narrow:true p in
       let recovered = numbers(C.lookup_state narrowed body) "x" in
       ensure "residue narrowing recovers finite sets above the widening ceiling"
         (size recovered.C.vr.C.rleft=Some 100 && size recovered.C.vr.C.rright=Some 100);
       ensure "residue narrowing excludes unsupported watermark residue"
         (C.rmemb0 x.C.vr (z 123) && not(C.rmemb0 recovered.C.vr (z 123)));
       for n=0 to 99 do
         ensure "residue narrowing retains each reachable loop-head value" (C.rmemb0 recovered.C.vr (z n))
       done;
       ensure "residue narrowing descends from the widened result" (C.included narrowed i)
   | _ -> failwith "valid adaptive-policy program rejected");
  let goto_loop = C.Sequence(z 1,C.Assign(z 2,"x",C.Lit Z.zero),
    C.Sequence(z 3,C.Assign(z 4,"x",C.Binary(C.Add,C.Var "x",C.Lit Z.one)),C.Goto(z 5,C.Lit(z 4)))) in
  ensure "goto cycles stabilize under adaptive widening"
    (match C.analyze width (z 3) C.default_residue_policy false goto_loop with
     | C.Checked(i,_,changes,_) -> Z.lt changes (z 40) &&
         C.check_invariant width (C.compile goto_loop C.End) (C.Normal(z 1)) ["x"] i
     | _ -> false);
  let a = memory ["x", C.integer (numeric (-5) 10)] in
  let ops = [C.Eq0; C.Ne; C.Lt0; C.Le; C.Gt0; C.Ge] in
  List.iter (fun op -> List.iter (fun b ->
    List.iter (fun swapped ->
      let e = if swapped then C.Binary (op, C.Lit (z 3), C.Var "x")
        else C.Binary (op, C.Var "x", C.Lit (z 3)) in
      let f = filtered a e b in
      for n = -5 to 10 do
        let lhs,rhs = if swapped then 3,n else n,3 in
        let truth = not (Z.equal (C.binary width op (z lhs) (z rhs)) Z.zero) in
        if truth = b then ensure "comparison retains witness" (contains f "x" n)
        else if not ((op=C.Eq0 && not b) || (op=C.Ne && b)) then
          ensure "comparison excludes opposite branch" (not (contains f "x" n))
      done) [false;true]) [false;true]) ops;
  let a = memory ["x", C.integer (numeric (-3) 3)] in
  let f = filtered a (C.Var "x") true in
  ensure "nonzero includes 2" (contains f "x" 2);
  ensure "nonzero includes -2" (contains f "x" (-2));
  let a = memory ["x", C.integer (C.word_top width)] in
  ensure "disequality preserves congruent watermark"
    (contains (filtered a (C.Binary (C.Ne,C.Var "x",C.Lit (z 123))) true) "x" 260524);
  List.iter (fun (op,b) ->
    ensure "self comparison impossible" (filtered a (C.Binary (op,C.Var "x",C.Var "x")) b = None))
    [C.Lt0,true; C.Gt0,true; C.Ne,true; C.Eq0,false];
  let a = memory ["x", C.integer (numeric 0 10)] in
  let odd = C.{vr=(C.word_top width).vr;vs={fi=IRange(Some(z 0),Some(z 10));fc=Cong(z 2,z 1)}} in
  let odd = C.restrict odd (C.IRange(Some Z.zero,Some(z 10))) in
  ensure "interval/congruence alignment" (odd.C.vs.C.fi=C.IRange(Some Z.one,Some(z 9)));
  let f = filtered a (C.Binary (C.Lt0,C.Binary (C.Mul,C.Lit (z 2),C.Var "x"),C.Lit (z 10))) true in
  ensure "backward multiply upper bound" (interval f "x" = C.IRange(Some Z.zero,Some(z 4)));
  let f = filtered a (C.Binary (C.Gt0,C.Binary (C.Mul,C.Neg(C.Lit(z 2)),C.Var "x"),C.Lit(z (-10)))) true in
  ensure "backward negative scale" (not (contains f "x" 5) && contains f "x" 4);
  let a = memory ["x", C.integer (C.constant(z 20)); "y", C.integer(C.constant(z 5));
                  "p", C.{may_undef=false;numbers=bottom;locations=["x";"y"]}] in
  let f = filtered a (C.Binary(C.Lt0,C.Deref "p",C.Lit(z 10))) true in
  ensure "alias branch normalization" (match f with
    | None -> false | Some a -> (C.get a.C.env "p").C.locations=["y"]);
  ensure "unselected alias unchanged" (contains f "x" 20);
  let a = memory ["x", C.integer (C.word_top width)] in
  List.iter (fun extremum ->
    let e=C.Binary(C.Lt0,C.Var "x",C.Lit(Z.of_int extremum)) in
    let f=filtered a e true in
    ensure "extreme comparison" (not(C.memb (numbers f "x") (Z.of_int extremum))))
    [min_int;max_int];
  let a = memory ["x", C.integer(C.constant(Z.of_int max_int))] in
  let e=C.Binary(C.Lt0,C.Binary(C.Add,C.Var "x",C.Lit Z.one),C.Lit Z.zero) in
  ensure "overflow bypasses inverse arithmetic" (C.memb (numbers (filtered a e true) "x") (Z.of_int max_int));
  let invalid = C.Sequence(z 1,C.Assign(z 1,"x",C.Lit Z.zero),C.Assign(z 2,"y",C.Lit Z.zero)) in
  ensure "duplicate labels invalid" (C.analyze width (z 3) C.default_residue_policy false invalid=C.Unknown);
  ensure "invalid analysis cannot return an empty watermark list"
    (match Analyzer.watermarks C.Unknown with
     | exception Failure message -> message = B.reason ()
     | _ -> false);
  let module Grading_api : sig
    type abs_sem

    val analysis : Syntax.Cmd.lbl_t -> abs_sem
    val watermarks : abs_sem -> (Syntax.Cmd.lbl * Analyzer.Loc.t) list
  end = Analyzer in
  let marks = Grading_api.watermarks (Grading_api.analysis (parse "repeat x:=123 while 0")) in
  ensure "skeleton watermark API preserves typed labels"
    (marks = [Syntax.Cmd.Ghost 3, "x"; Syntax.Cmd.End, "x"]);
  ensure "copied sum must be even"
    (match B.watermarks (B.analyze (parse "x:=readInt-124; y:=x")) with
     | Ok marks -> List.mem (C.P1At (C.End,"x")) marks &&
         not (List.exists (function C.P2At _ -> true | _ -> false) marks)
     | Error () -> false);
  ensure "independent shifted reads may sum to 123"
    (match B.watermarks (B.analyze (parse "x:=readInt-124; y:=readInt-124")) with
     | Ok marks -> List.mem (C.P2At (C.End,"x","y")) marks
     | Error () -> false);
  let p = parse "x:=readInt; y:=readInt; z:=2*(x+1)-(y-5)" in
  let inv = checked p in
  let final = Option.get (C.lookup_state inv C.End) in
  let sum x y = (C.get_pair final.C.relational x y).C.sum_info.C.fi in
  let expected = C.IRange (Some (z 255), Some (z 521053)) in
  ensure "affine substitution cancels a variable in both pair orders"
    (sum "y" "z" = expected && sum "z" "y" = expected && validates p inv);
  let p = parse "x:=readInt; y:=100-x; z:=x+7" in
  let inv = checked p in
  let final = Option.get (C.lookup_state inv C.End) in
  let sum = (C.get_pair final.C.relational "y" "z").C.sum_info.C.fi in
  ensure "affine substitution translates a stored relation to another variable"
    (sum = C.IRange (Some (z 107), Some (z 107)) && validates p inv);
  ensure "31 bit profile" (match C.analyze (z 31) (z 3) C.default_residue_policy false (B.program(parse "x:=123")) with
      | C.Checked(_,C.P1At(C.End,"x")::_,_,_) -> true
      | C.Checked(_,marks,_,_) -> List.mem (C.P1At(C.End,"x")) marks | _ -> false);
  let p = parse "x:=0; repeat x:=x+2 while x<100" in
  ensure "immediate widening stabilizes with a valid certificate"
    (match B.analyze ~widen_delay:0 ~narrow:false p with C.Checked(i,_,_,_) -> validates p i | _ -> false);
  List.iter (fun bound ->
    let p = parse (Printf.sprintf "x:=0; repeat x:=x+1 while x<%d" bound) in
    match B.analyze ~narrow:false p with
    | C.Checked(i,marks,changes,_) ->
        ensure "residue widening avoids iteration to the loop bound" (Z.lt changes (z 100));
        ensure "residue widening yields an inductive invariant" (validates p i);
        if bound=100 then ensure "bounded loop remains absent" (marks=[])
        else ensure "widening retains possible watermark" (marks<>[])
    | C.Unknown -> failwith "valid loop rejected") [100;1000000];
  (* A conditional relation must never impose integer constraints on locations. *)
  let a = memory ["x",C.address "y";"y",C.integer(C.constant(z 7))] in
  let f = filtered a (C.Binary(C.Eq0,C.Lit Z.one,C.Lit Z.one)) true in
  ensure "mixed tags preserved" (match f with Some a -> (C.get a.C.env "x").C.locations=["y"] | _ -> false);
  let p = parse "x:=0; repeat x:=x+1 while x<20" in
  let base, refined = checked p, checked ~narrow:true p in
  ensure "narrowed certificate valid" (validates p refined);
  ensure "narrowing descends" (C.included refined base);
  (* Start from a deliberately coarse, inductive map. A finite bound must
     travel through the CFG over more than three simultaneous sweeps. *)
  let p = parse "x0:=7; x1:=x0; x2:=x1; x3:=x2; x4:=x3; x5:=x4; x6:=x5; x7:=x6; x8:=x7" in
  let cp = B.program p in
  let code, vars = C.compile cp C.End, C.variables cp in
  let coarse = C.PMap.map (fun a -> C.{
    env = SMap.map (fun cell ->
      {cell with numbers={vr={rleft=RS.RSet(List.init 16 z);rright=RS.RSet(List.init 16 z)};
                          vs={cell.numbers.vs with fi=IRange(None,None)}}}) a.env;
    relational = RMap.empty}) (checked p) in
  ensure "coarse narrowing input inductive" (validates p coarse);
  let step = C.narrowing_step width code (entry p) vars in
  let three = step (step (step coarse)) in
  let final = C.narrow width code (entry p) vars coarse in
  ensure "three sweeps insufficient" (interval (C.lookup_state three C.End) "x8" <> C.IRange(Some(z 7),Some(z 7)));
  ensure "narrowing propagates to stabilization"
    (interval (C.lookup_state final C.End) "x8" = C.IRange(Some(z 7),Some(z 7)));
  ensure "residue refinement also needs more than three sweeps"
    (size (numbers(C.lookup_state three C.End) "x8").C.vr.C.rright=Some 16);
  ensure "finite residue intersections propagate to a singleton"
    (size (numbers(C.lookup_state final C.End) "x8").C.vr.C.rleft=Some 1 &&
     size (numbers(C.lookup_state final C.End) "x8").C.vr.C.rright=Some 1);
  ensure "narrowing structural fixpoint" (C.included final (step final) && C.included (step final) final);
  ensure "narrowing remains below its input" (C.included final coarse);
  (* Every predecessor must contribute to a local narrowing update. Computed
     gotos also invalidate their possible targets when a source changes. *)
  List.iter (fun (source,expected) ->
    let p = parse source in
    let cp = B.program p in
    let code,vars = C.compile cp C.End,C.variables cp in
    let inflate = function C.RS.RAll -> C.RS.RAll | C.RS.RSet _ -> C.RS.RSet(List.init 16 z) in
    let coarse = C.PMap.map (fun a -> C.{
      env=SMap.map (fun cell -> {cell with numbers={
        vr={rleft=inflate cell.numbers.vr.rleft;rright=inflate cell.numbers.vr.rright};
        vs={cell.numbers.vs with fi=IRange(None,None)}}}) a.env;
      relational=RMap.empty}) (checked p) in
    let refined = C.narrow width code (entry p) vars coarse in
    let next = C.narrowing_step width code (entry p) vars refined in
    ensure "worklist reaches the full incoming-map fixpoint"
      (C.included refined next && C.included next refined);
    ensure "worklist narrowing descends" (C.included refined coarse);
    let result = numbers(C.lookup_state refined C.End) "z" in
    ensure "worklist recovers all branch and jump alternatives"
      (size result.C.vr.C.rleft=Some(List.length expected) &&
       size result.C.vr.C.rright=Some(List.length expected) &&
       List.for_all(fun n -> C.rmemb0 result.C.vr (z n)) expected)) [
      "r:=readInt; (if r>124 then y:=7 else y:=9); z:=y",[7;9];
      "target:=readInt-124; goto target; x:=7; y:=x; z:=y; goto 999",[7]];
  List.iter (fun (source,inputs) -> trace_test source inputs) [
    "x:=123",[];
    "if readInt=124 then r:=998 else r:=999; goto r", [124];
    "if readInt=124 then r:=998 else r:=999; goto r", [125];
    "x:=readInt; y:=x",[124];
    "x:=readInt; y:=x-x; z:=x+x",[260523];
    Printf.sprintf "x:=%d; r:=x+x" max_int,[];
    Printf.sprintf "x:=%d; y:=x; x:=x+125" max_int,[];
    Printf.sprintf "x:=-%d-1; r:=x*(-1)" max_int,[];
    "x:=readInt; y:=readInt; r:=x*y",[124;260523];
    "x:=readInt; if x then y:=1 else y:=2",[124];
    "x:=readInt; if x<125 then p:=&a else p:=&b; *p:=123",[124];
    "x:=readInt; if x<125 then p:=&a else p:=&b; *p:=123",[125];
    "p:=&p; *p:=&x; *p:=123",[];
    "x:=0; repeat x:=x+1 while x<8",[];
    "x:=0; repeat x:=x+1 while x<100",[];
    "x:=0; repeat x:=x+1 while x<150",[];
    "repeat (repeat x:=1 while 0) while 0",[];
    "x:=readInt; goto x-125",[124];
    "x:=readInt; goto x",[999];
    "r:=7; goto r; repeat x:=123 while 0",[];
    "r:=-1; goto r; x:=123",[];
    "x:=readInt; goto x-124",[125];
    "x:=y",[];
    "p:=1; *p:=123",[];
    "p:=&x; y:=*p",[];
    "x:=&y; z:=+x",[];
    "r:=(readInt<>readInt)+(readInt<=readInt)",[124;125;128;127]
  ];
  print_endline "OCaml core checks passed"

let oracle path inputs =
  let p = parse_file path in
  let cp = B.program p in
  let r = C.execute (B.natural 2000) width (C.compile cp C.End)
      (entry p,fun _ -> None) (List.map Z.of_string inputs) in
  match r.C.stopped with
  | C.Finished ->
      let _,mem = last r.C.execution_trace in
      let m = List.fold_left (fun m x -> match mem x with
        | None -> m
        | Some v -> let v = match v with C.Int n -> Analyzer.Value.Int(Z.to_int n)
          | C.Loc l -> Analyzer.Value.Loc l in Analyzer.Loc.Map.add x v m)
          Analyzer.Mem.empty (C.variables cp) in
      print_endline (Analyzer.Mem.string_of_t m)
  | C.FaultOrInputExhausted -> print_endline "FAULT"
  | C.ExecutionBudgetExhausted -> failwith "oracle budget exhausted"

let benchmark ?(widen_delay=B.default_widen_delay) ?(residue_limit=32) ?(residue_delay=2) path narrow =
  if widen_delay < 0 then invalid_arg "widening delay must be nonnegative";
  let allocated_before = Gc.allocated_bytes () in
  let before = Gc.quick_stat () in
  let timed f = let start = Sys.time () in let value = f () in
    value, (Sys.time () -. start) *. 1000. in
  let p, parsing = timed (fun () -> parse_file path) in
  let (cp,code,vars,policy), preparation = timed (fun () ->
    let cp=B.program p in cp,C.compile cp C.End,C.variables cp,
      B.residue_policy ~residue_limit ~residue_delay) in
  ensure "benchmark program validation" (C.validate width cp);
  let s, solving = timed (fun () -> C.solve width code (z widen_delay) policy vars (C.start (entry p) vars)) in
  let valid, checking = timed (fun () -> C.check_invariant width code (entry p) vars s.C.current) in
  ensure "benchmark certificate" valid;
  let i, refining = timed (fun () -> if narrow then C.narrow width code (entry p) vars s.C.current else s.C.current) in
  let marks, classification = timed (fun () -> C.candidates i) in
  let descriptors = List.fold_left (fun n (_,a) -> n+2*List.length(C.RMap.elements a.C.relational))
    0 (C.PMap.elements i) in
  let after = Gc.quick_stat () in
  let allocated_words = (Gc.allocated_bytes () -. allocated_before) /. float_of_int (Sys.word_size/8) in
  Printf.printf "{\"parse_ms\":%.6f,\"prepare_ms\":%.6f,\"solve_ms\":%.6f,\"check_ms\":%.6f,\"refine_ms\":%.6f,\"classify_ms\":%.6f,\"allocated_words\":%.0f,\"minor_collections\":%d,\"major_collections\":%d,\"points\":%d,\"variables\":%d,\"reachable_points\":%d,\"stored_pair_descriptors\":%d,\"updates\":%s,\"widenings\":%s,\"candidates\":%d,\"status\":\"%s\"}\n%!"
    parsing preparation solving checking refining classification
    allocated_words
    (after.Gc.minor_collections-before.Gc.minor_collections)
    (after.Gc.major_collections-before.Gc.major_collections)
    (List.length code.C.code_entries+1) (List.length vars) (List.length(C.PMap.elements i)) descriptors
    (Z.to_string s.C.updates) (Z.to_string s.C.widenings) (List.length marks)
    (if marks=[] then "ABSENT" else "MAYBE")

let () = match Array.to_list Sys.argv with
  | [_] -> unit_tests ()
  | _::"--oracle"::path::inputs -> oracle path inputs
  | [_;"--benchmark-default-widen-delay"] -> print_int B.default_widen_delay; print_newline ()
  | [_;"--benchmark";path;narrow] -> benchmark path (bool_of_string narrow)
  | [_;"--benchmark";path;narrow;delay;limit;growth] ->
      benchmark ~widen_delay:(int_of_string delay) ~residue_limit:(int_of_string limit)
        ~residue_delay:(int_of_string growth) path (bool_of_string narrow)
  | _ -> failwith "usage: checks.exe [--oracle FILE INPUT... | --benchmark-default-widen-delay | --benchmark FILE true|false [WIDEN_DELAY RESIDUE_LIMIT RESIDUE_DELAY]]"
