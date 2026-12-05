(*
 * SNU 4190.664A Static Program Analysis
 *)
open Watercheck

let src = ref ""
let opt_pp = ref false
let opt_tab = ref false
let opt_tintp = ref false
let opt_analyze = ref false
let opt_widen_delay = ref Verified_bridge.default_widen_delay
let opt_residue_limit = ref 32
let opt_residue_delay = ref 2
let opt_narrow = ref Verified_bridge.default_narrowing_mode
let opt_stats = ref false

let set_narrowing mode = Arg.Unit (fun () -> opt_narrow := mode)

let main () =
  Arg.parse
    [
      ("-pp", Arg.Unit (fun _ -> opt_pp := true), "print a labeled program");
      ("-tab", Arg.Unit (fun _ -> opt_tab := true), "print a label table");
      ( "-tintp",
        Arg.Unit (fun _ -> opt_tintp := true),
        "D transitional interpreter" );
      ( "-analyze",
        Arg.Unit (fun _ -> opt_analyze := true),
        "Watercheck analyzer" );
      ("-widen-delay", Arg.Set_int opt_widen_delay,
        Printf.sprintf "updates before widening (default %d)" Verified_bridge.default_widen_delay);
      ("-residue-limit", Arg.Set_int opt_residue_limit, "residue size ceiling on detected cycles (default 32)");
      ("-residue-delay", Arg.Set_int opt_residue_delay, "cyclic residue-growth updates before aggressive widening (default 2)");
      ("-narrow", set_narrowing AlwaysNarrow, "always narrow to stabilization");
      ("-no-narrow", set_narrowing NeverNarrow, "disable narrowing");
      ("-narrow-if-maybe", set_narrowing NarrowIfMaybe, "narrow only if widening finds a candidate (default)");
      ("-stats", Arg.Set opt_stats, "print analysis statistics to stderr");
    ]
    (fun x -> src := x)
    ("Usage : " ^ Filename.basename Sys.argv.(0) ^ " [-option] [filename] ");
  let lexbuf =
    Lexing.from_channel (if !src = "" then stdin else open_in !src)
  in
  let pgm = Parser.prog Lexer.read lexbuf in
  let open Syntax.Cmd in
  if !opt_pp then string_of_lbl_t pgm |> print_endline;
  (if !opt_tab then
     tabulate pgm
     |> Lbl_map.(
          iter (fun l c ->
              string_of_key l ^ " ↦ " ^ string_of_t c |> print_endline)));
  (if !opt_tintp then
     Analyzer.(trans_intp pgm |> Mem.string_of_t |> print_endline));
  (if !opt_analyze then
     Analyzer.(
       let result = Verified_bridge.analyze_with ~widen_delay:!opt_widen_delay
           ~residue_limit:!opt_residue_limit ~residue_delay:!opt_residue_delay
           !opt_narrow pgm in
       result |> watermarks
       |> List.map (fun (l, w) -> "(" ^ string_of_lbl l ^ ", " ^ w ^ ")")
       |> String.concat "; " |> print_endline;
       if !opt_stats then
         Printf.eprintf "%s\n%!" (Verified_bridge.statistics result)));
  if not (!opt_pp || !opt_tab || !opt_tintp || !opt_analyze) then
    print_endline "Please provide an option! (-pp, -tab, -intp, -analyze)"

let () = main ()
