(*
 * SNU 4190.664A Static Program Analysis
 *)
open Watercheck

let src = ref ""
let opt_pp = ref false
let opt_tab = ref false
let opt_tintp = ref false
let opt_analyze = ref false
let opt_widen_delay = ref 3
let opt_residue_limit = ref 32
let opt_residue_delay = ref 2
let opt_narrow = ref true
let opt_stats = ref false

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
      ("-widen-delay", Arg.Set_int opt_widen_delay, "updates before widening (default 3)");
      ("-residue-limit", Arg.Set_int opt_residue_limit, "residue size ceiling on detected cycles (default 32)");
      ("-residue-delay", Arg.Set_int opt_residue_delay, "cyclic residue-growth updates before aggressive widening (default 2)");
      ("-narrow", Arg.Set opt_narrow, "enable narrowing to stabilization (default on)");
      ("-no-narrow", Arg.Clear opt_narrow, "disable narrowing");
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
     let started = Unix.gettimeofday () in
     let result = Analyzer.analysis ~widen_delay:!opt_widen_delay
         ~residue_limit:!opt_residue_limit ~residue_delay:!opt_residue_delay
         ~narrow:!opt_narrow pgm in
     print_endline (Verified_bridge.format result);
     if !opt_stats then
       Printf.eprintf "%s elapsed=%.6fs\n%!" (Verified_bridge.statistics result)
         (Unix.gettimeofday () -. started));
  if not (!opt_pp || !opt_tab || !opt_tintp || !opt_analyze) then
    print_endline "Please provide an option! (-pp, -tab, -tintp, -analyze)"

let () =
  try main () with
  | Lexer.SyntaxError message | Analyzer.Type_error message
  | Sys_error message | Failure message | Invalid_argument message ->
      prerr_endline ("ERROR: " ^ message); exit 2
  | Parser.Error -> prerr_endline "ERROR: invalid D syntax"; exit 2
