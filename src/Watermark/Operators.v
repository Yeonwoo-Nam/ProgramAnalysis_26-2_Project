From Stdlib Require Import Lia Ring Bool.
From DAnalyzer.Watermark Require Export Numeric.
Import ListNotations.
Set Implicit Arguments.
Open Scope Z_scope.

(* Section 3: practical abstract expression and memory operators. *)

Inductive ScalarCase := SEmpty | SSingleton (value : Z) | SUnknown.

Definition scalar_case (s : Scalar) : ScalarCase :=
  match fi s,fc s with
  | IEmpty,_ | _,CEmpty => SEmpty
  | IRange l u,Cong d r =>
    if Z.eqb d 0 then
      if imemb (IRange l u) r then SSingleton r else SEmpty
    else match l,u with
      | Some l,Some u =>
        let first := align_lower (Z.abs d) r l in
        let last := align_upper (Z.abs d) r u in
        if Z.ltb last first then SEmpty else
        if Z.eqb first last then SSingleton first else SUnknown
      | _,_ => SUnknown
      end
  end.

Definition scalar_case_spec s :=
  match scalar_case s with
  | SEmpty => forall z, ~ smem s z
  | SSingleton k => forall z, smem s z <-> z=k
  | SUnknown => exists x y, smem s x /\ smem s y /\ x<>y
  end.

Definition scalar_case_le a b := match a,b with
  | SEmpty,_ | _,SUnknown => True
  | SSingleton x,SSingleton y => x=y
  | _,_ => False
  end.

Definition scalar_single s := match scalar_case s with SSingleton k => Some k | _ => None end.

Definition scalar_emptyb s := match scalar_case s with SEmpty => true | _ => false end.

Definition snegative s :=
  {|fi:=imeet (fi s) (IRange None (Some (-1)));fc:=fc s|}.

Definition snonnegative s :=
  {|fi:=imeet (fi s) (IRange (Some 0) None);fc:=fc s|}.

Definition compare_zero d :=
  match scalar_emptyb (snegative (vs d)),scalar_emptyb (snonnegative (vs d)) with
  | true,true => vbottom | false,true => vconst 1
  | true,false => vconst 0 | false,false => bool_value end.

Section Operators.
Context (M : AddressMap) (V : list Var).

Definition get_var a x : FValue := if in_dec string_dec x V then
  {|vr:=residues a x;vs:=numeric a (TVar x)|} else vtop.
Fixpoint address_var (z : Z) (xs : list Var) : option Var := match xs with
  | [] => None | x::xs => if Z.eqb (addr M x) z then Some x else address_var z xs end.

Definition deref_value a x :=
  match scalar_case (vs (get_var a x)) with
  | SEmpty => vbottom
  | SSingleton z => match address_var z V with Some y => get_var a y | None => vtop end
  | SUnknown => vtop
  end.

Definition Terms := list (Var * Z).

Fixpoint linear_sum (m : Memory) (ts : Terms) := match ts with
  | [] => 0 | (x,k)::ts => k*m(addr M x)+linear_sum m ts end.

Fixpoint add_term x k (ts : Terms) := match ts with
  | [] => if Z.eqb k 0 then [] else [(x,k)] | (y,j)::ts =>
    if string_dec x y then
      if Z.eqb (k+j) 0 then ts else (y,k+j)::ts
    else (y,j)::add_term x k ts end.

Fixpoint merge_terms (ts us : Terms) := match ts with
  | [] => us | (x,k)::ts => add_term x k (merge_terms ts us) end.

Definition scale_terms k (ts : Terms) :=
  if Z.eqb k 0 then [] else map (fun p => (fst p,k*snd p)) ts.

Inductive Opaque := ORead | ODeref (x : Var).
Definition OpaqueTerms := list (Opaque * Z).

Definition opaque_eval (m : Memory) o z := match o with
  | ORead => True | ODeref x => z=m(m(addr M x)) end.

(* Each list entry is an independent occurrence, even if its atom is identical. *)
Fixpoint opaque_sum m (os : OpaqueTerms) z : Prop := match os with
  | [] => z=0
  | (o,k)::os => exists v w, opaque_eval m o v /\ opaque_sum m os w /\ z=k*v+w
  end.

Definition scale_opaque k (os : OpaqueTerms) :=
  if Z.eqb k 0 then [] else map (fun p => (fst p,k*snd p)) os.

Record Affine := Linear {
  affine_constant : Z;
  affine_variables : Terms;
  affine_opaque : OpaqueTerms
}.

Definition affine_eval m l z := exists u,
  opaque_sum m (affine_opaque l) u /\
  z=affine_constant l+linear_sum m (affine_variables l)+u.

Fixpoint linearize (e : expr) : option Affine := match e with
  | EInt n => Some(Linear n [] []) | EAddr x => Some(Linear (addr M x) [] [])
  | EVar x => Some(Linear 0 [(x,1)] [])
  | ERead => Some(Linear 0 [] [(ORead,1)])
  | EDeref x => Some(Linear 0 [] [(ODeref x,1)])
  | EAdd a b => match linearize a,linearize b with
      Some(Linear c ts os),Some(Linear d us ps) =>
        Some(Linear (c+d) (merge_terms ts us) (os++ps)) | _,_ => None end
  | ENeg a => match linearize a with
      Some(Linear c ts os) => Some(Linear (-c) (scale_terms (-1) ts) (scale_opaque (-1) os))
      | _ => None end
  | EMul a b => match linearize a with None => None | Some(Linear c ts os) =>
      match linearize b with None => None | Some(Linear d us ps) => match ts,os,us,ps with
      [],[],_,_ => Some(Linear (c*d) (scale_terms c us) (scale_opaque c ps))
    | _,_,[],[] => Some(Linear (c*d) (scale_terms d ts) (scale_opaque d os))
    | _,_,_,_ => None end end end
  | _ => None end.

Fixpoint eval_terms a (ts : Terms) := match ts with
  | [] => vconst 0
  | (x,k)::ts => if Z.eqb k 0 then eval_terms a ts
                else vadd (vscale k (get_var a x)) (eval_terms a ts)
  end.

Definition eval_opaque a o := match o with
  | ORead => vtop | ODeref x => deref_value a x end.

Fixpoint eval_opaque_terms a (os : OpaqueTerms) base := match os with
  | [] => base
  | (o,k)::os => if Z.eqb k 0 then eval_opaque_terms a os base
      else vadd (vscale k (eval_opaque a o)) (eval_opaque_terms a os base)
  end.

Definition eval_affine a l := vadd (vconst (affine_constant l))
  (eval_opaque_terms a (affine_opaque l) (eval_terms a (affine_variables l))).

Definition eval_normalized a e fallback :=
  match linearize e with Some l => eval_affine a l | None => fallback end.

Fixpoint eval_expr a e : FValue :=
  eval_normalized a e (match e with
  | EInt z => vconst z | EAddr x => vconst(addr M x) | EVar x => get_var a x
  | ERead => vtop | EDeref x => deref_value a x
  | EAdd b c => vadd (eval_expr a b) (eval_expr a c)
  | EMul b c => vmul (eval_expr a b) (eval_expr a c)
  | ENeg b => vneg (eval_expr a b)
  | ELt b c => compare_zero (eval_normalized a (EAdd b (ENeg c))
      (vadd (eval_expr a b) (eval_normalized a (ENeg c) (vneg (eval_expr a c)))))
  end).

Definition replaced x e y := if string_dec y x then e else EVar y.

Definition post_template x e t := match t with
  | TVar y => replaced x e y
  | TSum y z => EAdd (replaced x e y) (replaced x e z)
  | TDiff y z => EAdd (replaced x e y) (ENeg (replaced x e z)) end.

Definition affected x t := match t with
  | TVar y => String.eqb x y | TSum y z | TDiff y z => String.eqb x y || String.eqb x z end.

Definition assign_op x e a := if fbottomb V a then water_bottom else
  FState (fun y => if string_dec y x then vr (eval_expr a e) else residues a y)
    (fun t => if affected x t then vs (eval_expr a (post_template x e t)) else numeric a t).
Definition store_op x e a := if fbottomb V a then water_bottom else
  match scalar_case (vs (get_var a x)) with
  | SEmpty => water_bottom
  | SSingleton p => match address_var p V with Some y => assign_op y e a | None => a end
  | SUnknown => water_top
  end.
Definition assume_op e (b : bool) a :=
  let v:=eval_expr a e in
  if b then match scalar_case (vs v) with
    | SEmpty => water_bottom
    | SSingleton z => if Z.eqb z 0 then water_bottom else a
    | SUnknown => a end
  else if vmemb v 0 then a else water_bottom.
Definition target_op e l a := if vmemb (eval_expr a e) (Z.of_nat l) then a else water_bottom.
End Operators.
