Require Import HOLLight.HOLLight.
Require Import HOLLight.make_complex_param.
Axiom thm_T_DEF : forall (HOLT : HOLTheory), heq HOLT (htrue HOLT) (heq HOLT (fun p : Prop => p) (fun p : Prop => p)).
Axiom thm_AND_DEF : forall (HOLT : HOLTheory), heq HOLT (hand HOLT) (fun p : Prop => fun q : Prop => heq HOLT (fun f : Prop -> Prop -> Prop => f p q) (fun f : Prop -> Prop -> Prop => f (htrue HOLT) (htrue HOLT))).
Axiom thm_IMP_DEF : forall (HOLT : HOLTheory), heq HOLT imp (fun p : Prop => fun q : Prop => heq HOLT (hand HOLT p q) p).
Axiom thm_FORALL_DEF : forall (HOLT : HOLTheory) {A : Type'}, heq HOLT (@all A) (fun P : A -> Prop => heq HOLT P (fun x : A => htrue HOLT)).
Axiom thm_EXISTS_DEF : forall (HOLT : HOLTheory) {A : Type'}, heq HOLT (@hex HOLT A) (fun P : A -> Prop => forall q : Prop, (forall x : A, (P x) -> q) -> q).
Axiom thm_OR_DEF : forall (HOLT : HOLTheory), heq HOLT (hor HOLT) (fun p : Prop => fun q : Prop => forall r : Prop, (p -> r) -> (q -> r) -> r).
Axiom thm_F_DEF : forall (HOLT : HOLTheory), heq HOLT (hfalse HOLT) (forall p : Prop, p).
Axiom thm_NOT_DEF : forall (HOLT : HOLTheory), heq HOLT (hnot HOLT) (fun p : Prop => p -> hfalse HOLT).
Axiom thm_EXISTS_UNIQUE_DEF : forall (HOLT : HOLTheory) {A : Type'}, heq HOLT (@hex1 HOLT A) (fun P : A -> Prop => hand HOLT (hex HOLT P) (forall x : A, forall y : A, (hand HOLT (P x) (P y)) -> heq HOLT x y)).
