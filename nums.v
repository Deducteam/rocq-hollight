Require Import HOLLight.HOLLight.
Require Import HOLLight.make_complex_param.
Axiom thm_ONE_ONE : forall (HOLT : HOLTheory) {A B : Type'}, forall f : A -> B, heq HOLT (@ONE_ONE HOLT A B f) (forall x1 : A, forall x2 : A, (heq HOLT (f x1) (f x2)) -> heq HOLT x1 x2).
Axiom thm_ONTO : forall (HOLT : HOLTheory) {A B : Type'}, forall f : A -> B, heq HOLT (@ONTO HOLT A B f) (forall y : B, hex HOLT (fun x : A => heq HOLT y (f x))).
Axiom thm_INFINITY_AX : forall (HOLT : HOLTheory), hex HOLT (fun f : ind HOLT -> ind HOLT => hand HOLT (@ONE_ONE HOLT (ind HOLT) (ind HOLT) f) (hnot HOLT (@ONTO HOLT (ind HOLT) (ind HOLT) f))).
Axiom thm_IND_SUC_0_EXISTS : forall (HOLT : HOLTheory), hex HOLT (fun f : ind HOLT -> ind HOLT => hex HOLT (fun z : ind HOLT => hand HOLT (forall x1 : ind HOLT, forall x2 : ind HOLT, heq HOLT (heq HOLT (f x1) (f x2)) (heq HOLT x1 x2)) (forall x : ind HOLT, hnot HOLT (heq HOLT (f x) z)))).
Axiom thm_NUM_REP_RULES : forall (HOLT : HOLTheory), hand HOLT (NUM_REP HOLT (IND_0 HOLT)) (forall i : ind HOLT, (NUM_REP HOLT i) -> NUM_REP HOLT (IND_SUC HOLT i)).
Axiom thm_NUM_REP_CASES : forall (HOLT : HOLTheory), forall a : ind HOLT, heq HOLT (NUM_REP HOLT a) (hor HOLT (heq HOLT a (IND_0 HOLT)) (hex HOLT (fun i : ind HOLT => hand HOLT (heq HOLT a (IND_SUC HOLT i)) (NUM_REP HOLT i)))).
Axiom thm_NUM_REP_INDUCT : forall (HOLT : HOLTheory), forall NUM_REP' : ind HOLT -> Prop, (hand HOLT (NUM_REP' (IND_0 HOLT)) (forall i : ind HOLT, (NUM_REP' i) -> NUM_REP' (IND_SUC HOLT i))) -> forall a : ind HOLT, (NUM_REP HOLT a) -> NUM_REP' a.
Axiom thm_ZERO_DEF : forall (HOLT : HOLTheory), heq HOLT (_0 HOLT) (mk_num HOLT (IND_0 HOLT)).
Axiom thm_SUC_DEF : forall (HOLT : HOLTheory), forall n : num HOLT, heq HOLT (SUC HOLT n) (mk_num HOLT (IND_SUC HOLT (dest_num HOLT n))).
Axiom thm_SUC_INJ : forall (HOLT : HOLTheory), forall m : num HOLT, forall n : num HOLT, heq HOLT (heq HOLT (SUC HOLT m) (SUC HOLT n)) (heq HOLT m n).
Axiom thm_NOT_SUC : forall (HOLT : HOLTheory), forall n : num HOLT, hnot HOLT (heq HOLT (SUC HOLT n) (NUMERAL HOLT (_0 HOLT))).
Axiom thm_num_INDUCTION : forall (HOLT : HOLTheory), forall P : num HOLT -> Prop, (hand HOLT (P (NUMERAL HOLT (_0 HOLT))) (forall n : num HOLT, (P n) -> P (SUC HOLT n))) -> forall n : num HOLT, P n.
Axiom thm_num_Axiom : forall (HOLT : HOLTheory) {A : Type'}, forall e : A, forall f : A -> num HOLT -> A, @hex1 HOLT (num HOLT -> A) (fun fn : num HOLT -> A => hand HOLT (heq HOLT (fn (NUMERAL HOLT (_0 HOLT))) e) (forall n : num HOLT, heq HOLT (fn (SUC HOLT n)) (f (fn n) n))).
Axiom thm_num_CASES : forall (HOLT : HOLTheory), forall m : num HOLT, hor HOLT (heq HOLT m (NUMERAL HOLT (_0 HOLT))) (hex HOLT (fun n : num HOLT => heq HOLT m (SUC HOLT n))).
