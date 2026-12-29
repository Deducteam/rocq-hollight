Require Import HOLLight.HOLLight.
Require Import HOLLight.make_complex_param.
Axiom thm__FALSITY_ : forall (HOLT : HOLTheory), heq HOLT (_FALSITY_ HOLT) (hfalse HOLT).
