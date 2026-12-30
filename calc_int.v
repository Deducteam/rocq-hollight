Require Import HOLLight.HOLLight.
Require Import HOLLight.make_complex_param.
Axiom thm_REAL_ADD_AC : forall (HOLT : HOLTheory) (n : Real HOLT) (m : Real HOLT) (p : Real HOLT), hand HOLT (heq HOLT (real_add HOLT m n) (real_add HOLT n m)) (hand HOLT (heq HOLT (real_add HOLT (real_add HOLT m n) p) (real_add HOLT m (real_add HOLT n p))) (heq HOLT (real_add HOLT m (real_add HOLT n p)) (real_add HOLT n (real_add HOLT m p)))).
Axiom thm_REAL_ADD_RINV : forall (HOLT : HOLTheory), forall x : Real HOLT, heq HOLT (real_add HOLT x (real_neg HOLT x)) (real_of_num HOLT (NUMERAL HOLT (_0 HOLT))).
Axiom thm_REAL_EQ_ADD_LCANCEL : forall (HOLT : HOLTheory), forall x : Real HOLT, forall y : Real HOLT, forall z : Real HOLT, heq HOLT (heq HOLT (real_add HOLT x y) (real_add HOLT x z)) (heq HOLT y z).
Axiom thm_REAL_EQ_ADD_RCANCEL : forall (HOLT : HOLTheory), forall x : Real HOLT, forall y : Real HOLT, forall z : Real HOLT, heq HOLT (heq HOLT (real_add HOLT x z) (real_add HOLT y z)) (heq HOLT x y).
Axiom thm_REAL_MUL_RZERO : forall (HOLT : HOLTheory), forall x : Real HOLT, heq HOLT (real_mul HOLT x (real_of_num HOLT (NUMERAL HOLT (_0 HOLT)))) (real_of_num HOLT (NUMERAL HOLT (_0 HOLT))).
Axiom thm_REAL_MUL_LZERO : forall (HOLT : HOLTheory), forall x : Real HOLT, heq HOLT (real_mul HOLT (real_of_num HOLT (NUMERAL HOLT (_0 HOLT))) x) (real_of_num HOLT (NUMERAL HOLT (_0 HOLT))).
Axiom thm_REAL_NEG_NEG : forall (HOLT : HOLTheory), forall x : Real HOLT, heq HOLT (real_neg HOLT (real_neg HOLT x)) x.
Axiom thm_REAL_MUL_RNEG : forall (HOLT : HOLTheory), forall x : Real HOLT, forall y : Real HOLT, heq HOLT (real_mul HOLT x (real_neg HOLT y)) (real_neg HOLT (real_mul HOLT x y)).
Axiom thm_REAL_MUL_LNEG : forall (HOLT : HOLTheory), forall x : Real HOLT, forall y : Real HOLT, heq HOLT (real_mul HOLT (real_neg HOLT x) y) (real_neg HOLT (real_mul HOLT x y)).
Axiom thm_REAL_NEG_ADD : forall (HOLT : HOLTheory), forall x : Real HOLT, forall y : Real HOLT, heq HOLT (real_neg HOLT (real_add HOLT x y)) (real_add HOLT (real_neg HOLT x) (real_neg HOLT y)).
Axiom thm_REAL_ADD_RID : forall (HOLT : HOLTheory), forall x : Real HOLT, heq HOLT (real_add HOLT x (real_of_num HOLT (NUMERAL HOLT (_0 HOLT)))) x.
Axiom thm_REAL_NEG_0 : forall (HOLT : HOLTheory), heq HOLT (real_neg HOLT (real_of_num HOLT (NUMERAL HOLT (_0 HOLT)))) (real_of_num HOLT (NUMERAL HOLT (_0 HOLT))).
Axiom thm_REAL_LE_LNEG : forall (HOLT : HOLTheory), forall x : Real HOLT, forall y : Real HOLT, heq HOLT (real_le HOLT (real_neg HOLT x) y) (real_le HOLT (real_of_num HOLT (NUMERAL HOLT (_0 HOLT))) (real_add HOLT x y)).
Axiom thm_REAL_LE_NEG2 : forall (HOLT : HOLTheory), forall x : Real HOLT, forall y : Real HOLT, heq HOLT (real_le HOLT (real_neg HOLT x) (real_neg HOLT y)) (real_le HOLT y x).
Axiom thm_REAL_LE_RNEG : forall (HOLT : HOLTheory), forall x : Real HOLT, forall y : Real HOLT, heq HOLT (real_le HOLT x (real_neg HOLT y)) (real_le HOLT (real_add HOLT x y) (real_of_num HOLT (NUMERAL HOLT (_0 HOLT)))).
Axiom thm_REAL_OF_NUM_POW : forall (HOLT : HOLTheory), forall x : num HOLT, forall n : num HOLT, heq HOLT (real_pow HOLT (real_of_num HOLT x) n) (real_of_num HOLT (EXP HOLT x n)).
Axiom thm_REAL_POW_NEG : forall (HOLT : HOLTheory), forall x : Real HOLT, forall n : num HOLT, heq HOLT (real_pow HOLT (real_neg HOLT x) n) (@COND HOLT (Real HOLT) (EVEN HOLT n) (real_pow HOLT x n) (real_neg HOLT (real_pow HOLT x n))).
Axiom thm_REAL_ABS_NUM : forall (HOLT : HOLTheory), forall n : num HOLT, heq HOLT (real_abs HOLT (real_of_num HOLT n)) (real_of_num HOLT n).
Axiom thm_REAL_ABS_NEG : forall (HOLT : HOLTheory), forall x : Real HOLT, heq HOLT (real_abs HOLT (real_neg HOLT x)) (real_abs HOLT x).
