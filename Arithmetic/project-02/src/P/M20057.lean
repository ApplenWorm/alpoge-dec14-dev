import P.M09847
import P.M50120

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

namespace w810184

variable {K : Type} [Field K] [Algebra w687479 K] [w030724 w687479 K] (hC : w325526) (Q : w877358 w687479 K)

def v675756 : Subalgebra w687479 K where
  carrier := {a | Q.v494659 0 a}
  mul_mem' ha hb := by simpa using Q.w058150 hC.w633397 ha hb
  add_mem' ha hb := hC.w252861 w687479 K Q 0 _ _ ha hb
  algebraMap_mem' c := Q.w133803 hC.w041664 c

def hom : v675756 hC Q →ₐ[w687479] w687479 where
  toFun a := Q.val a
  map_one' := by simpa using Q.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 1
  map_mul' a b := Q.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 a.2 b.2
  map_zero' := by simpa using Q.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0
  map_add' a b := Q.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 a.2 b.2
  commutes' c := Q.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 c

end w810184

open IntermediateField in
theorem w906228 : w175145 := by
  intro hC T hN K _ _ _ X s b hb w φ hφ Q hQ hn
  obtain ⟨ht, hf, -⟩ := T.w308158 w687479 K X s b hb
  have hK : X.K Q = 0 := by_contra fun h => hn (hb.w444202 Q hQ h)
  have h0 : Q.v494659 0 φ := by simpa [hK] using (hC.w335429 w687479 K _ φ).1 hφ Q
  refine ⟨h0, ?_⟩
  have : CharZero w687479⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap w687479 _).injective
  obtain ⟨e, e0, e1, e2⟩ := hN w687479⟮X.x⟯ K (φ * v809484 X b ^ w)
  have t := fun i => (T.w110439 w687479 K X s b hb w φ hφ i).1
  simp only [w101466] at t
  have c : ∀ q : w687479[X], algebraMap w687479⟮X.x⟯ K (aeval (AdjoinSimple.gen w687479 X.x) q) = aeval X.x q := fun q => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have inj : ∀ q q' : w687479[X], aeval (AdjoinSimple.gen w687479 X.x) q = aeval (AdjoinSimple.gen w687479 X.x) q' → q = q' :=
    fun q q' h => transcendental_iff_injective.1 ht (by rw [← c, ← c, h])
  have ex : ∀ j, e j ∈ (aeval (AdjoinSimple.gen w687479 X.x) : w687479[X] →ₐ[w687479] _).range := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · exact e0 ▸ one_mem _
      have : e j = (j : w687479)⁻¹ • (j * e j) := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul w687479, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hj.ne'),
          one_smul]
      rw [this, e1]
      exact Subalgebra.smul_mem _ (neg_mem (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) ⟨_, t _⟩)) _
  simp only [AlgHom.mem_range] at ex
  choose p hp using ex
  refine ⟨fun j => (p j).eval (Q.val X.x), ?_, fun j => ?_, ?_⟩
  · simp [inj (p 0) 1 (by rw [hp, e0, map_one])]
  · simpa [eval_finset_sum] using congrArg (eval (Q.val X.x)) (inj (j * p j)
      (-∑ i ∈ Finset.range j, p i * v159054 X ((φ * v809484 X b ^ w) ^ (j - i))) (by
        simp only [map_mul, map_neg, map_sum, map_natCast, hp, t, e1]))
  · let x : w810184.v675756 hC Q := ⟨X.x, hQ⟩
    let y : w810184.v675756 hC Q := ⟨φ, h0⟩
    have : ∑ j ∈ Finset.range (v957260 X + 1), aeval x (p j) * (y * (∏ i, (x - algebraMap w687479 _ (b i))) ^ w) ^
        (v957260 X - j) = 0 := by
      refine Subtype.ext (Eq.trans ?_ e2)
      change (w810184.v675756 hC Q).val _ = _
      simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, ← hp,
        Algebra.smul_def, c]
      rfl
    have := congrArg (w810184.hom hC Q) this
    simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, map_zero,
      coe_aeval_eq_eval] at this
    exact this

end w439130.w893729.v010040
