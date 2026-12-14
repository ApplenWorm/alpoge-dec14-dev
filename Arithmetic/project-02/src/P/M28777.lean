import P.M70313
import P.M03498
import P.M69477

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace w166036

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem v301926 (N : v752461 Ω x) (y : N.1) (hy : (y : K) = x) : finrank Ω⟮y⟯ N.1 = finrank Ω⟮x⟯ N.1 := by
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  have h := IntermediateField.adjoin_map Ω {y} (IsScalarTower.toAlgHom Ω N.1 K)
  rw [Set.image_singleton, show IsScalarTower.toAlgHom Ω N.1 K y = x from hy] at h
  exact Algebra.finrank_eq_of_equiv_equiv ((Ω⟮y⟯.equivMap _).trans (equivOfEq h)).toRingEquiv (.refl _)
    (RingHom.ext fun _ => rfl)

theorem v122109 (hC : w325526) (hA : w900823) (w649543 : w533583) (hx : v696127 Ω x) {B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ}
    (hB : w706670 L t x B) {S : Finset K} (hS : w534867 S) :
    Inter.w053154 (fun p : w267866 Ω x => w553964 (S.sup p.1)) (-B (v892529 K t) (v510590 K S)) := by
  have := hx.closed
  have hm := hA.mean Ω K x hx
  obtain ⟨N, -, hN, -⟩ := hm.level v752461.v906890 S
  obtain ⟨hc, π, -, -, p1, p2, -⟩ := hm.w683356 N
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨S', rfl⟩ : ∃ S' : Finset N.1, S'.image (↑) = S :=
    ⟨S.preimage (↑) Subtype.val_injective.injOn, by
      rw [Finset.image_preimage, Finset.filter_true_of_mem fun a ha => ⟨⟨a, hN a ha⟩, rfl⟩]⟩
  have hS' : w534867 S' := by
    obtain ⟨_, h, h0⟩ := hS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, fun h => h0 (by simp [h])⟩
  have e := (hB.w482450 N.1 ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl _ _ hS'.v164908).fibre
  rw [v301926 N _ rfl] at e
  rw [w900565.right hB (w694117.v957874 (D' := v510590 K S') fun V _ => by rw [w451786 hS, w451786 hS', Finset.sup_image]; rfl)]
  obtain ⟨s1, -, s2⟩ := (w649543 Ω N.1).1 S' hS'
  obtain ⟨w087246, w105579⟩ := p2 ((-w269440 Ω S').mapRange Int.cast Int.cast_zero)
  have e1 : (fun p : w267866 Ω x => w553964 ((S'.image (↑)).sup p.1)) =
      fun p => (-w269440 Ω S').mapRange Int.cast Int.cast_zero (π p) * p.v791575 N := funext fun p => by
    obtain ⟨s, hs, h0, h⟩ := (s2 (π p)).2
    rw [Finsupp.mapRange_apply, Finsupp.neg_apply, ← h, ← p1]
    refine congrArg w553964 (le_antisymm (Finset.sup_le fun a ha => ?_) (Finset.le_sup (Finset.mem_image_of_mem _ hs)))
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rcases eq_or_ne a 0 with rfl | h1
    · simp
    rw [← w240364 (by simpa using h0) (by simpa using h1), p1, p1, h]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (((π p).w428718 h1).1 ((hC.w335429 Ω _ _ _).1 (s1 a ha') _)))
      (hm.w405995 N p).1.le
  have := N.2
  have hp : (finrank Ω⟮x⟯ N.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine ⟨e1 ▸ w087246, ?_⟩
  rw [e1, w105579, Finsupp.sum_mapRange_index (by simp), div_eq_iff hp, neg_mul, mul_comm, v510590, e, ← Int.cast_neg,
    ← v211053.w354840, v211053.v957260, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  rfl

theorem top [IsAlgClosed K] (v : Valuation K ℝ≥0) {S : Finset K} (hS : w534867 S) :
    ∃ s, s ≠ 0 ∧ v s = S.sup v ∧ v.valuationSubring.valuation s = v115716 (v510590 K S) v.valuationSubring := by
  obtain ⟨s, hs, e⟩ := w859990 (K := K) hS v.valuationSubring
  exact ⟨s, fun h => w781220 (v510590 K S) v.valuationSubring (by simp [← e, h]),
    le_antisymm (Finset.le_sup hs) (Finset.sup_le fun a ha =>
    (v.isEquiv_valuation_valuationSubring a s).2 ((w356637 hS _ ha).trans_eq e.symm)), e⟩

end w166036

theorem w617641 : w023335 := by
  intro ⟨hC, hA⟩ w649543 hSp L Ω K _ _ _ _ _ t x ht hx B hB D l hl
  have := hx.closed
  obtain ⟨S, T, hS, hT, e⟩ := hSp L Ω K t x ht hx D
  have h := ((w166036.v122109 hC hA w649543 hx hB hS).v121055 (hA.mean Ω K x hx) (w166036.v122109 hC hA w649543 hx hB hT)).2
  rw [w900565.right hB e.v957874, map_sub, show (fun p => w553964 (l p)) = _ from funext fun p => ?_, h]
  · ring
  obtain ⟨s, a0, a1, a2⟩ := w166036.top p.1 hS
  obtain ⟨s', w277002, w747348, w583709⟩ := w166036.top p.1 hT
  rw [← hl p (s / s') (by rw [e _ fun c => p.v179990 _, w247293, map_div₀, a2, w583709]), ← a1, ← w747348]
  exact (Inter.w822511 p.1).v964276 a0 w277002

end w439130.w893729.w657597
