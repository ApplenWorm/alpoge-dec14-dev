import P.M14858
import P.M50120

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

namespace w019632

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

theorem v761929 (hC : w325526) : Nonempty (Frame L K) := by
  obtain ⟨x, hx, -⟩ := w030724.w059386 (k := L) (F := K)
  obtain ⟨D, hD⟩ := hC.w348956 L K x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem w626233 (w301784 : w696799) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : w877358 L K) (hP : v089970 ψ P = P) (n : ℕ) :
    v089970 (ψ ^ n) P = P ∧ w645499 (ψ ^ n) P = w645499 ψ P ^ n := by
  obtain ⟨h1, -, hm⟩ := w301784 L K X
  have hfix : ∀ n : ℕ, v089970 (ψ ^ n) P = P := fun n => by
    rw [((hm ψ ψ).2.2.1 n).1]; exact Function.iterate_fixed hP n
  refine ⟨hfix n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (h1 P).2
  | succ n ih =>
    rw [pow_succ', ((hm ψ (ψ ^ n)).2.2.2.2.2.2 P hP).2.2 (hfix n), ih, pow_succ']

theorem v157865 (hC : w325526) (w301784 : w696799) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : w877358 L K)
    (hfin : IsOfFinOrder ψ) (hP : v089970 ψ P = P) (hr : w645499 ψ P = 1) : ψ = 1 := by
  have := w030724.w734117 (k := L) (F := K)
  obtain ⟨-, -, hm⟩ := w301784 L K X
  by_contra w713276
  obtain ⟨f, hf⟩ : ∃ f, ψ f ≠ f := not_forall.1 fun h => w713276 (AlgEquiv.ext h)
  have h0 : ψ f - f ≠ 0 := sub_ne_zero.2 hf
  have hm0 : 0 < orderOf ψ := hfin.orderOf_pos
  have hsum : ∑ i ∈ range (orderOf ψ), (ψ ^ i) (ψ f - f) = 0 := by
    have h1 : ∀ i, (ψ ^ i) (ψ f - f) = (ψ ^ (i + 1)) f - (ψ ^ i) f := fun i => by
      rw [map_sub, pow_succ, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => (ψ ^ i) f),
      pow_orderOf_eq_one, pow_zero, AlgEquiv.one_apply, sub_self]
  have hu : ∀ i, P.v494659 1 ((ψ ^ i) (ψ f - f) / (ψ f - f) - 1) := by
    intro i
    obtain ⟨hfx, hri⟩ := w626233 w301784 X ψ P hP i
    obtain ⟨ho, w573381⟩ := ((hm (ψ ^ i) 1).2.2.2.2.2.2 P hfx).1 _ h0
    rw [hri, hr, one_pow, one_zpow] at w573381
    have hg : P.v494659 0 ((ψ ^ i) (ψ f - f) / (ψ f - f)) := Or.inr ho.symm.le
    have h2 := P.w086193 hC.w701526 hg
    rwa [w573381, map_one] at h2
  have w112245 := P.w479887 hC.w252861 (range (orderOf ψ)) 1 _ fun i _ => hu i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, zero_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_sub] at w112245
  have h5 : (-(orderOf ψ : L)) = 0 :=
    P.w493646 hC.w041664 (by rw [map_neg, map_natCast]; exact w112245)
  have w911673 : (orderOf ψ : L) = 0 := neg_eq_zero.1 h5
  exact hm0.ne' (by exact_mod_cast w911673)

end w019632

theorem w233395 : w330945 := by
  intro hC w301784 L K _ _ _ _ φ P hfin hP
  obtain ⟨X⟩ := w019632.v761929 (L := L) (K := K) hC
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← (w019632.w626233 w301784 X φ P hP _).2, pow_orderOf_eq_one]
    exact ((w301784 L K X).1 P).2
  · rw [← (w019632.w626233 w301784 X φ P hP l).2] at hl
    exact orderOf_dvd_of_pow_eq_one
      (w019632.v157865 hC w301784 X (φ ^ l) P hfin.pow (w019632.w626233 w301784 X φ P hP l).1 hl)

end w439130.w902588.w526801
