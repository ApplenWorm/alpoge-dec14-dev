module
public import P.M87273

@[expose] public section

noncomputable section
namespace w439130.V.w121505.v126221
open MvPolynomial w439130.V.w618655
open w439130.w966260.w930355 (v721114 w526300)
open w439130.V.w214750.v126221 (subst w738751)
open Fintype (card)

namespace w946554

theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem w325991 (L : ℕ) : 0 < size L := Nat.pow_pos (by norm_num)

theorem w920146 {σ : Type} {X Y L L' : ℕ} {P : MvPolynomial σ ℤ} (hP : v721114 X (size L) P) (hXY : X ≤ Y)
    (hY : 1 ≤ Y) (hL : L ≤ L') : v721114 Y (size L') P :=
  ⟨hP.1.trans (w666759 hL),
    hP.2.trans ((Nat.pow_le_pow_left hXY _).trans (Nat.pow_le_pow_right hY (w666759 hL)))⟩

theorem w380956 {d n : ℕ} (h : d ≤ n) (hn : 1 ≤ n) : d ^ d ≤ n ^ n :=
  (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right hn h)

end w946554

open w946554 in
theorem w870789 : w946554 := by
  intro w147444 w094007 w440632 s τ _ _ a X L ℓ m J p ω U hsa w827914 w607778 hm hX w317217 hns
  simp only [w603520, not_forall, not_not, exists_prop] at hns
  obtain ⟨H, w152520, w375113, w553054⟩ := hns
  by_cases hsub : subst p H = 0
  · obtain ⟨H', w231329, w795580, hcoeff, w846190⟩ := w147444 (Fin s) U p H w152520 hsub
    refine Or.inl fun hno => hno H' w231329 ⟨w795580.trans w375113.1, fun b => ?_⟩ w846190
    obtain ⟨e, he⟩ := hcoeff b
    rw [he]
    exact w375113.2 e
  · obtain ⟨ρ, hρ, het⟩ := w317217
    obtain ⟨j, hj, H'', w795580, hnorm, w844652⟩ := w094007 (Fin s) τ p U ρ ω H het hsub w553054
    refine Or.inr ⟨j, hj, Function.update ρ j H'', fun i => ?_, w844652⟩
    have hXY : X ≤ max X ⌈Real.exp (J / m)⌉₊ := le_max_left _ _
    have hY : 1 ≤ max X ⌈Real.exp (J / m)⌉₊ := by omega
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have hcard : card (Fin s ⊕ U) ≤ a := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have := Finset.card_le_univ U
        omega
      have hbound := w440632 (Fin s ⊕ U) a ℓ m X J H hcard w827914 hm hX w375113
      refine ⟨w795580.trans (w375113.1.trans (w666759 (by omega))), hnorm.trans (le_trans ?_ hbound)⟩
      exact Nat.mul_le_mul_right _ (w380956 w375113.1 (w325991 ℓ))
    · rw [Function.update_of_ne hij]
      exact w920146 (hρ i) hXY hY w607778

end w439130.V.w121505.v126221
