module
public import P.M98314
public import P.M43686
public import P.M17096
public import P.M60395
public import P.M39187
public import P.M09011
public import P.M22354

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime] {τ : ℍ}

omit [Fact p.Prime] in
private lemma w205822 (hj : w949631 τ ≠ 0) (hj' : w949631 τ ≠ 1728)
    {u v : Fin 2 → ZMod p} (h : w709496 0 p u τ = w709496 0 p v τ) :
    w102959 p u τ = w102959 p v τ := by
  have hL := w506107 τ
  have hD0 : w062041 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, w383786, h0, div_zero]
  have w807787 : w235363 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, w383786, h0]
    simp
  have w965693 : w325411 τ ≠ 0 := by
    intro h0
    apply hj'
    have e : w062041 τ = w235363 τ ^ 3 / 1728 := by
      rw [w062041, h0]
      ring
    rw [← hL, w383786, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 w807787)]
  simp only [w709496] at h
  have hc : w235363 τ * w325411 τ / w062041 τ ≠ 0 :=
    div_ne_zero (mul_ne_zero w807787 w965693) hD0
  refine mul_left_cancel₀ hc ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact h

theorem w662004 (hj : w949631 τ ≠ 0) (hj' : w949631 τ ≠ 1728) {u v : Fin 2 → ZMod p}
    (hu : u ≠ 0) (w573381 : v ≠ 0) (h : w709496 0 p u τ = w709496 0 p v τ) : u = v ∨ u = -v := by
  have hX := w205822 hj hj' h
  by_contra w713276
  rw [not_or] at w713276
  exact ((w902043 (w603236 w017905)
    w202222) p u v hu w573381 w713276.1 w713276.2).1 τ hX

theorem w923198 (hp : 7 ≤ p) (hj : w949631 τ ≠ 0) (hj' : w949631 τ ≠ 1728)
    {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : ∀ v, v ≠ 0 → w709496 0 p (M *ᵥ v) τ = w709496 0 p (M' *ᵥ v) τ) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ M = ε • M' := by
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have w167635 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      M *ᵥ a = U *ᵥ (M' *ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    have w515705 : M *ᵥ a ≠ 0 := fun h0 => hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    have w830252 : M' *ᵥ a ≠ 0 := fun h0 => hM' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    rcases w662004 hj hj' w515705 w830252 (h a ha) with e | e
    · exact ⟨1, by simp, by rw [e, one_mulVec]⟩
    · exact ⟨-1, by simp, by rw [e, neg_mulVec, one_mulVec]⟩
  obtain ⟨U, hU, hMU⟩ := w253973 p _ M M' hp hcard w167635
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hMU, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton] at hU
    subst hU
    exact ⟨-1, Or.inr rfl, by rw [hMU, neg_one_mul, neg_one_smul]⟩

end w387988.v622112
