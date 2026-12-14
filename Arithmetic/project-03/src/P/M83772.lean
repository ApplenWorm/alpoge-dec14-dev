module
public import P.M15964

@[expose] public section

universe u

namespace w439130.w611278.v100749

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type*} [CommRing B]

private lemma w990359 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : n ≤ m) :
    homogeneousComponent m (φ * ψ) = φ * homogeneousComponent (m - n) ψ := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule ι B) hφ h

private lemma w341509 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : m < n) : homogeneousComponent m (φ * ψ) = 0 := by
  rw [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule ι B) hφ
    (not_le.2 h)

private noncomputable def w318675 (e : ℤ) : Submodule B (MvPolynomial ι B) :=
  if 0 ≤ e then homogeneousSubmodule ι B e.toNat else ⊥

private lemma w771575 (C : w768258 ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.w189907 j d ↔ ∀ l, v l ∈ w318675 (d - C.twist j l) := by
  simp [w768258.w189907, w318675, Submodule.mem_pi]

private lemma w680356 {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ w318675 e) (he : 0 ≤ e) : p.IsHomogeneous e.toNat := by
  simpa [w318675, he] using hp

private lemma w694644 {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ w318675 e) (he : e < 0) : p = 0 := by
  simpa [w318675, not_le.2 he] using hp

private lemma w810199 {a p : MvPolynomial ι B} {s t d : ℤ}
    (ha : a ≠ 0 → ∃ n : ℕ, (n : ℤ) = s - t ∧ a.IsHomogeneous n)
    (hp : p ∈ w318675 (d - s)) : a * p ∈ w318675 (d - t) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨n, hn, hna⟩ := ha ha0
  rcases lt_or_ge (d - s) 0 with hs | hs
  · simp [w694644 hp hs]
  have hpe := w680356 hp hs
  have ht : 0 ≤ d - t := by omega
  simp only [w318675, ht, ↓reduceIte, mem_homogeneousSubmodule]
  convert hna.mul hpe using 1
  omega

private lemma w046390 (C : w768258 ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (w573381 : v ∈ C.w189907 (j + 1) d) :
    (C.diff j).mulVec v ∈ C.w189907 j d := by
  rw [w771575] at w573381 ⊢
  intro k
  rw [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun l _ ↦ w810199 (C.homogeneous j k l) (w573381 l)

private lemma w855132 (C : w768258 ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (w573381 : v ∈ C.w189907 (j + 1) d)
    {u : Fin (C.rank (j + 2)) → MvPolynomial ι B} (hu : (C.diff (j + 1)).mulVec u = v) :
    ∃ u' ∈ C.w189907 (j + 2) d, (C.diff (j + 1)).mulVec u' = v := by
  classical
  set u' : Fin (C.rank (j + 2)) → MvPolynomial ι B := fun l ↦
    if 0 ≤ d - C.twist (j + 2) l then homogeneousComponent (d - C.twist (j + 2) l).toNat (u l)
    else 0
  have hmem : u' ∈ C.w189907 (j + 2) d := by
    rw [w771575]
    intro l
    by_cases hl : 0 ≤ d - C.twist (j + 2) l
    · simp only [u', hl, ↓reduceIte, w318675, mem_homogeneousSubmodule]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [u', hl, ↓reduceIte]
      exact zero_mem _
  refine ⟨u', hmem, funext fun k ↦ ?_⟩
  have w182117 := (w771575 C).1 w573381 k
  have hwk := (w771575 C).1 (w046390 C (j + 1) hmem) k
  rcases lt_or_ge (d - C.twist (j + 1) k) 0 with hk | hk
  · rw [w694644 hwk hk, w694644 w182117 hk]
  rw [← homogeneousComponent_eq_self (w680356 w182117 hk), ← hu]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne (C.diff (j + 1) k l) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn, w794563⟩ := C.homogeneous (j + 1) k l h0
  replace hn : (n : ℤ) = C.twist (j + 2) l - C.twist (j + 1) k := hn
  rcases lt_or_ge (d - C.twist (j + 1) k).toNat n with hlt | hle
  · have hl : ¬0 ≤ d - C.twist (j + 2) l := by omega
    rw [w341509 w794563 hlt]
    simp only [u', hl, ↓reduceIte, mul_zero]
  · have hl : 0 ≤ d - C.twist (j + 2) l := by omega
    rw [w990359 w794563 hle]
    simp only [u', hl, ↓reduceIte]
    congr 3
    omega

theorem w761547 : w452573.{u} := by
  intro ι B _ _ C j
  refine ⟨fun d v w573381 ↦ w046390 C j w573381, fun d₀ ↦ ⟨fun h d hd v w573381 w961853 ↦ ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h d hd v w573381 w961853
    exact w855132 C j w573381 hu
  · intro h d hd v w573381 w961853
    obtain ⟨u, -, hu⟩ := h d hd v w573381 w961853
    exact ⟨u, hu⟩

end w439130.w611278.v100749
