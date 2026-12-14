import Mathlib

namespace w439130.w705092.Core.w178262.w631081

open MvPolynomial

private def w413576 (m D : ℕ) : Ideal (MvPolynomial (Fin m) ℂ) where
  carrier := {q | ∀ s ∈ q.support, D ≤ s.degree}
  add_mem' {a b} ha hb s hs := by
    classical
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    exacts [ha s h, hb s h]
  zero_mem' s hs := by simp at hs
  smul_mem' r q hq s hs := by
    classical
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r q hs)
    rw [map_add]
    exact le_add_left (hq b hb)

private theorem w449246 (m a b : ℕ) :
    w413576 m a * w413576 m b ≤ w413576 m (a + b) := by
  classical
  refine Ideal.mul_le.mpr fun r hr q hq s hs => ?_
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r q hs)
  rw [map_add]
  exact add_le_add (hr s₁ hs₁) (hq s₂ hs₂)

private theorem w235740 (m : ℕ) :
    Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) ℂ)) ≤ w413576 m 1 := by
  classical
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩ s hs
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
  subst hs
  simp

theorem w692611 {m D : ℕ} {q : MvPolynomial (Fin m) ℂ}
    (hq : q ∈ Ideal.span (Set.range MvPolynomial.X) ^ D) : ∀ s ∈ q.support, D ≤ s.degree := by
  suffices h : ∀ D, Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) ℂ)) ^ D ≤
      w413576 m D from h D hq
  intro D
  induction D with
  | zero => exact fun q _ s _ => Nat.zero_le _
  | succ D ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (w235740 m)).trans (w449246 m D 1)

theorem w385161 (n D : ℕ) : ∃ ι : Fin ((D + n).choose (n + 1)) → (Fin (n + 1) →₀ ℕ),
    Function.Injective ι ∧ ∀ j, (ι j).degree < D := by
  classical
  rcases D with _ | k
  · have h0 : (0 + n).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0]
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  · have hcard : Fintype.card (Sym (Fin (n + 2)) k) = (k + 1 + n).choose (n + 1) := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin, show n + 2 + k - 1 = k + (n + 1) by omega,
        show k + 1 + n = k + (n + 1) by omega, Nat.choose_symm_add]
    let e : Sym (Fin (n + 2)) k ≃ Fin ((k + 1 + n).choose (n + 1)) := Fintype.equivFinOfCardEq hcard
    let P : Fin ((k + 1 + n).choose (n + 1)) → {P : Fin (n + 2) → ℕ // ∑ i, P i = k} :=
      fun j => Sym.equivNatSumOfFintype (Fin (n + 2)) k (e.symm j)
    have hsum : ∀ j, ∑ i : Fin (n + 1), (P j).1 (Fin.castSucc i) + (P j).1 (Fin.last (n + 1)) = k := by
      intro j
      rw [← Fin.sum_univ_castSucc]
      exact (P j).2
    refine ⟨fun j => Finsupp.equivFunOnFinite.symm fun i => (P j).1 (Fin.castSucc i), ?_, ?_⟩
    · intro j j' hjj'
      have hc : ∀ i : Fin (n + 1), (P j).1 (Fin.castSucc i) = (P j').1 (Fin.castSucc i) := fun i => by
        simpa using DFunLike.congr_fun hjj' i
      have hl : (P j).1 (Fin.last (n + 1)) = (P j').1 (Fin.last (n + 1)) := by
        have h1 := hsum j
        have h2 := hsum j'
        rw [Finset.sum_congr rfl fun i _ => hc i] at h1
        omega
      have hP : P j = P j' := by
        apply Subtype.ext
        funext a
        induction a using Fin.lastCases with
        | last => exact hl
        | cast i => exact hc i
      exact e.symm.injective ((Sym.equivNatSumOfFintype (Fin (n + 2)) k).injective hP)
    · intro j
      rw [Finsupp.degree_eq_sum]
      have := hsum j
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      omega

theorem w796066 {m D N : ℕ} (ι : Fin N → (Fin m →₀ ℕ)) (hι : Function.Injective ι)
    (hD : ∀ j, (ι j).degree < D) (a : Fin N → ℂ)
    (h : ∑ j, MvPolynomial.monomial (ι j) (a j) ∈ Ideal.span (Set.range MvPolynomial.X) ^ D) : a = 0 := by
  classical
  funext j
  by_contra w713276
  have hcoeff : (∑ j', MvPolynomial.monomial (ι j') (a j')).coeff (ι j) = a j := by
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial, hι.eq_iff]
    simp
  have hmem : ι j ∈ (∑ j', MvPolynomial.monomial (ι j') (a j')).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact w713276
  exact absurd (w692611 h _ hmem) (not_le.mpr (hD j))

theorem w999782 {m : ℕ} (u : MvPolynomial (Fin m) ℂ) (hu : MvPolynomial.constantCoeff u ≠ 0)
    (D : ℕ) : ∃ v, u * v - 1 ∈ Ideal.span (Set.range MvPolynomial.X) ^ D := by
  classical
  set c₀ := MvPolynomial.constantCoeff u
  set w := u - MvPolynomial.C c₀
  have hw : w ∈ Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) ℂ)) := by
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [MvPolynomial.mem_support_iff] at hs
      apply hs
      simp [w, c₀, MvPolynomial.constantCoeff_eq]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs0
    exact ⟨i, Set.mem_univ _, by simpa using hi⟩
  set y := -(MvPolynomial.C c₀⁻¹) * w
  have hy : y ∈ Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) ℂ)) :=
    Ideal.mul_mem_left _ _ hw
  have hc : MvPolynomial.C c₀ * MvPolynomial.C c₀⁻¹ = (1 : MvPolynomial (Fin m) ℂ) := by
    rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hu' : u = MvPolynomial.C c₀ * (1 - y) := by
    simp only [y, w]
    linear_combination (-(u - MvPolynomial.C c₀)) * hc
  refine ⟨MvPolynomial.C c₀⁻¹ * ∑ i ∈ Finset.range D, y ^ i, ?_⟩
  have w969259 : (1 - y) * ∑ i ∈ Finset.range D, y ^ i = 1 - y ^ D := mul_neg_geom_sum y D
  have : u * (MvPolynomial.C c₀⁻¹ * ∑ i ∈ Finset.range D, y ^ i) - 1 = -(y ^ D) := by
    rw [hu']
    linear_combination ((1 - y) * ∑ i ∈ Finset.range D, y ^ i) * hc + w969259
  rw [this]
  exact neg_mem (Ideal.pow_mem_pow hy D)

end w439130.w705092.Core.w178262.w631081
