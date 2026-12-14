import Mathlib
import P.M44476
import P.M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w453161

open MvPolynomial w733392.G

theorem w558822 {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ) :
    w061632 f = ∑ i ∈ (finSuccEquiv ℤ n f).support, w061632 ((finSuccEquiv ℤ n f).coeff i) := by
  classical
  unfold w061632
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun M _ => (⟨M 0, Finsupp.tail M⟩ : Σ _ : ℕ, Fin n →₀ ℕ))
    (fun p _ => Finsupp.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    have h : ((finSuccEquiv ℤ n f).coeff (M 0)).coeff (Finsupp.tail M) ≠ 0 := by
      rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail]; exact mem_support_iff.1 hM
    refine Finset.mem_sigma.2 ⟨?_, mem_support_iff.2 h⟩
    rw [Polynomial.mem_support_iff]
    intro h0; rw [h0] at h; exact h (by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  · intro p hp
    obtain ⟨-, h2⟩ := Finset.mem_sigma.1 hp
    rw [mem_support_iff, finSuccEquiv_coeff_coeff] at h2
    exact mem_support_iff.2 h2
  · intro M _; exact Finsupp.cons_tail M
  · intro p _; simp [Finsupp.cons_zero, Finsupp.tail_cons]
  · intro M _
    simp only
    rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail]

theorem w108365 {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ) :
    w061632 f = ∑ i ∈ Finset.range ((finSuccEquiv ℤ n f).natDegree + 1),
      w061632 ((finSuccEquiv ℤ n f).coeff i) := by
  classical
  rw [w558822]
  apply Finset.sum_subset (Polynomial.supp_subset_range_natDegree_succ)
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi]
  simp [w061632]

theorem w616130 {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ) (D : ℕ)
    (h : ∀ i, (finSuccEquiv ℤ n f).coeff i ≠ 0 →
      ((finSuccEquiv ℤ n f).coeff i).totalDegree + i ≤ D) : f.totalDegree ≤ D := by
  classical
  apply Finset.sup_le
  intro M hM
  have hc : ((finSuccEquiv ℤ n f).coeff (M 0)).coeff (Finsupp.tail M) ≠ 0 := by
    rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail]; exact mem_support_iff.1 hM
  have w713276 : (finSuccEquiv ℤ n f).coeff (M 0) ≠ 0 := fun h0 => hc (by rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  have h1 := h (M 0) w713276
  have h2 : (Finsupp.tail M).sum (fun _ e => e) ≤ ((finSuccEquiv ℤ n f).coeff (M 0)).totalDegree :=
    le_totalDegree (mem_support_iff.2 hc)
  have h3 : M.sum (fun _ e => e) = M 0 + (Finsupp.tail M).sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp [Finsupp.tail_apply]
  rw [h3]; omega

theorem w120944 {σ τ : Type} (g : σ → τ) (hg : Function.Injective g)
    (p : MvPolynomial σ ℤ) : w061632 (rename g p) = w061632 p := by
  classical
  unfold w061632
  rw [support_rename_of_injective hg, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m _
    rw [coeff_rename_mapDomain g hg]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective hg h

theorem w797177 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (D : ℕ) (hD : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ n := by
  classical
  have hle : ∀ m ∈ p.support, ∀ i, m i ≤ D := by
    intro m hm i
    have h1 := le_totalDegree hm
    have h2 : m i ≤ m.sum (fun _ e => e) := by
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _
    omega
  have : p.support.card ≤ (Finset.univ : Finset (Fin n → Fin (D + 1))).card := by
    refine Finset.card_le_card_of_injOn
      (fun m => fun i => (⟨min (m i) D, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (D + 1)))
      (fun _ _ => Finset.mem_univ _) ?_
    intro a ha b hb hab
    ext i
    have := congrFun hab i
    simp only [Fin.mk.injEq] at this
    rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at this
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

theorem w688772 {σ : Type} (p : MvPolynomial σ ℤ) (B : ℕ)
    (h : ∀ m, |p.coeff m| ≤ (B : ℤ)) : w061632 p ≤ p.support.card * B := by
  unfold w061632
  calc ∑ m ∈ p.support, (p.coeff m).natAbs ≤ ∑ _m ∈ p.support, B := by
        apply Finset.sum_le_sum; intro m _
        have h' : ((p.coeff m).natAbs : ℤ) ≤ B := by rw [Int.natCast_natAbs]; exact h m
        exact_mod_cast h'
    _ = p.support.card * B := by rw [Finset.sum_const, smul_eq_mul]

end w733392.X.w453161
