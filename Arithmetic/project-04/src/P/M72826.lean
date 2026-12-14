import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w296979.S
open MvPolynomial IntermediateField Set Module
variable {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι]
theorem v777704 [DecidableEq ι] (w : ι → L) (b : ι → ℕ) {R : MvPolynomial ι k} (h : ∀ P, aeval w P = 0 → R ∣ P) (i : ι) (e : b i ≤ R.degreeOf i) :
    LinearIndependent k fun α : ∀ j, Fin (b j) => ∏ j, w j ^ (α j : ℕ) := by
  let f : (∀ j, Fin (b j)) → ι →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun j => (α j : ℕ)
  have w379032 : f.Injective := fun α β q => funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective q) i)
  refine Fintype.linearIndependent_iff.2 fun g z α => ?_
  have z0 : (∑ β, monomial (f β) (g β) : MvPolynomial ι k) = 0 := by
    obtain ⟨Q, q⟩ := h (∑ β, monomial (f β) (g β)) (by
      rw [map_sum, ← z]
      exact Finset.sum_congr rfl fun β _ => by rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Algebra.smul_def]; rfl)
    by_contra n
    have lt : degreeOf i (∑ β, monomial (f β) (g β) : MvPolynomial ι k) < b i := (degreeOf_lt_iff (α i).pos).2 fun s hs => by
      obtain ⟨β, -, hβ⟩ := Finset.mem_biUnion.1 (support_sum hs)
      rw [Finset.mem_singleton.1 (support_monomial_subset hβ)]
      exact (β i).2
    rw [q] at n lt
    rw [degreeOf_mul_eq (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)] at lt
    omega
  simpa [coeff_sum, coeff_monomial, w379032.eq_iff] using congrArg (·.coeff (f α)) z0
theorem v957260 {n v m : ℕ} (m0 : 0 < m) (w : Fin (n + 1) → L) {R : MvPolynomial (Fin (n + 1)) k} (h : ∀ P, aeval w P = 0 → R ∣ P) (U : ℕ → Submodule k L) [SetLike.GradedMonoid U]
    (fg : ∀ j, (U j).FG) (ev : ∀ᶠ j : ℕ in Filter.atTop, finrank k (U j) ≤ v * j ^ n) {g : L} (w586492 : g ≠ 0) (a : g ∈ U m) (a' : ∀ i, g * w i ∈ U m) :
    R.totalDegree ≤ (n + 1) * (v * ((n + 1) * m) ^ n) := by
  have key : ∀ i, R.degreeOf i ≤ v * ((n + 1) * m) ^ n := fun i => by
    obtain ⟨J₀, w513829⟩ := Filter.eventually_atTop.1 ev
    obtain ⟨J, w585370, w153466⟩ : ∃ J, J₀ ≤ J ∧ R.degreeOf i < J := ⟨J₀ + R.degreeOf i + 1, by omega, by omega⟩
    let b : Fin (n + 1) → ℕ := Function.update (fun _ => J) i (R.degreeOf i)
    have w521249 : ∀ j, b j ≤ J := fun j => by
      by_cases c : j = i
      · simp only [b, c, Function.update_self]; exact w153466.le
      · simp only [b, Function.update_of_ne c, le_refl]
    have w514551 := (v777704 w b h i (by simp only [b, Function.update_self, le_refl])).map' (LinearMap.mulLeft k (g ^ ((n + 1) * J))) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ w586492)))
    have mem : ∀ α : ∀ j, Fin (b j), g ^ ((n + 1) * J) * ∏ j, w j ^ (α j : ℕ) ∈ U ((n + 1) * J * m) := fun α => by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ((Finset.sum_le_card_nsmul Finset.univ (fun j => (α j : ℕ)) J fun j _ => (α j).2.le.trans (w521249 j)).trans_eq (by simp : _ = (n + 1) * J))
      have := SetLike.mul_mem_graded (SetLike.prod_pow_mem_graded U (fun _ => m) (fun j => g * w j) (F := Finset.univ) (fun j => (α j : ℕ)) fun j _ => a' j) (SetLike.pow_mem_graded t a)
      rw [← Finset.sum_smul, ← add_smul, ← ht, smul_eq_mul] at this
      convert this using 1
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ht, pow_add]
      ring
    have := Module.Finite.iff_fg.2 (fg ((n + 1) * J * m))
    have w532452 : LinearIndependent k fun α => (⟨_, mem α⟩ : U ((n + 1) * J * m)) := LinearIndependent.of_comp (Submodule.subtype _) w514551
    have c := w532452.fintype_card_le_finrank.trans (w513829 _ (w585370.trans ((Nat.le_mul_of_pos_left J n.succ_pos).trans (Nat.le_mul_of_pos_right _ m0))))
    rw [Fintype.card_pi] at c
    simp only [Fintype.card_fin, b] at c
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
      Nat.add_sub_cancel, mul_right_comm, mul_pow, ← mul_assoc] at c
    exact Nat.le_of_mul_le_mul_right c (pow_pos (by omega) _)
  refine Finset.sup_le fun s hs => ?_
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => (monomial_le_degreeOf i hs).trans (key i)).trans_eq (by simp)
theorem v952775 {n v m δ : ℕ} (hm : m = 2 ^ 2 ^ (n + 12)) (h : δ ≤ (n + 1) * (v * ((n + 1) * m) ^ n)) : (δ + 2) ^ 2 ^ (2 * (n + 1) + 24) ≤ (v + 2) ^ 2 ^ (4 * n + 44) := by
  rw [show 4 * n + 44 = n + 12 + (n + 6) + (2 * (n + 1) + 24) by ring, pow_add 2 (n + 12 + (n + 6)), pow_mul (v + 2), pow_add 2 (n + 12)]
  refine Nat.pow_le_pow_left ?_ _
  have w570428 : n < 2 ^ n := n.lt_two_pow_self
  have a : n + 12 < 2 ^ (n + 12) := Nat.lt_two_pow_self
  have e : 2 * n + 2 ≤ 2 ^ (n + 6) := by rw [pow_add]; omega
  generalize 2 ^ (n + 12) = T at *
  have b : T < m := hm ▸ Nat.lt_two_pow_self
  have c : m ≤ (v + 2) ^ T := hm ▸ Nat.pow_le_pow_left (by omega) _
  have d : v + 2 ≤ (v + 2) ^ T := Nat.le_self_pow (by omega) _
  have f : n + 1 ≤ m := by omega
  have p : 0 < m * (m * m) ^ n := by have : 0 < m := by omega
                                     positivity
  calc δ + 2 ≤ m * (v * (m * m) ^ n) + 2 := Nat.add_le_add_right (h.trans (by gcongr)) 2
    _ ≤ (v + 2) * (m * (m * m) ^ n) := by rw [add_mul, mul_left_comm]; omega
    _ ≤ (v + 2) ^ T * ((v + 2) ^ T * ((v + 2) ^ T * (v + 2) ^ T) ^ n) := by gcongr
    _ = (v + 2) ^ (T * (2 * n + 2)) := by generalize v + 2 = x; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ e)
theorem gen [IsAlgClosed k] {w : ι → L} {R : MvPolynomial ι k} (z : aeval w R = 0) (h : ∀ P, aeval w P = 0 → R ∣ P) (P : MvPolynomial ι k) :
    aeval w P = 0 ↔ ∀ x ∈ {x : ι → k | ∀ A ∈ ({R} : Set (MvPolynomial ι k)), eval x A = 0}, eval x P = 0 := by
  refine ⟨fun u x hx => ?_, fun u => ?_⟩
  · obtain ⟨Q, rfl⟩ := h P u
    rw [map_mul, hx R rfl, zero_mul]
  have : P ∈ (Ideal.span {R}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    exact fun x hx => u x fun A e => hx A (Ideal.subset_span e)
  obtain ⟨t, ht⟩ := this
  obtain ⟨Q, q⟩ := Ideal.mem_span_singleton.1 ht
  exact eq_zero_of_pow_eq_zero (n := t) (by rw [← map_pow, q, map_mul, z, zero_mul])
end w258468.w296979.S
