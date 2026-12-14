module
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open w439130.V.w618655 MvPolynomial

namespace w485000

variable (σ : Type) [Fintype σ] (e : ℕ)

open scoped Classical in
def w798100 : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

open scoped Classical in
def w977728 : Finset (MvPolynomial σ ℤ) :=
  (Fintype.piFinset fun _ : w798100 σ e => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).image
    fun f => ∑ m : w798100 σ e, monomial (m : σ →₀ ℕ) (f m)

variable {σ e}

theorem w491233 : (w798100 σ e).card ≤ (e + 1) ^ Fintype.card σ := by
  classical
  unfold w798100
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

theorem w591306 : (w977728 σ e).card ≤ (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  unfold w977728
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
  have h1 : ((2 : ℤ) ^ e + 1 - -2 ^ e).toNat = 2 ^ (e + 1) + 1 := by
    have : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
    rw [this, pow_succ]
    generalize 2 ^ e = a
    omega
  rw [h1]
  exact Nat.pow_le_pow_right (by positivity) w491233

theorem w030427 {H : MvPolynomial σ ℤ} (hH : v992012 e H) : H ∈ w977728 σ e := by
  classical
  have hsupp : H.support ⊆ w798100 σ e := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun i => ?_, by simp⟩
    have h := ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hH.1
    rw [Finset.mem_range]
    omega
  unfold w977728
  refine Finset.mem_image.2 ⟨fun m => H.coeff m, Fintype.mem_piFinset.2 fun m => ?_, ?_⟩
  · rw [Finset.mem_Icc, ← abs_le]
    by_cases hm : (m : σ →₀ ℕ) ∈ H.support
    · have h := (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    · rw [notMem_support_iff.1 hm]
      simp
  · conv_rhs => rw [H.as_sum]
    rw [Finset.sum_coe_sort (w798100 σ e) (fun m => monomial m (H.coeff m))]
    exact (Finset.sum_subset hsupp fun m _ hm => by rw [notMem_support_iff.1 hm, monomial_zero]).symm

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w034647 {G : ℕ → ℕ} (hG : w767388 G) (e n : ℕ) :
    (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ G^[3] (e + n) := by
  set b := e + n
  have key : (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ (2 ^ (b + 2)) ^ ((b + 2) ^ (b + 2) + 1) := by
    rw [pow_succ (2 ^ (b + 2)) ((b + 2) ^ (b + 2))]
    have h2 : 2 ^ (e + 1) + 1 ≤ 2 ^ (b + 2) := by
      have := Nat.one_le_two_pow (n := e + 1)
      have h3 : 2 ^ (e + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_succ 2 (e + 1)] at h3
      omega
    have h4 : (e + 1) ^ n ≤ (b + 2) ^ (b + 2) :=
      (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h5 : e ≤ 2 ^ (b + 2) :=
      e.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by positivity) h4)) h5
  have h1 : (b + 2) ^ (b + 2) ≤ G b := hG.2 b
  have h2 : 2 ^ (b + 2) ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_left (by omega) _
  have w911673 : G (G b) < G (G (G b)) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)).trans_le (hG.2 (G (G b)))
  calc (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ (2 ^ (b + 2)) ^ ((b + 2) ^ (b + 2) + 1) := key
    _ ≤ (G b + 2) ^ ((b + 2) ^ (b + 2) + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G b) := hG.2 _
    _ ≤ G^[3] b := w911673.le

end w485000

open w485000 in
theorem w864035 {G : ℕ → ℕ} (hG : w767388 G) (e : ℕ) (σ : Type) [Fintype σ] :
    ∃ Q : MvPolynomial σ ℤ, v992012 (G^[3] (e + Fintype.card σ)) Q ∧
      (∀ {F : Type} [CommRing F] (t : σ → F), aeval t Q ≠ 0 → ¬ w536890 e t) ∧
      ∀ {K : Type} [Field K] [CharZero K] (t : σ → K), AlgebraicIndependent ℚ t → aeval t Q ≠ 0 := by
  classical
  set S := (w977728 σ e).filter fun H => H ≠ 0 ∧ v992012 e H
  refine ⟨∏ H ∈ S, H, ?_, ?_, ?_⟩
  · have w728137 : v992012 (S.card * e) (∏ H ∈ S, H) :=
      ((w951798 σ (MvPolynomial σ ℤ) e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S id
        fun H hH => (Finset.mem_filter.1 hH).2.2).2
    refine w586498 w728137 ?_
    calc S.card * e ≤ (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card σ * e :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans w591306)
      _ ≤ G^[3] (e + Fintype.card σ) := w034647 hG e _
  · intro F _ t hQ ⟨H, w152520, w954584, w757326⟩
    have hmem : H ∈ S := Finset.mem_filter.2 ⟨w030427 w954584, w152520, w954584⟩
    have hdvd := map_dvd (aeval t) (Finset.dvd_prod_of_mem (fun H : MvPolynomial σ ℤ => H) hmem)
    rw [w757326, zero_dvd_iff] at hdvd
    exact hQ hdvd
  · intro K _ _ t ht
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun H hH h0 => (Finset.mem_filter.1 hH).2.1 ?_
    rw [← aeval_map_algebraMap ℚ] at h0
    exact map_injective _ (algebraMap ℤ ℚ).injective_int
      (by rw [ht.eq_zero_of_aeval_eq_zero _ h0, map_zero])

end w387988.w430892.w870462
