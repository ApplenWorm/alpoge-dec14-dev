module
public import P.M89556
public import P.M37357

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w735106
open Polynomial w439130.V.w618655 w439130.v262029.w988133.v645707.w764083

variable {τ ι : Type} [Fintype ι]

def w475112 (ρ : MvPolynomial ι ℤ) (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) (D : ℕ) :
    (MvPolynomial τ ℤ)[X] :=
  ∑ m ∈ ρ.support, ρ.coeff m • ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l))

theorem w785643 {K : Type} [Field K] (φ : MvPolynomial τ ℤ →+* K) (θ : K) (ρ : MvPolynomial ι ℤ)
    (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) {D : ℕ} (hD : ρ.totalDegree ≤ D)
    (hB : B.eval₂ φ θ ≠ 0) :
    (w475112 ρ A B D).eval₂ φ θ = B.eval₂ φ θ ^ D * MvPolynomial.aeval (fun l => (A l).eval₂ φ θ / B.eval₂ φ θ) ρ := by
  classical
  rw [w475112, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hz : ∀ z : ℤ, (z : (MvPolynomial τ ℤ)[X]).eval₂ φ θ = z := fun z => map_intCast (Polynomial.eval₂RingHom φ θ) z
  simp only [zsmul_eq_mul, eval₂_finsetSum, eval₂_mul, eval₂_pow, hz, eval₂_finsetProd]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ l, m l ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hD
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [pow_sub₀ _ hB hm']
  field_simp

def w329431 (d b k : ℕ) (F : (MvPolynomial τ ℤ)[X]) : Prop := v686540 (k * d) (k * (b + k * d + 1)) F

theorem w617789 (d b : ℕ) : w329431 d b 0 (1 : (MvPolynomial τ ℤ)[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [zero_mul]
  rw [coeff_one]
  split_ifs
  · exact w439130.w290523.w451509.v686540.w712283.w002415
  · exact w285555 0

theorem w511944 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : w329431 d b k X) (hF : v686540 d b F) :
    w329431 d b (k + 1) (X * F) := by
  refine w587752 (w779533 hX hF) (by ring_nf; omega) ?_
  nlinarith

theorem w745124 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : w329431 d b k X) (hF : v686540 d b F) (j : ℕ) :
    w329431 d b (k + j) (X * F ^ j) := by
  induction j with
  | zero => simpa using hX
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact w511944 ih hF

omit [Fintype ι] in
theorem w696734 {d b : ℕ} (A : ι → (MvPolynomial τ ℤ)[X]) (hA : ∀ l, v686540 d b (A l)) (m : ι → ℕ)
    (s : Finset ι) : w329431 d b (∑ l ∈ s, m l) (∏ l ∈ s, A l ^ m l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w617789 d b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    exact w745124 ih (hA a) _

theorem w198005 {d b k k' : ℕ} {F : (MvPolynomial τ ℤ)[X]} (h : w329431 d b k F) (hk : k ≤ k') : w329431 d b k' F :=
  w587752 h (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul hk (by nlinarith))

omit [Fintype ι] in
theorem w443692 {κ : Type} (s : Finset κ) (c : κ → ℤ) {e : ℕ} (hc : ∑ i ∈ s, (c i).natAbs ≤ 2 ^ e) {d b : ℕ}
    (T : κ → (MvPolynomial τ ℤ)[X]) (hT : ∀ i ∈ s, v686540 d b (T i)) : v686540 d (b + e) (∑ i ∈ s, c i • T i) := by
  classical
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans (hT i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hT i hi).2 k |>.1.trans (Nat.le_add_right _ _))
  · show w439130.w290523.w451509.v686540.w661807 _ ≤ _
    refine (w439130.w290523.w451509.v686540.w593870.w396325
      w439130.w290523.w451509.v686540.w480501 s _).trans ?_
    have w220495 : ∀ i ∈ s, w439130.w290523.w451509.v686540.w661807 ((c i • T i).coeff k) ≤ (c i).natAbs * 2 ^ b := by
      intro i hi
      rw [coeff_smul]
      have h2 : w439130.w290523.w451509.v686540.w661807 ((T i).coeff k) ≤ 2 ^ b := ((hT i hi).2 k).2
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      unfold w439130.w290523.w451509.v686540.w661807
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    calc _ ≤ ∑ i ∈ s, (c i).natAbs * 2 ^ b := Finset.sum_le_sum w220495
      _ = (∑ i ∈ s, (c i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ e * 2 ^ b := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (b + e) := by rw [← pow_add, add_comm]

theorem w762834 {d b D : ℕ} (ρ : MvPolynomial ι ℤ) (hρ : v992012 D ρ) (A : ι → (MvPolynomial τ ℤ)[X])
    (B : (MvPolynomial τ ℤ)[X]) (hA : ∀ l, v686540 d b (A l)) (hB : v686540 d b B) :
    v686540 (D * d) (D * (b + D * d + 1) + D) (w475112 ρ A B D) := by
  classical
  have w220495 : ∀ m ∈ ρ.support, w329431 d b D ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l)) := by
    intro m hm
    have hm' : ∑ l, m l ≤ D := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hρ.1
    have := w745124 (w696734 A hA (fun l => m l) Finset.univ) hB (D - ∑ l, m l)
    rwa [Nat.add_sub_cancel' hm'] at this
  have h := w443692 ρ.support (fun m => ρ.coeff m) (e := D) hρ.2 _ w220495
  exact w587752 h le_rfl (by omega)

end w439130.v262029.w988133.v645707.w735106
