import Mathlib

set_option autoImplicit false

noncomputable section

open MvPolynomial Matrix

namespace w675311.w570988

theorem w067874 {A R S : Type} [CommRing A] [IsDomain A] [Fintype R] [Fintype S] (T : Matrix R S A) :
    ∃ u : A, u ≠ 0 ∧ ∃ W : Matrix S R A, T * W * T = u • T := by
  classical
  let j := algebraMap A (FractionRing A)
  obtain ⟨g, hg⟩ := (T.map j).toLin'.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
  have e : T.map j * g'.toMatrix' * T.map j = T.map j := Matrix.toLin'.injective (LinearMap.ext fun v => by
    rw [toLin'_mul, toLin'_mul, Matrix.toLin'_toMatrix']
    have a : g' ((T.map j).toLin' v) = g ((T.map j).toLin'.rangeRestrict v) := DFunLike.congr_fun hg' ((T.map j).toLin'.rangeRestrict v)
    have b : (T.map j).toLin' (g ((T.map j).toLin'.rangeRestrict v)) = (T.map j).toLin' v :=
      congrArg Subtype.val (DFunLike.congr_fun hg ((T.map j).toLin'.rangeRestrict v))
    exact (congrArg (T.map j).toLin' a).trans b)
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun p : S × R => g'.toMatrix' p.1 p.2
  choose W hW using hu
  have w638097 : (of fun s r => W (s, r)).map j = (u : A) • g'.toMatrix' := Matrix.ext fun s r => hW (s, r)
  refine ⟨u, nonZeroDivisors.coe_ne_zero u, of fun s r => W (s, r), Matrix.map_injective (IsFractionRing.injective A (FractionRing A)) ?_⟩
  show (T * of (fun s r => W (s, r)) * T).map j = ((u : A) • T).map j
  rw [Matrix.map_mul, Matrix.map_mul, w638097, Matrix.mul_smul, Matrix.smul_mul, e]
  exact Matrix.ext fun r s => (Algebra.smul_def _ _).trans (map_mul j _ _).symm

theorem w684624 {B σ : Type} [CommRing B] (α : σ →₀ ℕ) : (0 : MvPolynomial σ B).coeff α = 0 := by simp

theorem w860202 {A S κ σ : Type} [CommRing A] [IsDomain A] [Fintype S] [Fintype κ] (b : S → κ → MvPolynomial σ A) :
    ∃ u : A, u ≠ 0 ∧ ∃ Z : S → S → A, (∀ t j, ∑ s, C (Z s t) * b s j = 0) ∧ ∀ (L : Type) [CommRing L] (φ : A →+* L) (v : S → L),
      (∀ j, ∑ s, C (v s) * MvPolynomial.map φ (b s j) = 0) → ∀ s, ∑ t, φ (Z s t) * v t = φ u * v s := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (σ →₀ ℕ), ∀ s j, (b s j).support ⊆ F :=
    ⟨Finset.univ.biUnion fun p : S × κ => (b p.1 p.2).support, fun s j =>
      Finset.subset_biUnion_of_mem (fun p : S × κ => (b p.1 p.2).support) (Finset.mem_univ (s, j))⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (κ × F) S A, ∀ j α s, T (j, α) s = (b s j).coeff α := ⟨of fun p s => (b s p.1).coeff p.2, fun _ _ _ => rfl⟩
  obtain ⟨u, u0, W, e⟩ := w067874 T
  refine ⟨u, u0, (u • 1 - W * T : Matrix S S A), fun t j => MvPolynomial.ext _ _ fun α => ?_, fun L _ φ v h s => ?_⟩
  · simp only [coeff_sum, coeff_C_mul, w684624]
    by_cases m : α ∈ F
    · have z : T * (u • 1 - W * T : Matrix S S A) = 0 := by rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]
      exact (Finset.sum_congr rfl fun s _ => (mul_comm _ _).trans (congrArg (· * _) (hT j ⟨α, m⟩ s).symm)).trans (congrFun (congrFun z (j, ⟨α, m⟩)) t)
    · exact Finset.sum_eq_zero fun s _ => by rw [notMem_support_iff.1 fun n => m (hF s j n), mul_zero]
  · have z : T.map φ *ᵥ v = 0 := funext fun ⟨j, α⟩ => by
      have := congrArg (fun p : MvPolynomial σ L => p.coeff α.1) (h j)
      simp only [coeff_sum, coeff_C_mul, w684624, coeff_map] at this
      exact (Finset.sum_congr rfl fun s _ => (mul_comm _ _).trans (congrArg (fun a => v s * φ a) (hT j α s))).trans this
    have w : (W * T).map φ *ᵥ v = 0 := by rw [Matrix.map_mul, ← mulVec_mulVec, z, mulVec_zero]
    have w' : ∑ t, φ ((W * T) s t) * v t = 0 := congrFun w s
    show ∑ t, φ (u * (if s = t then 1 else 0) - (W * T) s t) * v t = _
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, w', sub_zero, mul_ite, mul_one, mul_zero,
      apply_ite φ, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {B J ι κ σ : Type} [CommRing B] [DecidableEq κ] (F : Finset (σ →₀ ℕ)) (r : ι → ℕ)

variable (B) in
def w097175 (n : ℕ) (α : σ →₀ ℕ) : MvPolynomial σ B := if α.degree = n then monomial α 1 else 0

def v345744 (M : κ → ι → MvPolynomial σ B) (G : J → MvPolynomial σ B) (s : ι × F ⊕ κ × J × F) (j : κ) : MvPolynomial σ B :=
  s.elim (fun p => M j p.1 * w097175 B (r p.1) p.2) fun p => if p.1 = j then -(monomial p.2.2.1 1 * G p.2.1) else 0

theorem w469350 (n : ℕ) (α : σ →₀ ℕ) : (w097175 B n α).IsHomogeneous n := by
  unfold w097175
  split_ifs with h
  · exact isHomogeneous_monomial _ h
  · exact isHomogeneous_zero _ _ _

theorem w804439 {L : Type} [CommRing L] (φ : B →+* L) (n : ℕ) (α : σ →₀ ℕ) : MvPolynomial.map φ (w097175 B n α) = w097175 L n α := by
  unfold w097175
  split_ifs <;> simp

theorem w199848 {L : Type} [CommRing L] (φ : B →+* L) (M : κ → ι → MvPolynomial σ B) (G : J → MvPolynomial σ B) (s : ι × F ⊕ κ × J × F) (j : κ) :
    MvPolynomial.map φ (v345744 F r M G s j) = v345744 F r (fun j i => MvPolynomial.map φ (M j i)) (fun l => MvPolynomial.map φ (G l)) s j := by
  rcases s with p | p
  · exact (map_mul _ _ _).trans (congrArg _ (w804439 φ _ _))
  · simp only [v345744, Sum.elim_inr]
    split_ifs <;> simp

theorem w777520 [Fintype J] [Fintype ι] [Fintype κ] (M : κ → ι → MvPolynomial σ B) (G : J → MvPolynomial σ B) (v : ι × F ⊕ κ × J × F → B) (j : κ) :
    ∑ s, C (v s) * v345744 F r M G s j = ∑ i, M j i * ∑ α : F, C (v (.inl (i, α))) * w097175 B (r i) α -
      ∑ l, (∑ α : F, C (v (.inr (j, l, α))) * monomial α.1 1) * G l := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single j, Fintype.sum_prod_type, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => mul_left_comm _ _ _
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [v345744, Sum.elim_inr, ite_true]
      ring
  · exact fun j' _ n => Finset.sum_eq_zero fun p _ => by simp [v345744, n]
  · exact fun h => absurd (Finset.mem_univ j) h

theorem v891008 {p : MvPolynomial σ B} (h : p.support ⊆ F) : ∑ α : F, C (p.coeff α) * monomial α.1 1 = p := by
  simp only [C_mul_monomial, mul_one]
  rw [Finset.sum_coe_sort F fun α => monomial α (p.coeff α)]
  exact ((p.as_sum).trans (Finset.sum_subset h fun α _ n => by rw [notMem_support_iff.1 n, map_zero])).symm

theorem w632132 {p : MvPolynomial σ B} {n : ℕ} (hp : p.IsHomogeneous n) (h : p.support ⊆ F) : ∑ α : F, C (p.coeff α) * w097175 B n α = p := by
  refine (Finset.sum_congr rfl fun α _ => ?_).trans (v891008 F h)
  unfold w097175
  split_ifs with e
  · rfl
  · rw [hp.coeff_eq_zero e, C_0, zero_mul, zero_mul]

end w675311.w570988
