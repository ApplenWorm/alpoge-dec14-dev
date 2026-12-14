module
public import P.M38245

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem w906233 (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem w924115 {S : Subalgebra F K} {x : K} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : S))

private theorem w802934 {R : Type*} [CommRing R] [Algebra R K] {p : K[X]} (hp : p.Monic)
    (hc : ∀ i, IsIntegral R (p.coeff i)) {v : K} (w573381 : p.eval₂ (RingHom.id K) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, w693447⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at w573381
  exact isIntegral_trans v ⟨q, w693447, w573381⟩

theorem v063466 {u : K} : η.v024771 u ↔ ∃ P : F[X][Y], P.Monic ∧ aevalAeval η.T u P = 0 := by
  let φ : F[X] →+* Algebra.adjoin F {η.T} :=
    (aeval (⟨η.T, Algebra.self_mem_adjoin_singleton F η.T⟩ : Algebra.adjoin F {η.T})).toRingHom
  have e : (algebraMap (Algebra.adjoin F {η.T}) K).comp φ = (aeval η.T).toRingHom :=
    ringHom_ext (fun a => by simp [φ]) (by simp [φ])
  simp_rw [w906233]
  constructor
  · rintro ⟨p, pm, hp⟩
    have hφ : Function.Surjective φ := by
      rintro ⟨a, ha⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact ⟨q, Subtype.ext (by simp [φ, aeval_subalgebra_coe])⟩
    obtain ⟨q, hq, -, w693447⟩ := lifts_and_natDegree_eq_and_monic
      ((lifts_iff_coeff_lifts p).2 fun n => hφ _) pm
    exact ⟨q, w693447, by rw [← e, ← eval₂_map, hq]; exact hp⟩
  · rintro ⟨P, hP, hu⟩
    exact ⟨P.map φ, hP.map φ, by rw [eval₂_map, e]; exact hu⟩

private theorem w156274 : IsIntegral (Algebra.adjoin F {η.T⁻¹}) η.T⁻¹ :=
  w924115 (Algebra.self_mem_adjoin_singleton F _)

private theorem w176089 {D : ℕ} : η.v702672 D 0 :=
  ⟨isIntegral_zero, by rw [zero_div]; exact isIntegral_zero⟩

private theorem w816094 : η.v702672 0 1 :=
  ⟨isIntegral_one, by rw [pow_zero, div_one]; exact isIntegral_one⟩

private theorem w551756 : η.v702672 1 η.T :=
  ⟨w924115 (Algebra.self_mem_adjoin_singleton F _), by
    rw [pow_one, div_self η.transcendental.ne_zero]; exact isIntegral_one⟩

theorem v702672.mono {D D' : ℕ} {u : K} (h : η.v702672 D u) (hD : D ≤ D') : η.v702672 D' u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  refine ⟨h.1, ?_⟩
  rw [pow_add, ← div_div, div_eq_mul_inv _ (η.T ^ k), ← inv_pow]
  exact h.2.mul (w156274.pow k)

theorem v702672.add {D : ℕ} {u w : K} (h : η.v702672 D u) (h' : η.v702672 D w) : η.v702672 D (u + w) :=
  ⟨IsIntegral.add h.1 h'.1, by rw [add_div]; exact h.2.add h'.2⟩

theorem v702672.smul {D : ℕ} {u : K} (h : η.v702672 D u) (c : F) : η.v702672 D (c • u) :=
  ⟨IsIntegral.smul c h.1, by rw [smul_div_assoc]; exact h.2.smul c⟩

theorem v702672.mul {D D' : ℕ} {u w : K} (h : η.v702672 D u) (h' : η.v702672 D' w) :
    η.v702672 (D + D') (u * w) :=
  ⟨IsIntegral.mul h.1 h'.1, by rw [pow_add, mul_div_mul_comm]; exact h.2.mul h'.2⟩

theorem v702672.pow {D : ℕ} {u : K} (h : η.v702672 D u) (j : ℕ) : η.v702672 (j * D) (u ^ j) :=
  ⟨IsIntegral.pow h.1 j, by rw [Nat.mul_comm j D, pow_mul, ← div_pow]; exact h.2.pow j⟩

theorem w587001 {ι : Type*} {D : ℕ} (s : Finset ι) {u : ι → K} (h : ∀ i ∈ s, η.v702672 D (u i)) :
    η.v702672 D (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w176089
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w877441 {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.v702672 D (aeval η.T Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine w587001 _ fun i hi => ((w551756.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem w081334 {ι : Type*} (s : Finset ι) {D : ι → ℕ} {u : ι → K} (h : ∀ i ∈ s, η.v702672 (D i) (u i)) :
    η.v702672 (∑ i ∈ s, D i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact w816094
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w435129 {ι : Type*} [Fintype ι] {D : ℕ} {u : ι → K} (h : ∀ i, η.v702672 D (u i))
    (γ : ι → ℕ) : η.v702672 ((∑ i, γ i) * D) (∏ i, u i ^ γ i) := by
  rw [Finset.sum_mul]
  exact w081334 Finset.univ fun i _ => (h i).pow (γ i)

theorem w185986 {D : ℕ} {u : K} {P : F[X][Y]} (hP : P.Monic) (hu : aevalAeval η.T u P = 0)
    (hD : ∀ j, (P.coeff j).natDegree ≤ (P.natDegree - j) * D) : η.v702672 D u := by
  refine ⟨v063466.2 ⟨P, hP, hu⟩, ?_⟩
  rw [w906233] at hu
  have w432456 : ((P.map (aeval η.T).toRingHom).scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K)
      (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) (by rw [eval₂_map, RingHom.id_comp]; exact hu)
  rw [div_eq_inv_mul, ← inv_pow]
  refine w802934 ((monic_scaleRoots_iff _).2 (hP.map _)) (fun i => ?_) w432456
  rw [coeff_scaleRoots, hP.natDegree_map, coeff_map, ← pow_mul, inv_pow, ← div_eq_mul_inv,
    Nat.mul_comm D]
  exact (w877441 (hD i)).2

theorem w284236 {D : ℕ} {y : K} (hy : η.v702672 1 y) {A : F[X][Y]}
    (hA : ∀ i j, (A.coeff j).coeff i ≠ 0 → i + j ≤ D) : η.v702672 D (aevalAeval η.T y A) := by
  rw [w906233, eval₂_eq_sum_range]
  refine w587001 _ fun j _ => ?_
  by_cases hj : j ≤ D
  · have hd : (A.coeff j).natDegree ≤ D - j := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      by_contra h0
      have := hA i j h0
      omega
    exact ((w877441 hd).mul (hy.pow j)).mono (by omega)
  · have h0 : A.coeff j = 0 := Polynomial.ext fun i => by
      rw [coeff_zero]
      by_contra h0
      have := hA i j h0
      omega
    rw [h0, map_zero, zero_mul]
    exact w176089

theorem w004715 {ι : Type*} {D k : ℕ} {b : ι → K} (h : ∀ i, η.v702672 D (η.triv k (b i))) {s : K}
    (hs : s ∈ Submodule.span F (Set.range b)) : η.v702672 D (η.triv k s) := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => rw [map_zero]; exact w176089
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul a x _ hx => rw [map_smul]; exact hx.smul a

end Frame

end w439130.w250134
