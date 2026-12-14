module

public import P.M90199
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

noncomputable section
namespace w439130.w364882
open UniqueFactorizationMonoid Matrix

namespace w916886

variable {A : Type*} [CommRing A] {δ : ℕ}

def w368697 (N : Submodule A (Fin δ → A)) : Set A :=
  {μ | ∃ B : Matrix (Fin δ) (Fin δ) A, (∀ k, (fun i => B i k) ∈ N) ∧ B.det = μ}

def v415162 (N : Submodule A (Fin δ → A)) : Prop :=
  ∀ x : Fin δ → A, (∀ π : A, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ N) → x ∈ N

def w481559 (q : A) (N : Submodule A (Fin δ → A)) : ℕ :=
  sInf {n | ∃ μ ∈ w368697 N, μ ≠ 0 ∧ ¬q ^ (n + 1) ∣ μ}

theorem w777108 {N N' : Submodule A (Fin δ → A)} (h : N ≤ N') : w368697 N ⊆ w368697 N' :=
  fun _ ⟨B, hB, w557112⟩ => ⟨B, fun k => h (hB k), w557112⟩

theorem w680865 {N : Submodule A (Fin δ → A)} {B : Matrix (Fin δ) (Fin δ) A}
    (hB : ∀ k, (fun i => B i k) ∈ N) (c : Fin δ → A) : B *ᵥ c ∈ N := by
  have : B *ᵥ c = ∑ k, c k • fun i => B i k := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => N.smul_mem _ (hB k)

theorem w795888 {N : Submodule A (Fin δ → A)} {D : A} (hD : ∀ c, D • c ∈ N) : D ^ δ ∈ w368697 N :=
  ⟨D • (1 : Matrix (Fin δ) (Fin δ) A), fun k => hD fun i => (1 : Matrix (Fin δ) (Fin δ) A) i k, by
    simp⟩

theorem w462931 {q μ : A} {N : Submodule A (Fin δ → A)} (hμ : μ ∈ w368697 N) : q ^ w481559 q N ∣ μ := by
  by_contra h
  have h0 : μ ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  have hpos : w481559 q N ≠ 0 := by intro h'; rw [h', pow_zero] at h; exact h (one_dvd _)
  have : w481559 q N ≤ w481559 q N - 1 := Nat.sInf_le ⟨μ, hμ, h0, by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos)]⟩
  omega

variable [IsDomain A] [UniqueFactorizationMonoid A] [NormalizationMonoid A] [DecidableEq A]

theorem w001813 {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {k : ℕ} (h : q ^ k ∣ D ^ δ) :
    k ≤ δ * (normalizedFactors D).count q := by
  have w751579 := irreducible_of_normalized_factor q hq
  have h' := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k w751579.ne_zero)
    (pow_ne_zero δ hD0)).1 h
  rw [w751579.normalizedFactors_pow, normalize_normalized_factor q hq, normalizedFactors_pow] at h'
  have := Multiset.le_iff_count.1 h' q
  rwa [Multiset.count_replicate_self, Multiset.count_nsmul] at this

theorem w447854 {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) : δ * (normalizedFactors D).count q ∈ {n | ∃ μ ∈ w368697 N, μ ≠ 0 ∧ ¬q ^ (n + 1) ∣ μ} :=
  ⟨D ^ δ, w795888 hD, pow_ne_zero δ hD0, fun h => by have := w001813 hD0 hq h; omega⟩

theorem w180296 {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) : w481559 q N ≤ δ * (normalizedFactors D).count q :=
  Nat.sInf_le (w447854 hD0 hq hD)

theorem w099210 {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N N' : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) (h : N ≤ N') : w481559 q N' ≤ w481559 q N := by
  obtain ⟨μ, hμ, h0, hdvd⟩ := Nat.sInf_mem ⟨_, w447854 hD0 hq hD⟩
  exact Nat.sInf_le ⟨μ, w777108 h hμ, h0, hdvd⟩

theorem w199611 {D : A} (hD0 : D ≠ 0) {N N' : Submodule A (Fin δ → A)} (hD : ∀ c, D • c ∈ N)
    (w577065 : v415162 N) (hle : N ≤ N') (w713276 : ¬N' ≤ N) :
    ∃ q ∈ normalizedFactors D, w481559 q N' < w481559 q N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, w275712, w254376⟩ := SetLike.not_le_iff_exists.1 w713276
  refine w254376 (w577065 x fun π hπ => ?_)
  by_cases w606562 : π ∣ D
  swap
  · exact ⟨D, w606562, hD x⟩
  obtain ⟨q, hq, w250957⟩ := exists_mem_normalizedFactors_of_dvd hD0 hπ.irreducible w606562
  have w190203 : q ≠ 0 := (irreducible_of_normalized_factor q hq).ne_zero
  have w573381 : w481559 q N' = w481559 q N := le_antisymm (w099210 hD0 hq hD hle) (hcon q hq)
  obtain ⟨μ, ⟨B, hB, rfl⟩, -, hnd⟩ := Nat.sInf_mem ⟨_, w447854 hD0 hq hD (N := N)⟩
  have w157548 : ∀ k, q ^ w481559 q N ∣ cramer B x k := by
    intro k
    rw [cramer_apply, ← w573381]
    refine w462931 ⟨B.updateCol k x, fun l => ?_, rfl⟩
    by_cases hl : l = k
    · subst hl
      convert w275712 using 1
      funext i
      exact updateCol_self
    · convert hle (hB l) using 1
      funext i
      exact updateCol_ne hl
  choose d hd using w157548
  obtain ⟨μ₀, hμ₀⟩ : q ^ w481559 q N ∣ B.det := by
    rw [← w573381]
    exact w462931 (w777108 hle ⟨B, hB, rfl⟩)
  refine ⟨μ₀, fun h => hnd ?_, ?_⟩
  · rw [hμ₀, pow_succ]
    exact mul_dvd_mul_left _ (w250957.symm.dvd.trans h)
  · have hc : cramer B x = q ^ w481559 q N • d := by
      funext k
      simp [hd k]
    have key : q ^ w481559 q N • (μ₀ • x) = q ^ w481559 q N • (B *ᵥ d) := by
      rw [smul_smul, ← hμ₀, ← mulVec_cramer, hc, mulVec_smul]
    rw [smul_right_injective (Fin δ → A) (pow_ne_zero _ w190203) key]
    exact w680865 hB d

theorem w269131 {D : A} (hD0 : D ≠ 0) (N : ℕ → Submodule A (Fin δ → A)) (hmono : Monotone N)
    (hD : ∀ j c, D • c ∈ N j) (w577065 : ∀ j, v415162 (N j)) :
    ∃ j ≤ δ * Multiset.card (normalizedFactors D), N (j + 1) ≤ N j := by
  by_contra h
  push Not at h
  obtain ⟨T, hT⟩ : ∃ T, T = (normalizedFactors D).toFinset := ⟨_, rfl⟩
  set K := δ * Multiset.card (normalizedFactors D)
  have step : ∀ j ≤ K + 1, (∑ q ∈ T, w481559 q (N j)) + j ≤ ∑ q ∈ T, w481559 q (N 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hlt : (∑ q ∈ T, w481559 q (N (j + 1))) < ∑ q ∈ T, w481559 q (N j) :=
        Finset.sum_lt_sum (fun q hq => w099210 hD0 (Multiset.mem_toFinset.1 (hT ▸ hq)) (hD j) (hmono j.le_succ))
          (by
            obtain ⟨q, hq, hlt⟩ := w199611 hD0 (hD j) (w577065 j) (hmono j.le_succ) (h j (by omega))
            exact ⟨q, hT ▸ Multiset.mem_toFinset.2 hq, hlt⟩)
      have := ih (by omega)
      omega
  have hbound : (∑ q ∈ T, w481559 q (N 0)) ≤ K := by
    calc (∑ q ∈ T, w481559 q (N 0)) ≤ ∑ q ∈ T, δ * (normalizedFactors D).count q :=
          Finset.sum_le_sum fun q hq => w180296 hD0 (Multiset.mem_toFinset.1 (hT ▸ hq)) (hD 0)
      _ = K := by rw [hT, ← Finset.mul_sum, Multiset.toFinset_sum_count_eq]
  have := step (K + 1) le_rfl
  omega

end w916886

open MvPolynomial in
theorem w932471 {τ K : Type*} [Field K] [NormalizationMonoid (MvPolynomial τ K)]
    {D : MvPolynomial τ K} (hD0 : D ≠ 0) : Multiset.card (normalizedFactors D) ≤ D.totalDegree := by
  have w795580 : ∀ q : MvPolynomial τ K, Irreducible q → 1 ≤ q.totalDegree := by
    intro q hq
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hq.not_isUnit ?_
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hc : q.coeff 0 ≠ 0 := fun hc => hq.ne_zero (by rw [h0, hc, C_0])
    rw [h0]
    exact hc.isUnit.map C
  have key : ∀ s : Multiset (MvPolynomial τ K), (∀ q ∈ s, Irreducible q) →
      s.prod ≠ 0 ∧ Multiset.card s ≤ s.prod.totalDegree := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self a s)
      obtain ⟨h0, hle⟩ := ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.prod_cons, Multiset.card_cons, totalDegree_mul_of_isDomain ha.ne_zero h0]
      exact ⟨mul_ne_zero ha.ne_zero h0, by have := w795580 a ha; omega⟩
  obtain ⟨h0, hle⟩ := key _ fun q hq => irreducible_of_normalized_factor q hq
  obtain ⟨u, hu⟩ := prod_normalizedFactors hD0
  have := totalDegree_mul_of_isDomain h0 u.ne_zero
  rw [hu] at this
  omega

theorem w006186 : w465284 := by
  intro τ L _ _ _ δ e D M hinj _ hD0 hmono he w157548 w696391
  classical
  let _ : NormalizationMonoid (MvPolynomial τ ℚ) :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid).toNormalizationMonoid
  let φ : (Fin δ → MvPolynomial τ ℚ) →ₗ[MvPolynomial τ ℚ] L :=
    { toFun := fun c => ∑ i, c i • e i
      map_add' := fun c c' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  have hφ : ∀ c, φ c = ∑ i, c i • e i := fun _ => rfl
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := fun h => hD0 (hinj (h.trans (map_zero _).symm))
  have w651705 : ∀ x y : L, D • x = D • y → x = y := by
    intro x y h
    rw [Algebra.smul_def, Algebra.smul_def] at h
    exact mul_left_cancel₀ hD' h
  have hF : ∀ j c, φ c ∈ M j := fun j c =>
    hmono (Nat.zero_le j) (by rw [hφ]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i))
  let N : ℕ → Submodule (MvPolynomial τ ℚ) (Fin δ → MvPolynomial τ ℚ) := fun j =>
    Submodule.comap φ (Submodule.map (D • LinearMap.id) (M j))
  have hN : ∀ j c, c ∈ N j ↔ ∃ x ∈ M j, D • x = φ c := by
    intro j c
    simp [N, Submodule.mem_comap, Submodule.mem_map]
  have w432384 : Monotone N := fun i j hij c hc => by
    obtain ⟨x, hx, h⟩ := (hN i c).1 hc
    exact (hN j c).2 ⟨x, hmono hij hx, h⟩
  have w393929 : ∀ j c, D • c ∈ N j := fun j c => (hN j _).2 ⟨φ c, hF j c, (map_smul φ D c).symm⟩
  have w988040 : ∀ j, w916886.v415162 (N j) := by
    intro j c hc
    set x := (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * φ c
    have hx : D • x = φ c := by
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD', one_mul]
    refine (hN j c).2 ⟨x, w157548 j x fun π hπ => ?_, hx⟩
    obtain ⟨a, ha, hac⟩ := hc π hπ
    obtain ⟨y, hy, hya⟩ := (hN j _).1 hac
    refine ⟨a, ha, ?_⟩
    have : y = a • x := w651705 _ _ (by rw [hya, map_smul, ← hx, smul_comm])
    rw [← this]
    exact hy
  obtain ⟨j, hj, hle⟩ := w916886.w269131 hD0 N w432384 w393929 w988040
  refine ⟨j, hj.trans (Nat.mul_le_mul_left δ (w932471 hD0)), fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (w696391 (j + 1) x hx)
  obtain ⟨y, hy, hyc⟩ := (hN j c).1 (hle ((hN (j + 1) c).2 ⟨x, hx, by rw [hφ, hc]⟩))
  have hxy : y = x := w651705 _ _ (by rw [hyc, hφ, hc])
  rw [← hxy]
  exact hy

end w439130.w364882
