import P.M49747
import P.M81413
import P.M84796
import P.M41921

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w738162
open w541206 w541206.BaseChange v884413

variable {F : Type} [Field F]

private theorem w515638 {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

private theorem w511546 {K : Type} [Field K] {f : K⸨X⸩} {n : ℤ} (hn : f.coeff n ≠ 0)
    (hlt : ∀ m < n, f.coeff m = 0) : f.order = n ∧ f.leadingCoeff = f.coeff n := by
  have hf : f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have ho : f.order = n :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ((HahnSeries.le_order_iff_forall hf).2 hlt)
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho]⟩

private theorem w705775 {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := w511546 (f := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem w106240 (E : Type) [Field E] [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hA : w060579 g A) : w060579 g (v973109 A E) := by
  have key : ∀ k : ℕ, (∃ f ∈ v973109 A E, f.order = -(k : ℤ)) ↔ ∃ f ∈ A, f.order = -(k : ℤ) := by
    intro k
    constructor
    · rintro ⟨f, hf, hk⟩
      by_cases h0 : f = 0
      · refine ⟨0, A.zero_mem, ?_⟩
        rw [h0, HahnSeries.order_zero] at hk
        rw [HahnSeries.order_zero]
        exact hk
      · obtain ⟨a, ha, -, hao⟩ := w914300 E hA.1 hf h0
        exact ⟨a, ha, hao.trans hk⟩
    · rintro ⟨a, ha, hk⟩
      exact ⟨_, w857714 E ha, (w705775 (algebraMap F E) a).1.trans hk⟩
  refine ⟨fun f hf => ?_, ?_⟩
  · by_cases h0 : f = 0
    · simp [h0]
    · obtain ⟨a, ha, -, hao⟩ := w914300 E hA.1 hf h0
      exact hao ▸ hA.1 a ha
  · have w181343 : {k : ℕ | ∀ f ∈ v973109 A E, f.order ≠ -(k : ℤ)} = {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)} := by
      ext k
      have := key k
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.2 ⟨f, hf, hk⟩
        exact h f' hf' hk'
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.1 ⟨f, hf, hk⟩
        exact h f' hf' hk'
    rw [w181343]
    exact hA.2

private theorem w915022 {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
    (hb : ∀ k ∈ s, b k ≠ 0 ∧ (b k).order = -(k : ℤ)) (hc : ∀ k ∈ s, c k ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ s)
    (hmax : ∀ k ∈ s, k ≤ k₀) :
    (∑ k ∈ s, c k • b k).order = -(k₀ : ℤ) ∧
      (∑ k ∈ s, c k • b k).leadingCoeff = c k₀ * (b k₀).leadingCoeff := by
  have w800715 : ∀ k ∈ s, ∀ m : ℤ, m < -(k : ℤ) → (b k).coeff m = 0 := fun k hk m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hm)
  have htop : (∑ k ∈ s, c k • b k).coeff (-(k₀ : ℤ)) = c k₀ * (b k₀).leadingCoeff := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k₀]
    · rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk w713276
      have hlt : k < k₀ := lt_of_le_of_ne (hmax k hk) w713276
      rw [HahnSeries.coeff_smul, w800715 k hk _ (by omega), smul_zero]
    · intro h
      exact absurd hk₀ h
  have w713276 : c k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (hc k₀ hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := w511546 (htop ▸ w713276) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, w800715 k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem w231688 {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (hy : w371391 k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  obtain ⟨h1, h2⟩ := w511546 (hy.1 ▸ one_ne_zero) hy.2
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero (hy.1 ▸ one_ne_zero), h1, h2.trans hy.1⟩

private theorem w534805 {g : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : w374000 g v ι μ) :
    ∃ ι' : v973109 A E →ₐ[E] L⸨X⸩, w374000 g w ι' (algebraMap E' L μ) := by
  classical
  let ρ := v938832 (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, w515638, w515638, v907323, HahnSeries.map_C, ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := w637003 hA (E := E) κ
  obtain ⟨P, e, he, w477261⟩ := w131125 E hA
  refine ⟨ι', (map_ne_zero _).2 hι.1, fun f => ?_, fun k hk => ?_⟩
  · by_cases w029106 : f = 0
    · subst w029106
      simp
    obtain ⟨l, w464893, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (w477261 f.1 f.2)
    have hsupp : ∀ k ∈ l.support, k ∈ P := fun k hk => w464893 hk
    have w308160 : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      apply w029106
      ext1
      rw [← hl]
      simp
    set k₀ := l.support.max' w308160
    have hk₀ : k₀ ∈ l.support := l.support.max'_mem w308160
    have hmax : ∀ k ∈ l.support, k ≤ k₀ := fun k hk => l.support.le_max' k hk
    let b' : ℕ → L⸨X⸩ := fun k => if h : e k ∈ A then κ ⟨e k, h⟩ else 0
    have hb' : ∀ k ∈ l.support, b' k ≠ 0 ∧ (b' k).order = -(k : ℤ) ∧
        (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
      intro k hk
      have hA' := (he k (hsupp k hk)).1
      obtain ⟨-, ho, hlc⟩ := w231688 (he k (hsupp k hk)).2
      obtain ⟨w637900, w180760⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, v907323]
      obtain ⟨hm1, w304552⟩ := w705775 (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have w868510 : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, w304552, w180760]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, w637900]; exact ho, w868510⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, w868510]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      obtain ⟨h0, ho, hlc⟩ := w231688 (he k (hsupp k hk)).2
      obtain ⟨hm1, w304552⟩ := w705775 (algebraMap F E) (e k)
      refine ⟨?_, hm1.trans ho, by rw [w304552, hlc, map_one]⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, w304552, hlc, map_one]
      exact one_ne_zero
    have w654999 : f.1 = ∑ k ∈ l.support, l k • (e k).map (algebraMap F E) := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    have hmem : ∀ k ∈ l.support, (e k).map (algebraMap F E) ∈ v973109 A E := fun k hk =>
      w857714 E (he k (hsupp k hk)).1
    have hf : f = ∑ k ∈ l.support.attach,
        algebraMap E (v973109 A E) (l k.1) * ⟨(e k.1).map (algebraMap F E), hmem k.1 k.2⟩ := by
      ext1
      rw [w654999, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach l.support fun k => l k • (e k).map (algebraMap F E)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, w317732, Algebra.algebraMap_self,
        RingHom.id_apply]
    have w006292 : ι' f = ∑ k ∈ l.support, algebraMap E L (l k) • b' k := by
      rw [hf, map_sum, ← Finset.sum_attach l.support fun k => algebraMap E L (l k) • b' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA' := (he k.1 (hsupp k.1 k.2)).1
      rw [map_mul, AlgHom.commutes, w317732, show b' k.1 = κ ⟨e k.1, hA'⟩ by simp [b', hA'],
        ← hι' ⟨e k.1, hA'⟩]
    have w491568 : ∀ k ∈ l.support, l k ≠ 0 := fun k hk => Finsupp.mem_support_iff.1 hk
    obtain ⟨w122121, w251248⟩ := w915022 l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) w491568 hk₀ hmax
    obtain ⟨w687105, w741650⟩ := w915022 l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (w491568 k hk)) hk₀ hmax
    rw [w006292, w654999]
    refine ⟨w687105.trans w122121.symm, ?_⟩
    rw [w741650, w251248, w122121, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨w085608, w029106, ho, hlc, w573381⟩ := hι.2.2 k hk
    obtain ⟨hm1, w304552⟩ := w705775 (algebraMap E' L) w085608
    refine ⟨w085608.map (algebraMap E' L), Submodule.span_mono ?_ (w563119 (algebraMap E' L) w029106),
      hm1.trans ho, by rw [w304552, hlc, map_one], fun n => ?_⟩
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨⟨a.1.map (algebraMap F E), w857714 E a.2⟩, hι' a⟩
    · rw [HahnSeries.map_coeff]
      exact (hvw _).2 (w573381 n)

private theorem w288645 (w683356 : w262670) {E : Type} [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩} {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0) (hle : w493557 g A h) :
    w493557 g (v973109 A E) (finrank F E * h) := by
  obtain ⟨E', _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := w400494.w753737 F E E'
  obtain ⟨hinf, r, hr, w654999⟩ := w683356 E' L
  obtain ⟨w539228, w344415⟩ := w654999 ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, w539228, ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact w534805 hA (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact w534805 hA (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, w344415]
    linear_combination hd + h * hrank

theorem w059720 : w162839 := by
  intro _ w683356 F E _ _ _ _ _ g A h hA
  exact ⟨w106240 E hA, w288645 w683356 hA.1⟩

end w439130.w705092.w738162
