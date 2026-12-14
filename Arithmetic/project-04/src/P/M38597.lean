import P.M61363
import P.M04318

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open w439130.w772194.w438592.w265599.w655506

namespace w439130.w772194.w438592.w265599.w310281

open w439130.w772194

variable {N R : ℕ}

private def w542889 (y : v506607 N) : Fin N × Fin N → ℂ := fun p => y p.1 * star (y p.2)

private lemma w138081 : Continuous (w542889 (N := N)) := by
  unfold w542889
  fun_prop

private lemma w096872 {y y' : v506607 N} (hy : w142498 y = 1) (hy' : w142498 y' = 1)
    (h : w542889 y = w542889 y') : ∃ a : ℂ, ‖a‖ = 1 ∧ y' = a • y := by
  set a : ℂ := ∑ l, y' l * star (y l) with ha
  have hsq : ∀ v : v506607 N, (∑ l, v l * star (v l)) = ((w142498 v : ℝ) : ℂ) := by
    intro v
    simp only [w142498, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Complex.mul_conj' _
  have w961885 : y' = a • y := by
    funext p
    have hp : ∀ l, y' l * star (y l) * y p = y' l * (y' p * star (y' l)) := by
      intro l
      have := congrFun h (p, l)
      simp only [w542889] at this
      rw [← this]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.sum_mul, hp]
    have := hsq y'
    rw [hy', Complex.ofReal_one] at this
    calc y' p = y' p * ∑ l, y' l * star (y' l) := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨a, ?_, w961885⟩
  have hn : w142498 y' = ‖a‖ ^ 2 * w142498 y := by
    rw [w961885]
    simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hy, hy', mul_one] at hn
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith [sq_nonneg (‖a‖ - 1), sq_nonneg (‖a‖ + 1)]

private lemma w479272 (y : v506607 N) (Q : MvPolynomial (Fin N × Fin N) ℂ) :
    MvPolynomial.eval (w542889 y) (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q)) =
      star (MvPolynomial.eval (w542889 y) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
    simp [w542889, mul_comm]

private lemma w637713 {K : Set (Fin N × Fin N → ℂ)} (hK : IsCompact K)
    (hKs : ∀ M ∈ K, ∀ p, star (M p) = M p.swap) (g : (Fin N × Fin N → ℂ) → ℂ) (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ K, ‖MvPolynomial.eval M P - g M‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coords : Fin N × Fin N → C(K, ℂ) := fun p => ⟨fun M => M.1 p, (continuous_apply p).comp continuous_subtype_val⟩
  have heval : ∀ (Q : MvPolynomial (Fin N × Fin N) ℂ) (M : K),
      MvPolynomial.aeval coords Q M = MvPolynomial.eval M.1 Q := by
    intro Q M
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, coords]
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { (MvPolynomial.aeval coords).range with
      star_mem' := by
        rintro f ⟨Q, rfl⟩
        refine ⟨MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q), ?_⟩
        ext M
        change MvPolynomial.aeval coords _ M = star (MvPolynomial.aeval coords Q M)
        rw [heval, heval]
        obtain ⟨M, hM⟩ := M
        have w008207 : ∀ Q' : MvPolynomial (Fin N × Fin N) ℂ,
            MvPolynomial.eval M (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q')) =
              star (MvPolynomial.eval M Q') := by
          intro Q'
          induction Q' using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp_all
          | mul_X p i hp =>
            simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
            rw [hKs M hM i, mul_comm]
        exact w008207 Q }
  have hsep : A.SeparatesPoints := by
    intro M M' w713276
    have : M.1 ≠ M'.1 := fun h => w713276 (Subtype.ext h)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp this
    refine ⟨coords p, ⟨coords p, ⟨MvPolynomial.X p, by simp⟩, rfl⟩, hp⟩
  have w692779 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let w763547 : C(K, ℂ) := ⟨K.domRestrict g, hg.domRestrict⟩
  have hmem : w763547 ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, w692779]
    trivial
  obtain ⟨b, w203463, hb⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨Q, rfl⟩ := w203463
  refine ⟨Q, fun M hM => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := w763547) (g := MvPolynomial.aeval coords Q) ⟨M, hM⟩
  rw [heval, dist_comm, dist_eq_norm] at h1
  exact lt_of_le_of_lt h1 hb

private lemma w506459 {S : Set (v506607 N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, w142498 y = 1) (G : v506607 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c)
    (w713276 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (w138843 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ F : (Fin N × Fin N → ℂ) → Matrix (Fin R) (Fin R) ℂ, Continuous F ∧
      ∀ y ∈ S, (F (w542889 y)).IsHermitian ∧ G y (F (w542889 y)) := by
  classical
  choose! c0 w520419 w318940 using w713276
  let V : v506607 N → Set (v506607 N) := fun y => {z | ∀ᶠ z' in 𝓝 z, z' ∈ S → G z' (c0 y)}
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_setOfPred_eventually_nhds
  let O : S → Set (Fin N × Fin N → ℂ) := fun y => (w542889 '' (S \ V y))ᶜ
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    ((hS.diff (hVo y)).image w138081).isClosed.isOpen_compl
  have w926297 : ∀ (y : S), ∀ z ∈ S, w542889 z ∈ O y → G z (c0 y) := by
    intro y z hz w490566
    have hzV : z ∈ V y := by
      by_contra hn
      exact w490566 ⟨z, ⟨hz, hn⟩, rfl⟩
    exact hzV.self_of_nhds hz
  have hcover : w542889 '' S ⊆ ⋃ y : S, O y := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    rintro ⟨w, ⟨hw, hwV⟩, hwz⟩
    obtain ⟨a, ha, rfl⟩ := w096872 (hS1 z hz) (hS1 w hw) hwz.symm
    exact hwV (hloc _ hw _ (w138843 z hz _ (w318940 z hz) a ha hw))
  obtain ⟨t, ht⟩ := (hS.image w138081).elim_finite_subcover O hOo hcover
  let ι : Fin t.card → S := fun k => (t.equivFin.symm k : S)
  have w169494 : w542889 '' S ⊆ ⋃ k, O (ι k) := by
    intro M hM
    obtain ⟨y, w500833, w598112⟩ := mem_iUnion₂.mp (ht hM)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨y, w500833⟩, by simpa [ι] using w598112⟩
  obtain ⟨f, w412609, w654999, hf01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => hOo (ι k)) (hS.image w138081) w169494
  refine ⟨fun M => ∑ k, f k M • c0 (ι k), ?_, fun y hy => ?_⟩
  · exact continuous_finsetSum _ fun k _ => (f k).continuous.smul continuous_const
  · have hsum : ∑ k, f k (w542889 y) = 1 := by
      have := w654999 ⟨y, hy, rfl⟩
      simpa using this
    set T := Finset.univ.filter fun k => f k (w542889 y) ≠ 0
    have h1 : ∑ k ∈ T, f k (w542889 y) • c0 (ι k) = ∑ k, f k (w542889 y) • c0 (ι k) :=
      Finset.sum_filter_of_ne fun k _ hk h0 => hk (by rw [h0, zero_smul])
    have h2 : ∑ k ∈ T, f k (w542889 y) = 1 := by
      rw [Finset.sum_filter_ne_zero, hsum]
    have hmem := (hconv y hy).sum_mem (t := T) (fun k _ => (hf01 k _).1) h2 (fun k hk => by
      have hk' : f k (w542889 y) ≠ 0 := (Finset.mem_filter.mp hk).2
      have : w542889 y ∈ O (ι k) := w412609 k (subset_tsupport _ hk')
      exact ⟨w520419 _ (ι k).2, w926297 (ι k) y hy this⟩)
    rw [h1] at hmem
    exact hmem

private lemma w179783 {S : Set (v506607 N)} (hS : IsCompact S) (G : v506607 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (F : v506607 N → Matrix (Fin R) (Fin R) ℂ) (hF : Continuous F) (hFG : ∀ y ∈ S, G y (F y)) :
    ∃ ε > 0, ∀ y ∈ S, ∀ c : Matrix (Fin R) (Fin R) ℂ, (∀ i j, ‖c i j - F y i j‖ < ε) → G y c := by
  let W : Set (v506607 N × (Fin R → Fin R → ℂ)) :=
    {q | ∀ᶠ q' in 𝓝 q, q'.1 ∈ S → G q'.1 (Matrix.of q'.2)}
  have w909655 : IsOpen W := isOpen_setOfPred_eventually_nhds
  let T : Set (v506607 N × (Fin R → Fin R → ℂ)) := (fun y => (y, Matrix.of.symm (F y))) '' S
  have hT : IsCompact T := hS.image (continuous_id.prodMk hF)
  have w602375 : T ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hopen y hy (F y) (hFG y hy)
  obtain ⟨ε, hε, w444073⟩ := hT.exists_thickening_subset_open w909655 w602375
  refine ⟨ε, hε, fun y hy c hc => ?_⟩
  have hmem : ((y, Matrix.of.symm c) : v506607 N × (Fin R → Fin R → ℂ)) ∈ thickening ε T := by
    refine mem_thickening_iff.mpr ⟨(y, Matrix.of.symm (F y)), ⟨y, hy, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact hc i j
  exact (w444073 hmem).self_of_nhds hy

theorem w514494 {N R : ℕ} {S : Set (v506607 N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, w142498 y = 1) (G : v506607 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (w713276 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (w138843 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ, ∀ y ∈ S,
      (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).IsHermitian ∧
      G y (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)) := by
  classical
  have hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c := fun y hy c h =>
    ((continuous_id.prodMk continuous_const).tendsto y).eventually (hopen y hy c h)
  obtain ⟨F, hFc, hF⟩ := w506459 hS hS1 G hconv hloc w713276 w138843
  obtain ⟨ε, hε, w797408⟩ := w179783 hS G hopen (fun y => F (w542889 y)) (hFc.comp w138081)
    fun y hy => (hF y hy).2
  have hKs : ∀ M ∈ w542889 '' S, ∀ p, star (M p) = M p.swap := by
    rintro _ ⟨y, -, rfl⟩ p
    simp [w542889, mul_comm]
  have w018976 : ∀ i j, ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ w542889 '' S,
      ‖MvPolynomial.eval M P - F M i j‖ < ε := fun i j =>
    w637713 (hS.image w138081) hKs (fun M => F M i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hFc)).continuousOn hε
  choose P hP using w018976
  refine ⟨fun i j => (1 / 2 : ℂ) • (P i j + MvPolynomial.rename Prod.swap
    (MvPolynomial.map (starRingEnd ℂ) (P j i))), fun y hy => ?_⟩
  have hE : ∀ i j, MvPolynomial.eval (fun p => y p.1 * star (y p.2)) ((1 / 2 : ℂ) • (P i j +
      MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) (P j i)))) =
      (1 / 2 : ℂ) * (MvPolynomial.eval (w542889 y) (P i j) + star (MvPolynomial.eval (w542889 y) (P j i))) := by
    intro i j
    change MvPolynomial.eval (w542889 y) _ = _
    simp only [MvPolynomial.smul_eval, map_add, w479272]
  have w023467 := (hF y hy).1
  refine ⟨?_, w797408 y hy _ fun i j => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hE, star_mul', star_add, star_star]
    simp only [one_div, star_inv₀, RCLike.star_def, map_ofNat]
    ring
  · simp only [Matrix.of_apply, hE]
    have h1 := hP i j (w542889 y) ⟨y, hy, rfl⟩
    have h2 := hP j i (w542889 y) ⟨y, hy, rfl⟩
    have w428935 : F (w542889 y) i j = (1 / 2 : ℂ) * (F (w542889 y) i j + star (F (w542889 y) j i)) := by
      rw [w023467.apply i j]
      ring
    rw [w428935]
    have : (1 / 2 : ℂ) * (MvPolynomial.eval (w542889 y) (P i j) + star (MvPolynomial.eval (w542889 y) (P j i))) -
        (1 / 2 : ℂ) * (F (w542889 y) i j + star (F (w542889 y) j i)) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval (w542889 y) (P i j) - F (w542889 y) i j) +
          star (MvPolynomial.eval (w542889 y) (P j i) - F (w542889 y) j i)) := by
      rw [star_sub]
      ring
    rw [this, norm_mul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(MvPolynomial.eval (w542889 y) (P i j) - F (w542889 y) i j) +
          star (MvPolynomial.eval (w542889 y) (P j i) - F (w542889 y) j i)‖
        ≤ (1 / 2) * (‖MvPolynomial.eval (w542889 y) (P i j) - F (w542889 y) i j‖ +
          ‖MvPolynomial.eval (w542889 y) (P j i) - F (w542889 y) j i‖) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ < (1 / 2) * (ε + ε) := by gcongr
      _ = ε := by ring

end w439130.w772194.w438592.w265599.w310281
