module
public import P.M37865
public import P.M26377
public import P.M14013
public import P.M90746
public import P.M44331
public import P.M77223
public import P.M52070
public import P.M29024
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

private theorem w795872 {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (ha' : w849085 n a') (hc' : w849085 n c') (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (w372404 S n a c E₁ E₂ v) (w372404 S n a' c' E₁ E₂ v) ≤ √(w521941 p n a a') + √(w521941 p n c c') := by
  have hl := (w418397 (p := p) hE v).1
  have h1 := w589569 S ha ha' hl.v206528
  have h2 := w589569 S hc hc' hl.snd
  unfold w372404 w501155
  refine (w903466.w933315 _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

private theorem w849052 {A C : ℕ → ℝ → ℝ≥0} (hA : w849085 n A) (hC : w849085 n C)
    (hCA : ∀ i, ∀ μ ∈ v383305 p, C i μ ≤ A i μ) (hE : w369767 (v908891 E₁ E₂)) {Δ : Type} {Z : w131897 → Δ}
    (w512847 : Indep (v908891 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z (y v))
    (s : OnePoint (ZMod p)) :
    w225675 (w372404 S n A C E₁ E₂ s ⊞₂ v812354 p N y s) ^ 2 = v376252 p n A A + v376252 p n C C + w225675 (v812354 p N y s) ^ 2 := by
  have hfix : v050344 Z (v812354 p N y s) := by
    refine w265864.w448632 (fun v w573381 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
    simpa only [w714229.w737623] using hy w hw
  have w660186 : w521195 (w372404 S n A C E₁ E₂ s) := by
    unfold w372404 w501155
    exact w560388.v362312.w797064 (w005909 S hA) (w005909 S hC) (w418397 (p := p) hE s).1
  have w062961 : v050344 (v908891 E₁ E₂) (w372404 S n A C E₁ E₂ s) := by
    have hu := (w418397 (p := p) hE s).1
    exact w158941.w005887 (v050344.mono (w061780.w811294 S hA (w369767.v206528 hu)) (w885806.w081025 E₁ E₂ s).1)
      (v050344.mono (w061780.w811294 S hC (w369767.snd hu)) (w885806.w081025 E₁ E₂ s).2)
  have h0 : w530770 (w372404 S n A C E₁ E₂ s) (v812354 p N y s) = 0 := w145035 w512847 w660186 w062961 hfix
  have hn : w225675 (w372404 S n A C E₁ E₂ s) ^ 2 = v376252 p n A A + v376252 p n C C := by
    rw [← w206583]
    exact w877101 S hA hA hC hC hCA hCA hE s
  rw [w903466.w909958, h0, hn]
  ring

private theorem w551179 {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ v383305 p, |(a m μ : ℝ) - a' m μ| ≤ δ) : w521941 p n a a' ≤ n * δ ^ 2 * (w099946 p).real (v383305 p) := by
  have hfin : IsFiniteMeasure (w099946 p) := w560388.w478601.w059650
  have w743437 : MeasurableSet (v383305 p) := w196528
  have key : ∀ i, w629832 p (w883580.v036057 p (a i)) (w883580.v036057 p (a' i)) ≤ δ ^ 2 * (w099946 p).real (v383305 p) := by
    intro i
    unfold w629832
    have hle : ∀ μ, (((w883580.v036057 p (a i) μ : ℝ≥0) : ℝ) - (w883580.v036057 p (a' i) μ : ℝ≥0)) ^ 2 ≤
        (v383305 p).indicator (fun _ => δ ^ 2) μ := by
      intro μ
      by_cases hμ : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ]
        have := h i μ hμ
        nlinarith [abs_le.1 this, sq_abs ((a i μ : ℝ) - a' i μ)]
      · simp [w883580.v036057, Set.indicator_of_notMem hμ]
    calc ∫ μ, (((w883580.v036057 p (a i) μ : ℝ≥0) : ℝ) - (w883580.v036057 p (a' i) μ : ℝ≥0)) ^ 2 ∂w099946 p
        ≤ ∫ μ, (v383305 p).indicator (fun _ => δ ^ 2) μ ∂w099946 p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            ((integrable_const (δ ^ 2)).indicator w743437) (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (w099946 p).real (v383305 p) := by
          rw [integral_indicator_const _ w743437, smul_eq_mul, mul_comm]
  unfold w521941
  calc ∑ i ∈ Finset.range n, w629832 p (w883580.v036057 p (a i)) (w883580.v036057 p (a' i))
      ≤ ∑ i ∈ Finset.range n, δ ^ 2 * (w099946 p).real (v383305 p) := Finset.sum_le_sum fun i _ => key i
    _ = n * δ ^ 2 * (w099946 p).real (v383305 p) := by simp [mul_assoc]

theorem w775639 (hW : w356041) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, w849085 n (a v))
    (hc : ∀ v, w849085 n (c v)) (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep (v908891 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z (y v)) (s : OnePoint (ZMod p)) :
    dist (v812354 p N (fun v => w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s ⊞₂ v812354 p N y s) ^ 2 ≤ w401640 p n N a c := by
  obtain ⟨K, hK⟩ := w661693 (N := N) hW ha hc hac
  set L : ℝ := (w099946 p).real (v383305 p) with hL
  set D : ℝ := dist (v812354 p N (fun v => w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s ⊞₂ v812354 p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + √(w401640 p n N a c + K * δ) + 2 * √(K * δ) ∧
        0 ≤ w401640 p n N a c + K * δ := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', w262958, w563258, hUc, -, hst, hint, w752278, -, hconst, -⟩ :=
      w119063 (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    have ha' : ∀ v, w849085 n (a' v) := fun v => (hst v).1
    have hc' : ∀ v, w849085 n (c' v) := fun v => (hst v).2
    obtain ⟨γ, φ, hγ, hφ, -, hfin, w423081, hnorm⟩ :=
      w036407 S hW ha' hc' hint hk hE w262958 w563258 hUc (fun v _ m i => hconst v m i) w512847 hy
    have hUI : ∀ i, U i ⊆ v383305 p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, w126071⟩ := w334891 S hW hk hE w262958 w563258 hUI γ hγ hφ
    have w795580 := w126071 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂ (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v))
    have w046396 := w628217.w661804 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂ (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v))
      hsfin (w739140 N y).fin
    have hn := hnorm s
    have H' : w628217.w421156 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂ (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v))
        (w784561 N fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) := w739140 N (fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v)
    have w048269 := H'.w822533 hfin
    rw [← w628217.w528274 (s := (v343061 (K := w702044 p) p) s), w423081 s] at w048269
    have hfd := w628217.w348189 (w813137 S n N U γ φ E₁ E₂ ⊞₂ w784561 N y)
      (w784561 N fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (v343061 (K := w702044 p) p) s)
    rw [w423081 s, w336367] at hfd
    have w240097 : w225675 (w784561 N fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) =
        w225675 (v812354 p N (fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := by
      rw [← w336367, w628217.w528274]
    rw [w240097] at w048269
    have w974735 := w942401 S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE w512847 hy s
    rw [← w694056 hW ha' hc' hint] at w974735
    have hA' := w897255 (N := N) hW ha' hc' hint
    have hC' := w156049 (N := N) hW ha' hc' hint
    have hT' := w849052 S hA' hC' (fun i μ hμ => (w649752 (N := N) hW ha' hc' hint i μ hμ).1) hE w512847 hy s
    have w476890 : dist (v812354 p N (fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (w372404 S n (w418272 N a' c') (w994188 N a' c') E₁ E₂ s ⊞₂ v812354 p N y s) ^ 2 ≤ w401640 p n N a' c' := by
      rw [dist_comm]
      have h0 : 0 ≤ dist (w372404 S n (w418272 N a' c') (w994188 N a' c') E₁ E₂ s ⊞₂ v812354 p N y s)
          (v812354 p N (fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := dist_nonneg
      nlinarith [hfd, w048269, w974735, hT', w795580, w046396, hn]
    obtain ⟨w430520, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint w752278
    have w076856 : 0 ≤ w401640 p n N a c + K * δ := by
      have := abs_le.1 w430520
      nlinarith [sq_nonneg (dist (v812354 p N (fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (w372404 S n (w418272 N a' c') (w994188 N a' c') E₁ E₂ s ⊞₂ v812354 p N y s))]
    refine ⟨?_, w076856⟩
    have d1 : dist (v812354 p N (fun v => w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (v812354 p N (fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
      have h1 := w628217.w348189 (w784561 N fun v => w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (w784561 N fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (v343061 (K := w702044 p) p) s)
      rw [w336367, w336367] at h1
      have h2 := (w739140 N fun v => w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v).v591684 H'
      rw [Finset.sum_map] at h2
      simp only [w714229.w737623] at h2
      refine h1.trans (h2.trans ?_)
      have w009678 : ∑ _v ∈ N, 2 * √(n * δ ^ 2 * L) = (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← w009678]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (w903466.w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (w795872 S (ha v) (hc v) (ha' v) (hc' v) hE v).trans ?_
      rw [two_mul]
      exact add_le_add
        (Real.sqrt_le_sqrt (w551179 fun m μ hμ => (w752278 v m μ hμ).1))
        (Real.sqrt_le_sqrt (w551179 fun m μ hμ => (w752278 v m μ hμ).2))
    have d2 : dist (v812354 p N (fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (w372404 S n (w418272 N a' c') (w994188 N a' c') E₁ E₂ s ⊞₂ v812354 p N y s) ≤
          √(w401640 p n N a c + K * δ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (w476890.trans (by linarith [(abs_le.1 w430520).2]))
    have d3 : dist (w372404 S n (w418272 N a' c') (w994188 N a' c') E₁ E₂ s ⊞₂ v812354 p N y s)
        (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s ⊞₂ v812354 p N y s) ≤ 2 * √(K * δ) := by
      refine (w903466.w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (w795872 S hA' hC' (w897255 hW ha hc hac) (w156049 hW ha hc hac) hE s).trans ?_
      exact add_le_add (Real.sqrt_le_sqrt hKA) (Real.sqrt_le_sqrt hKC)
    have := dist_triangle4 (v812354 p N (fun v => w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
      (v812354 p N (fun v => w372404 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (w372404 S n (w418272 N a' c') (w994188 N a' c') E₁ E₂ s ⊞₂ v812354 p N y s)
      (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s ⊞₂ v812354 p N y s)
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := dist_nonneg
  set F : ℝ → ℝ := fun δ => (max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0) ^ 2 - K * δ
    with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF0 : F 0 = D ^ 2 := by
    simp [hF, hD0]
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (D ^ 2)) := by
    rw [← hF0]
    exact hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have w000881 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), F δ ≤ w401640 p n N a c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨h1, h2⟩ := key δ hδ.1 hδ.2.le
    simp only [hF]
    rcases le_total (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have hs := Real.sq_sqrt h2
      have hs0 := Real.sqrt_nonneg (w401640 p n N a c + K * δ)
      nlinarith
  exact le_of_tendsto hlim w000881

end w883580.Cone
