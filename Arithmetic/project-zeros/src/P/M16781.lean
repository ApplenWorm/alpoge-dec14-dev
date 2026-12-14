module
public import P.M92711
public import P.M81457
public import P.M88122
public import P.M44948
public import P.M45835
public import P.M53343
public import P.M47320
public import P.M41737
public import P.M41177
public import P.M53332
public import P.M99878
public import P.M26432

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {N : w816164 M}

private theorem w935860 {L : Type} [w694147 L] (e : w033884 L) (a b : w560912 L) :
    dist (e • a) (e • b) = dist a b := by
  have hsq : ∀ u v : w560912 L, dist u v ^ 2 = w530770 u u + w530770 v v - 2 * w530770 u v := by
    intro u v
    simp only [w530770, dist_self]
    ring
  have h2 : dist (e • a) (e • b) ^ 2 = dist a b ^ 2 := by
    rw [hsq, hsq, w033884.w335579, w033884.w335579, w033884.w335579]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this

theorem w703451 (w523976 : ∀ a, N.up.v008408 {a} = 0) (w070485 : N.up.v463997 = 0) (w070265 : N.w807418.v463997 = 0)
    {y : M.F} (hy : y.v463997 = 0) (hfp : w509634 N p fun _ (_ : Unit) => y) (x : w702044 p → M.F)
    (hx : ∀ s : (w702044 p)ˣ, w920300.w296662.w775657 p (fun D => w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ • y) (x s)) :
    ∃ ξ : w250134 p M, ξ.w106031 ∧
      (∀ s : w702044 p, s ≠ 0 → s ≠ 1 → ξ.v892529 (s : OnePoint (w702044 p)) = x s) ∧
      w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) N.up ξ = -w530770 N.w807418 y ∧
      w628217.v748064 OnePoint.infty N.w807418 ξ = -w530770 N.up y ∧
      ξ.v201174 ≤ -w530770 N.up y - w530770 N.w807418 y := by
  classical
  haveI : CompleteSpace (w250134 p M) := w560912.v452909
  obtain ⟨c, hc⟩ := hfp
  obtain ⟨D₀, w341762⟩ := eventually_atTop.1 hc
  have hA : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := fun n => (n : ℝ≥0).2
  have w533416 : ∀ n : ℕ, ∀ a, a < -((n : ℝ≥0) : ℝ) → (y.v311397 n).step a = ⊤ := by
    intro n a ha
    rw [w560912.w664324, if_pos ha.le]
  have w597363 : ∀ n : ℕ, ∀ a, ((n : ℝ≥0) : ℝ) < a → (y.v311397 n).step a = ⊥ := by
    intro n a ha
    rw [w560912.w664324, if_neg (by linarith [hA n]), if_neg (not_le.2 ha)]
  have w520171 : ∀ n : ℕ, ∀ D, D₀ ≤ D → N.v286093 p D (max c 0) (y.v311397 n) :=
    fun n D hD => w821227.w854117 (w341762 D hD ()) _
  choose ξ hfin w302936 w428842 w775026 w375690 using fun n : ℕ =>
    w821227.w075194 w523976 w070485 w070265 (w533416 n) (w597363 n) (w520171 n)
  have w423081 : ∀ (n : ℕ) (s : (w702044 p)ˣ), (s : w702044 p) ≠ 1 →
      (ξ n).v892529 ((s : w702044 p) : OnePoint (w702044 p)) = (x s).v311397 n := by
    intro n s hs
    obtain ⟨K, hK⟩ := w302936 n
    obtain ⟨c', hc'⟩ := hx s
    refine w920300.w296662.w521680.w517104 p (c := |K| + |c'|) ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have h1 := (hK s hs D).mono (div_le_div_of_nonneg_right (le_abs_self K) hpos.le)
    rw [w821227.w359582] at h1
    have h2 := w821227.w595428 (div_nonneg (abs_nonneg c') hpos.le)
      (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le)) (n : ℝ≥0)
    rw [add_div]
    exact h1.trans h2
  have w147663 : ∀ (n : ℕ) (s : (w702044 p)ˣ), dist ((x s).v311397 n) (x s) ≤ dist y (y.v311397 n) := by
    intro n s
    obtain ⟨c', hc'⟩ := hx s
    have lim : Tendsto (fun D : ℕ => dist y (y.v311397 n) +
        2 * (|c'| / (p : ℝ) ^ D * √(w357961.v296260 (M.Sub Unit)))) atTop (𝓝 (dist y (y.v311397 n))) := by
      have := (((w920300.w296662.w521680.w705962 p |c'|).mul_const
        (√(w357961.v296260 (M.Sub Unit)))).const_mul 2).const_add (dist y (y.v311397 n))
      simpa using this
    refine ge_of_tendsto lim ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    set g := w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ with hg
    have hd : dist (g • y) (x s) ≤ |c'| / (p : ℝ) ^ D * √(w357961.v296260 (M.Sub Unit)) :=
      w920300.w296662.w521680.w192371 (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
    have e1 : dist ((x s).v311397 n) ((g • y).v311397 n) ≤ dist (x s) (g • y) := by
      simpa using (w560912.w743507 (n : ℝ≥0)).dist_le_mul (x s) (g • y)
    have e2 : (g • y).v311397 n = g • (y.v311397 n) := (w821227.w359582 _ _ _).symm
    have w694113 : dist ((g • y).v311397 n) (g • y) = dist y (y.v311397 n) := by
      rw [e2, w935860, dist_comm]
    have t := dist_triangle4 ((x s).v311397 n) ((g • y).v311397 n) (g • y) (x s)
    have w033666 := dist_comm (x s) (g • y)
    linarith
  set e : ℕ → ℝ := fun n => dist y (y.v311397 n) with he
  have he0 : Tendsto e atTop (𝓝 0) := w560912.w829514 y
  haveI : Infinite (OnePoint (w702044 p)) :=
    Infinite.of_injective (fun a : w702044 p => (a : OnePoint (w702044 p))) OnePoint.coe_injective
  have w473490 : ∀ᶠ s : OnePoint (w702044 p) in cofinite,
      ∃ u : (w702044 p)ˣ, (u : w702044 p) ≠ 1 ∧ s = ((u : w702044 p) : OnePoint (w702044 p)) := by
    have hfin : ({((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p)), OnePoint.infty} :
        Set (OnePoint (w702044 p))).Finite := Set.toFinite _
    rw [Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe a =>
      by_contra w713276
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at w713276
      obtain ⟨h0, h1, -⟩ := w713276
      have w918091 : a ≠ 0 := fun h => h0 (by rw [h])
      have w860464 : a ≠ 1 := fun h => h1 (by rw [h])
      exact hs ⟨Units.mk0 a w918091, w860464, rfl⟩
  have hdist : ∀ n m, dist (ξ n) (ξ m) ≤ e n + e m := by
    intro n m
    have key : ∀ a b : M.F, w225675 a ^ 2 + w225675 b ^ 2 - 2 * w530770 a b = dist a b ^ 2 := by
      intro a b
      simp only [w530770]
      ring
    have lim : Tendsto (fun s => w225675 (ξ n) ^ 2 + w225675 (ξ m) ^ 2 - 2 * w530770 ((ξ n).v892529 s) ((ξ m).v892529 s))
        cofinite (𝓝 (dist (ξ n) (ξ m) ^ 2)) := by
      have := ((w628217.w784594 (ξ n) (ξ m)).const_mul 2).const_sub (w225675 (ξ n) ^ 2 + w225675 (ξ m) ^ 2)
      convert this using 2
      simp only [w530770]
      ring
    have hb : ∀ᶠ s in cofinite,
        w225675 (ξ n) ^ 2 + w225675 (ξ m) ^ 2 - 2 * w530770 ((ξ n).v892529 s) ((ξ m).v892529 s) ≤ (e n + e m) ^ 2 := by
      filter_upwards [w473490] with s hs
      obtain ⟨u, hu, rfl⟩ := hs
      rw [← w628217.w528274 (ξ n) ((u : w702044 p) : OnePoint (w702044 p)),
        ← w628217.w528274 (ξ m) ((u : w702044 p) : OnePoint (w702044 p)), w423081 n u hu, w423081 m u hu, key]
      have t := dist_triangle ((x u).v311397 n) (x u) ((x u).v311397 m)
      have h1 := w147663 n u
      have h2 := w147663 m u
      have h3 := dist_comm (x (u : w702044 p)) ((x u).v311397 m)
      have h4 : dist ((x u).v311397 n) ((x u).v311397 m) ≤ e n + e m := by
        simp only [he]
        linarith
      gcongr
    have := le_of_tendsto lim hb
    have w841737 : 0 ≤ e n := dist_nonneg
    have hem : 0 ≤ e m := dist_nonneg
    nlinarith [dist_nonneg (x := ξ n) (y := ξ m)]
  have w680367 : CauchySeq ξ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨w314287, w595136⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨w314287, fun m hm n hn => ?_⟩
    have := hdist m n
    linarith [w595136 m hm, w595136 n hn]
  obtain ⟨w925362, hlim⟩ := cauchySeq_tendsto_of_complete w680367
  have w358824 : Tendsto (fun n : ℕ => y.v311397 n) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using w560912.w829514 y)
  have w056551 : ∀ s : w702044 p, s ≠ 0 → s ≠ 1 → w925362.v892529 (s : OnePoint (w702044 p)) = x s := by
    intro s h0 h1
    have hA' : Tendsto (fun n => (ξ n).v892529 (s : OnePoint (w702044 p))) atTop (𝓝 (w925362.v892529 s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => w628217.w348189 (ξ n) w925362 _)
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    have hB : Tendsto (fun n => (ξ n).v892529 (s : OnePoint (w702044 p))) atTop (𝓝 (x s)) := by
      have w574061 : ∀ n, (ξ n).v892529 (s : OnePoint (w702044 p)) = (x s).v311397 n :=
        fun n => w423081 n (Units.mk0 s h0) h1
      simp_rw [w574061]
      exact tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using w560912.w829514 (x s))
    exact tendsto_nhds_unique hA' hB
  have hc0 : w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) N.up w925362 = -w530770 N.w807418 y := by
    have h1 := w359520.w596960 ((0 : w702044 p) : OnePoint (w702044 p)) (tendsto_const_nhds (x := N.up)) hlim
    have h2 : Tendsto (fun n => w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) N.up (ξ n)) atTop
        (𝓝 (-w530770 N.w807418 y)) := by
      simp_rw [w428842]
      exact (w359520.w826453 tendsto_const_nhds w358824).neg
    exact tendsto_nhds_unique h1 h2
  have w906234 : w628217.v748064 OnePoint.infty N.w807418 w925362 = -w530770 N.up y := by
    have h1 := w359520.w596960 OnePoint.infty (tendsto_const_nhds (x := N.w807418)) hlim
    have h2 : Tendsto (fun n => w628217.v748064 OnePoint.infty N.w807418 (ξ n)) atTop (𝓝 (-w530770 N.up y)) := by
      simp_rw [w775026]
      exact (w359520.w826453 tendsto_const_nhds w358824).neg
    exact tendsto_nhds_unique h1 h2
  have hb : Tendsto (fun n : ℕ => -w530770 N.up (y.v311397 n) - w530770 N.w807418 (y.v311397 n)) atTop
      (𝓝 (-w530770 N.up y - w530770 N.w807418 y)) :=
    (w359520.w826453 tendsto_const_nhds w358824).neg.sub
      (w359520.w826453 tendsto_const_nhds w358824)
  have hB : 0 ≤ -w530770 N.up y - w530770 N.w807418 y :=
    ge_of_tendsto' hb fun n => le_trans ENNReal.toReal_nonneg (w375690 n)
  have w547519 : ∀ n, (ξ n).v593690 ≤ ENNReal.ofReal (-w530770 N.up (y.v311397 n) - w530770 N.w807418 (y.v311397 n)) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hfin n)]
    exact ENNReal.ofReal_le_ofReal (w375690 n)
  have hle : w925362.v593690 ≤ ENNReal.ofReal (-w530770 N.up y - w530770 N.w807418 y) := by
    refine (w628217.w396319 w925362 ξ hlim).trans ?_
    rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall w547519)
  have w457275 : w925362.w106031 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have w746319 : w925362.v201174 ≤ -w530770 N.up y - w530770 N.w807418 y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hB] at this
  exact ⟨w925362, w457275, w056551, hc0, w906234, w746319⟩

end w920300.w047857
