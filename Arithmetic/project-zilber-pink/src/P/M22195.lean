module

public import P.M82282
import P.M69696
import P.M11041
import P.M07773
import P.M08401

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}

theorem w516112 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ')
    (hc : w496816 y y') (φ : S.A.M.Sub Unit → ℝ) :
    w904492.w327685 (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂
        y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i)
          := by
  exact ⟨h.box h', w885143.w628945 h h' hc φ⟩

theorem v208099.w307603 (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), w496816 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y +
        S.ht y' := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  obtain ⟨ρ', w694965, -⟩ := h'.1.range
  refine w364654 (((w668408.w809363 h.1).1.add (w668408.w809363 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [w885143.w417725 S.d (h.1.fin i) (h'.1.fin i) (hρ i) (w694965 i) hi, add_div]

private theorem v208099.w866923 (h : S.v208099 y x.1) (a : ℕ) : ∃ w, S.v208099 w (S.v311397 a x).1 ∧
    (∀ i, w904492.w327685 (w i) (2 * a * S.lam i)) ∧ ∀ i, w885143.w840016 (w i) (y i) := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  choose w w665339 hD hd hI hs using fun i =>
    w885143.w866923 S.d (h.1.fin i) (hρ i) ((a : ℝ≥0) * S.lam i)
  have hI' : ∀ i, w904492.w327685 (w i) (2 * a * S.lam i) := fun i => by
    simpa [mul_assoc, ← Nat.cast_mul] using hI i
  obtain ⟨y', hy', -, hdist, -⟩ := v208099.v311397 (S := S) h (a : ℝ≥0)
  have h5 : ∀ i, dist (y' i) (w i) ≤ 5 := fun i => by
    linarith [(dist_triangle_right _ _ _).trans (add_le_add (hdist i) (hd i))]
  have hm : w357961.v296260 (S.A.M.Sub Unit) = 1 := by rw [w322504.w414012, S.A.mass]; simp
  have w850081 : ∀ i, |(w i).v463997 - (y' i).v463997| ≤ 5 := fun i => abs_le_of_sq_le_sq (by
    nlinarith [w560912.w633724 hm (w i) (y' i), dist_comm (w i) (y' i), h5 i,
      dist_nonneg (x := w i) (y := y' i)]) (by norm_num)
  have adm : S.w668408 w :=
    { fin := w665339
      range := ⟨fun i => 2 * a * S.lam i, hI',
        ((w352097.w503979 S).const_mul_left (2 * a : ℝ)).congr_left
          fun i => by push_cast; ring⟩
      mean := w352097.w118561 S (by simpa [sub_div] using
        (w352097.w815415 S (.of_forall w850081)).add hy'.1.mean.tendsto_div_nhds_zero)
      height := (Asymptotics.isBigO_of_le _ fun i => by
        simpa [abs_of_nonneg, S.d.w285291, w665339 i, h.1.fin i] using hD i).trans h.1.height }
  exact ⟨w, v208099.v886026 hy' adm (w352097.w815415 S
    (.of_forall fun i => by rw [abs_of_nonneg dist_nonneg]; exact h5 i)), hI', hs⟩

private theorem w952331 {w : ℕ → S.A.M.F} (h : S.v208099 y x.1) (hw : S.v208099 w z.1) {ρ r : ℕ →
    ℕ} {c : ℕ}
    (int : ∀ i, w904492.w327685 (y i) (ρ i)) (w318804 : ∀ i, w904492.w327685 (w i) (r i)) (hρ : ∀ i, ρ i ≤ c *
        S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.w731718 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log
        (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.w469344 x z)) := by
  have key := (S.w894015 w641762.1).w731718 x z y w ρ r c (fun i => (u₀ R i : ℚ)) 1 h hw
    (.of_forall fun i => ⟨int i, w318804 i, by exact_mod_cast hρ i, by exact_mod_cast hr i, by
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.one_le_ceil_iff.mpr (Real.exp_pos _) : 1 ≤ u₀ R i)⟩)
          (tendsto_const_nhds.congr' ?_)
  · simpa [w469344] using key
  filter_upwards [w352097.w388164 R] with i w513829
  simp [div_self (Real.log_pos (show (1 : ℝ) < u₀ R i from
    (Real.one_lt_exp_iff.mpr (by linarith)).trans_le (Nat.le_ceil _))).ne']

private theorem w325383 (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), w496816 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.w469344 (S.v311397 a x ⊞ S.v311397 a x') (S.v311397 a z) =
      S.w469344 (S.v311397 a x) (S.v311397 a z) + S.w469344 (S.v311397 a x') (S.v311397 a z) := by
  obtain ⟨w, hw, w507647, w169351⟩ := v208099.w866923 h a
  obtain ⟨w', hw', w838054, w258857⟩ := v208099.w866923 h' a
  obtain ⟨v, w573381, w136914, -⟩ := v208099.w866923 (S.w851747 z) a
  have t := fun i => le_refl (2 * a * S.lam i)
  refine tendsto_nhds_unique (w952331 (hw.box hw').1 w573381 (fun i => (w507647 i).box (w838054 i)) w136914
    (c := 4 * a) (by intro; ring_nf; rfl) (by intro; nlinarith))
    (((w952331 hw w573381 w507647 w136914 t t).add (w952331 hw' w573381 w838054 w136914 t t)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [w885143.w820902 S.d (w507647 i) (w838054 i) ((w169351 i).w957266 (w258857 i) hi), add_div]

theorem v208099.w162561 (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), w496816 (y i) (y' i)) (z : S.X) : S.w469344 (x ⊞ x') z = S.w469344 x z +
        S.w469344 x' z := by
  have hl := S.w727006 (w641762 (R := R)).1
  have w525304 : ∀ u : S.X, Tendsto (fun a : ℕ => S.v311397 a u) atTop (𝓝 u) :=
    fun u => (S.w477780 u).comp tendsto_natCast_atTop_atTop
  have w317680 := (hl.w311895.tendsto z).comp (w525304 z)
  have L := hl.w645075 ((w593988.w327532.tendsto _).comp ((w525304 x).prodMk_nhds (w525304 x'))) w317680
  exact tendsto_nhds_unique L (((hl.w645075 (w525304 x) w317680).add (hl.w645075 (w525304 x') w317680)).congr
    fun a => (w325383 h h' hc z a).symm)

private theorem w701411 (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ U U' :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

private theorem w470778 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i := by
  filter_upwards [R.hU (S.w838450.eventually_ge_atTop 1), R.hU (R.w513829.eventually_ge_atTop 1)]
    with i h₁ h₂
  have : (1 : ℝ) ≤ S.lam i := by exact_mod_cast h₁
  nlinarith

theorem w193074.w119779 (h : S.w193074 T) (h' : S.w193074 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter
        ℕ)
    (𝓝 (S.v759745 T T')) := by
  have e := ((h.v479243 h').w239244.add (h.v467638 h').w239244).sub (h.w239244.add h'.w239244)
  refine w329950 _ (C := S.v201174 (T ⊔ T') + S.v201174 (T ⊓ T') - (S.v201174 T + S.v201174 T') + 5) ?_
  filter_upwards [e.eventually (gt_mem_nhds (lt_add_one _)), S.w470778] with i hi h1
  have hp : (0 : ℝ) < S.lam i * R.J i := by linarith
  have hs := S.d.v281426 (h.word i) (h'.word i)
  simp only [Pi.sup_apply, Pi.inf_apply, Fintype.card_unit, ← add_div, ← sub_div,
    div_lt_iff₀ hp] at hi hs
  rw [abs_of_nonneg (div_nonneg (w701411 _ _) hp.le), div_le_iff₀ hp]
  push_cast at hs
  linarith

theorem w193074.w377772 (h : S.w193074 T) (h' : S.w193074 T') : 0 ≤ S.v759745 T T' :=
  ge_of_tendsto (h.w119779 h') (S.w470778.mono fun _ hi =>
    div_nonneg (w701411 _ _) (by linarith))

private theorem w193074.w150591 (h : S.w193074 T) (h' : S.w193074 T') :
    Tendsto (fun i => S.d.w354763 (S.w934158 T i) (S.w934158 T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U :
        Filter ℕ)
      (𝓝 (S.v201174 (T ⊔ T') + S.v201174 (T ⊓ T') - S.v201174 T - S.v201174 T' - S.v759745 T T')) := by
  refine Tendsto.congr' ?_ (((((h.v479243 h').w239244.add (h.v467638 h').w239244).sub
    h.w239244).sub h'.w239244).sub (h.w119779 h'))
  filter_upwards [w470778 (S := S)] with i hi
  rw [w934158, w934158, w885143.w929780 S.d (h.word i) (h'.word i)]
  simp only [Pi.sup_apply, Pi.inf_apply, NNReal.coe_natCast]
  field_simp

private theorem w316507 (le : T' ≤ T) (i : ℕ) : w496816 (S.w934158 T i) (S.w934158 T' i) :=
  ((w885143.w508920 _ _).v933416 _).w957266 ((w885143.w508920 _ _).v933416 _)
    (w885143.w838355 (le i))

theorem w193074.w758450 (h : S.w193074 T) (h' : S.w193074 T') (z : S.X) :
    S.w760293 z T + S.w760293 z T' + S.v759745 T T' ≤ S.w760293 z (T ⊔ T') + S.w760293 z (T ⊓ T') := by
  have key := w734442 (S := S) (c := 1) (w641762 (R := R)).1 rfl (S.v319415.ν (P₀ R) z)
    h.w616572 h'.w616572 (by simpa using w240256 T) (by simpa using w240256 T')
    (.of_forall fun _ => le_rfl) (h.w150591 h')
  have := (h.v479243 h').w616572.w162561 (h.v467638 h').w616572 (.of_forall (w316507 inf_le_sup)) z
  rw [(w641762 (R := R)).2, one_mul] at key
  rw [← h.w782059 h'] at this
  change S.w469344 _ z + S.w469344 _ z - S.w469344 _ z ≤ _ at key
  simp only [w760293]
  linarith

theorem v563462 (S : v232698 R) : S.v319415.w816080 := by
  intro u u' ξ w005195 x z hu hu' e
  set t : ℝ := ξ * (v921748.inf u).depth R
  have t0 : 0 ≤ t := mul_nonneg ξ.2 (hu.2.2 u rfl).le
  set c : ℕ → ℕ := fun i => ⌈Real.exp (t * R.J i)⌉₊
  have hac : ∀ i, 0 < 1 ∧ 1 ≤ c i := fun i => ⟨one_pos, Nat.one_le_ceil_iff.2 (Real.exp_pos _)⟩
  have b : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ t * R.J i ≤ Real.log (c i) ∧
      Real.log (c i) ≤ t * R.J i + Real.log 2 := (w352097.w388164 R).mono fun i h => by
    have := Real.one_le_exp (mul_nonneg t0 (by linarith) : 0 ≤ t * R.J i)
    have : (c i : ℝ) < Real.exp (t * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h3 : Real.exp (t * R.J i) ≤ c i := Nat.le_ceil _
    refine ⟨h, (Real.le_log_iff_exp_le (by linarith)).2 h3, ?_⟩
    rw [← Real.log_exp (t * R.J i), ← Real.log_mul (Real.exp_pos _).ne' two_ne_zero]
    exact Real.log_le_log (by linarith) (by linarith)
  have hc : R.v860484 (w220534 c) := ⟨t + 1, b.mono fun i hi => by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_log (Nat.cast_pos.2 (hac
        i).2)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9, hi.1, hi.2.2])⟩
  have hs : R.v115716 (fun i => Real.log (c i / ((1 : ℕ) : ℝ))) = t := R.v999886 <| by
    simp only [Nat.cast_one, div_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          w913560.w508728).const_add t)
      (b.mono fun i hi => by rw [le_div_iff₀ (by linarith)]; exact hi.2.1)
      (b.mono fun i hi => ?_)
    rw [div_le_iff₀ (by linarith [hi.1]), add_mul, div_mul_cancel₀ _ (by linarith [hi.1])]
    linarith [hi.2.2]
  exact (S.w786942 hac hc u ξ x z hu hs).symm.trans (S.w786942 hac hc u' w005195 x z hu' (hs.trans e))

end v232698
end w357961.w075803
