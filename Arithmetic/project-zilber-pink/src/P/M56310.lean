module
public import P.M29132
public import P.M40987
import P.M79102
import P.M86937
import P.M48689

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803 w075803.w913560 w075803.w894415 w574028 UniqueFactorizationMonoid

private theorem w528816 {ε : ℝ} (hε : 0 < ε) (h : ∀ K : ℝ, ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧
    a + b = c ∧ Nat.Coprime a b ∧ K * (radical (a * b * c) : ℕ) ^ (1 + ε) < (c : ℝ)) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ a b c : ℕ, (0 < a ∧ a < b) ∧ a + b = c ∧ Nat.Coprime a b ∧ k < c ∧
      (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
  obtain ⟨a, b, c, ha, hb, habc, hcop, hlt⟩ := h k
  have h1 : (1 : ℝ) ≤ (radical (a * b * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
  have w462571 : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow h1 (by linarith)
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w860707 : k < c := by exact_mod_cast (show (k : ℝ) < c by nlinarith)
  have hle : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) ≤
      k * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ k))
  have w463900 : (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ⟨a, b, c, ⟨ha, hab⟩, habc, hcop, w860707, w463900⟩
  · rw [Nat.coprime_self] at hcop
    omega
  · exact ⟨b, a, c, ⟨hb, hab⟩, by omega, hcop.symm, w860707, by rwa [mul_comm b a]⟩

theorem w082812 (h : ¬ w069126) : ∃ (R : w913560) (δ : ℝ) (a b c : ℕ → ℕ), 0 < δ ∧ w839332 R δ a b c := by
  rw [w069126] at h
  push Not at h
  obtain ⟨ε, hε, hK⟩ := h
  choose a b c hab w081924 hcop hk w463900 using fun i : ℕ => w528816 hε hK (k := i + 2) (by omega)
  refine ⟨⟨hyperfilter ℕ, hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le,
    fun i => 2 * Real.log (c i), ?_, 0⟩, ε / (1 + ε), a, b, c, div_pos hε (by linarith),
    ⟨hab, w081924, hcop, fun i => rfl, fun i => ?_⟩⟩
  · refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)).const_mul_atTop
      two_pos
    exact tendsto_atTop_mono (fun i => (by have := hk i; omega : i ≤ c i)) tendsto_id
  · have hc : (1 : ℝ) < c i := by exact_mod_cast (by have := hk i; omega : 1 < c i)
    have hl := w463900 i
    rw [show 1 - ε / (1 + ε) = 1 / (1 + ε) by field_simp; ring, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by linarith)]
    linarith

private theorem w421759 {R : w913560} {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ i, f i / R.J i ∈ Set.Icc lo hi) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 f)) ∧ R.v115716 f ∈ Set.Icc lo hi := by
  obtain ⟨x, hx, hU⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => f i / R.J i)
    (by rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]; exact Filter.univ_mem' h)
  have hT : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 x) := hU
  have e : R.v115716 f = x := hT.limUnder_eq
  exact ⟨e ▸ hT, e ▸ hx⟩

private theorem w193979 {ι : Type} [Fintype ι] {d : ι → ℝ} (hd : ∀ f, 0 ≤ d f) (g : ι → ℝ)
    [Fintype {f // 0 < d f}] : ∑ f : {f // 0 < d f}, d f * g f = ∑ f, d f * g f := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun f => 0 < d f) (by simp) (fun f => d f * g f),
    Finset.sum_filter_of_ne]
  exact fun f _ hf => lt_of_le_of_ne (hd f) fun e => hf (by rw [← e, zero_mul])

namespace w839332
variable {R : w913560} {δ : ℝ} {a b c : ℕ → ℕ} (h : w839332 R δ a b c)
include h

private theorem v509008 (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have := h.pos i
  have := h.add i
  fin_cases v <;> simp <;> omega

private theorem w868032 (i : ℕ) : Nat.Coprime (a i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_self_add_right.2 (h.w073250 i)

private theorem w527883 (i : ℕ) : Nat.Coprime (b i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_add_self_right.2 (h.w073250 i).symm

private theorem w158676 (i : ℕ) :
    Pairwise fun v v' : Fin 3 => Nat.Coprime (![a, b, c] v i) (![a, b, c] v' i) := by
  have := h.w073250 i
  have := w868032 h i
  have := w527883 h i
  intro v v' w573381
  fin_cases v <;> fin_cases v' <;> simp at w573381 ⊢ <;>
    first | assumption | exact Nat.Coprime.symm (by assumption)

private theorem w923434 (i : ℕ) : Real.log (c i) = 1 / 2 * R.J i := by
  rw [h.scale]; ring

private theorem w705503 (i : ℕ) : 0 < R.J i := by
  have := h.pos i
  have := h.add i
  rw [h.scale]
  exact mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < c i)))

private theorem w681559 : R.v860484 (w220534 c) :=
  ⟨1 / 2, Eventually.of_forall fun i => by
    have := (h.v509008 2 i).1
    simp only [Matrix.cons_val] at this
    rw [← h.w923434, Real.exp_log (by exact_mod_cast this)]
    simp⟩

private theorem w237097 {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (i : ℕ) :
    Real.log (u i) / R.J i ∈ Set.Icc 0 (1 / 2) := by
  have w513829 := h.w705503 i
  have h1 : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  refine ⟨div_nonneg (Real.log_nonneg h1) w513829.le, (div_le_iff₀ w513829).2 ?_⟩
  calc Real.log (u i) ≤ Real.log (c i) := Real.log_le_log (by linarith) (by exact_mod_cast (hu i).2)
    _ = 1 / 2 * R.J i := h.w923434 i

theorem w501957 {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) : R.v860484 (w220534 u) ∧ 0 ≤ (v921748.fin u).depth R ∧
    (v921748.fin u).depth R ≤ 1 / 2 ∧ R.v115716 (fun i => Real.log (max 1 |(w220534 u i : ℝ)|)) = (v921748.fin u).depth R := by
  obtain ⟨-, h0, h1⟩ := w421759 (h.w237097 hu)
  refine ⟨w973237 h.w681559 fun i => (hu i).2, h0, h1, ?_⟩
  refine congrArg R.v115716 (funext fun i => ?_)
  have : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  simp [max_eq_right this, v921748.u]

private theorem w709174 : Tendsto (fun i => Real.log (b i) / R.J i) (R.U : Filter ℕ) (𝓝 (1 / 2)) :=
  w963536 (g := fun i => Real.log (c i)) (w602301 h.w923434) (Eventually.of_forall fun i => by
    have := w663081 (h.pos i).1 (h.pos i).2
    rwa [h.add i] at this)

theorem w683356 : (v921748.fin b).v364617 R ∧ (v921748.fin c).v364617 R ∧ (v921748.fin b).depth R = 1 / 2 ∧ (v921748.fin c).depth R = 1 / 2 ∧
    (v921748.fin b).w712102 R (.fin c) := by
  have hb := fun i => h.v509008 1 i
  simp only [Matrix.cons_val] at hb
  refine ⟨⟨Eventually.of_forall fun i => ?_, w973237 h.w681559 fun i => (hb i).2,
    fun _ e => by cases e⟩, ⟨Eventually.of_forall fun i => ?_, h.w681559, fun _ e => by cases e⟩,
    (w709174 h).limUnder_eq, (w602301 h.w923434).limUnder_eq, Eventually.of_forall h.w527883⟩
  · have := h.pos i
    show 2 ≤ b i
    omega
  · have := h.pos i
    have := h.add i
    show 2 ≤ c i
    omega

private theorem v928552 {r : ℕ} (hr : 1 ≤ r) (f : Fin 3 × Fin (r ^ 2 + 1)) (i : ℕ) :
    0 < v804236 r (![a, b, c] f.1 i) f.2 ∧ v804236 r (![a, b, c] f.1 i) f.2 ≤ c i :=
  ⟨w343682 _,
    (Nat.le_of_dvd (h.v509008 f.1 i).1 (w722435 hr (h.v509008 f.1 i).1.ne' _)).trans (h.v509008 f.1 i).2⟩

private theorem w925480 {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Pairwise fun f f' : Fin 3 × Fin (r ^ 2 + 1) =>
    Nat.Coprime (v804236 r (![a, b, c] f.1 i) f.2) (v804236 r (![a, b, c] f'.1 i) f'.2) := by
  rintro ⟨v, j⟩ ⟨v', j'⟩ w713276
  by_cases w573381 : v = v'
  · subst w573381
    exact w267648 fun e => w713276 (Prod.ext rfl e)
  · exact Nat.Coprime.coprime_dvd_right (w722435 hr (h.v509008 v' i).1.ne' j')
      (Nat.Coprime.coprime_dvd_left (w722435 hr (h.v509008 v i).1.ne' j) (h.w158676 i w573381))

private theorem w115411 (v : Fin 3) (i : ℕ) : Real.log (![a, b, c] v i) ≤ Real.log (c i) :=
  Real.log_le_log (by exact_mod_cast (h.v509008 v i).1) (by exact_mod_cast (h.v509008 v i).2)

private theorem v812981 {r : ℕ} (i : ℕ) : ∑ f : Fin 3 × Fin (r ^ 2 + 1),
    Real.log (v804236 r (![a, b, c] f.1 i) f.2) * ex r f.2 ≤ 3 / 2 * R.J i := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun v _ => w533942.trans (h.w115411 v i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.w923434]
  ring

private theorem v660036 {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r) * R.J i ≤
      ∑ f : Fin 3 × Fin (r ^ 2 + 1),
        Real.log (v804236 r (![a, b, c] f.1 i) f.2) * ((ex r f.2 : ℝ) - 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have la := h.w115411 0 i
  have lb := h.w115411 1 i
  simp only [Matrix.cons_val] at la lb ⊢
  have e0 := w803975 (m := a i) hr
  have e1 := w803975 (m := b i) hr
  have e2 := w803975 (m := c i) hr
  have w062432 := h.w570589 i
  rw [w141205 (Nat.coprime_mul_iff_left.2 ⟨h.w868032 i, h.w527883 i⟩),
    w141205 (h.w073250 i)] at w062432
  have hr0 : (0 : ℝ) ≤ 2 / r := by positivity
  have := mul_le_mul_of_nonneg_left la hr0
  have := mul_le_mul_of_nonneg_left lb hr0
  have w456038 : (δ / 2 - 3 / (r : ℝ)) * (2 * Real.log (c i)) =
      δ * Real.log (c i) - 3 * (2 / r * Real.log (c i)) := by ring
  have w475049 : (1 - δ) * Real.log (c i) = Real.log (c i) - δ * Real.log (c i) := by ring
  rw [w475049] at w062432
  rw [h.scale, w456038]
  linarith

theorem v830027 {r₀ : ℕ} (hr : 1 ≤ r₀) : ∃ F : w143184 R r₀ a b c,
    ∑ f, (v921748.fin (F.u f)).depth R * F.e f ≤ 3 / 2 ∧
    1 / 2 + (v921748.fin a).depth R + δ / 2 - 3 / r₀ ≤ ∑ f, (v921748.fin (F.u f)).depth R * (F.e f - 1) := by
  classical
  set U : Fin 3 × Fin (r₀ ^ 2 + 1) → ℕ → ℕ := fun f i => v804236 r₀ (![a, b, c] f.1 i) f.2
  set d : Fin 3 × Fin (r₀ ^ 2 + 1) → ℝ := fun f => (v921748.fin (U f)).depth R
  have hT f : Tendsto (fun i => Real.log (U f i) / R.J i) (R.U : Filter ℕ) (𝓝 (d f)) :=
    (w421759 (h.w237097 (h.v928552 hr f))).1
  have hd f : 0 ≤ d f := (h.w501957 (h.v928552 hr f)).2.1
  let F : w143184 R r₀ a b c :=
    { ι := {f // 0 < d f}
      v := fun f => f.1.1
      e := fun f => ex r₀ f.1.2
      u := fun f => U f.1
      u' := fun f i => ![a, b, c] f.1.1 i / U f.1 i ^ ex r₀ f.1.2
      he := fun f => w179394 hr _
      eq := fun f i => (Nat.mul_div_cancel' (w494947 (h.v509008 _ i).1.ne' _)).symm
      ok := fun f =>
        ⟨⟨w038148 f.2 (hT f.1), (h.w501957 (h.v928552 hr f.1)).1, fun _ e => by cases e⟩, f.2⟩
      w821279 := fun f f' w713276 =>
        Eventually.of_forall fun i => h.w925480 hr i (Subtype.coe_ne_coe.2 w713276) }
  refine ⟨F, ?_, ?_⟩
  · show ∑ f : {f // 0 < d f}, d f * (ex r₀ f.1.2 : ℝ) ≤ 3 / 2
    rw [w193979 hd (fun f => (ex r₀ f.2 : ℝ))]
    refine le_of_tendsto'
      (tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const (ex r₀ f.2 : ℝ)) fun i =>
      le_of_eq_of_le ?_ ((div_le_iff₀ (h.w705503 i)).2 (h.v812981 (r := r₀) i))
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => by ring
  · show 1 / 2 + R.v115716 (fun i => Real.log (a i)) + δ / 2 - 3 / r₀ ≤
      ∑ f : {f // 0 < d f}, d f * ((ex r₀ f.1.2 : ℝ) - 1)
    rw [w193979 hd (fun f => (ex r₀ f.2 : ℝ) - 1)]
    have ha := (w421759 (h.w237097 (u := a) fun i =>
      ⟨(h.pos i).1, by have := h.add i; omega⟩)).1
    have hL := (ha.add (w709174 h)).add_const (δ / 2 - 3 / r₀)
    have hR := tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const ((ex r₀ f.2 : ℝ) - 1)
    have key := le_of_tendsto_of_tendsto' hL hR fun i => ?_
    · linarith
    have w513829 := h.w705503 i
    calc _ = (Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r₀) * R.J i) / R.J i := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ w513829.ne']
      _ ≤ (∑ f, Real.log (U f i) * ((ex r₀ f.2 : ℝ) - 1)) / R.J i :=
          div_le_div_of_nonneg_right (h.v660036 hr i) w513829.le
      _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => by ring

end w839332

theorem w755063 (R : w913560) {τ : Fin 7 → ℝ≥0} (hτ : ∀ l, 0 < τ l) (y : w300491 ℤ) : w668408 R τ fun l => (y l : v998482) := by
  have w513829 : Tendsto R.J (R.U : Filter ℕ) atTop := R.w513829.mono_left R.hU
  intro l
  refine ⟨⟨|(y l : ℝ)|, (w513829.eventually_ge_atTop 1).mono fun i hi => ?_⟩, ?_⟩
  · have h0 : 0 ≤ |(y l : ℝ)| := abs_nonneg _
    have := Real.add_one_le_exp (|(y l : ℝ)| * R.J i)
    simp only [Pi.intCast_apply, Int.cast_id]
    nlinarith
  · have : Tendsto (fun i => Real.log (max 1 |((y l : v998482) i : ℝ)|) / R.J i)
        (R.U : Filter ℕ) (𝓝 0) := by
      simp only [Pi.intCast_apply, Int.cast_id]
      exact tendsto_const_nhds.div_atTop w513829
    rw [show R.v115716 _ = 0 from this.limUnder_eq]
    exact_mod_cast hτ l

end w357961.w560388
