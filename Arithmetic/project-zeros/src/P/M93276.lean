module
public import P.M87870
public import P.M53687
public import P.M18305
public import P.M29562
public import P.M82874
public import P.M43283
public import P.M38826
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w504676

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w502244 w920300.v307400

section Depth

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)}

private theorem w655176 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hmeas, ⟨B, hB⟩, w554030, w579418⟩ := ha
  refine ⟨fun m => (hmeas m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (w554030 m μ) t.2
  · rw [Pi.smul_apply, w579418 m hm, _root_.smul_zero]

private theorem w271676 (σ : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    v376252 p n (σ • a) (σ • a) = (σ : ℝ) ^ 2 * v376252 p n a a := by
  simp only [v376252, Finset.mul_sum, w025060]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [w883580.v036057]
  by_cases hμ : μ ∈ v383305 p
  · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [Set.indicator_of_notMem hμ]

private theorem w685600 (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    w548253 p n (σ • a) (σ • c) = (σ : ℝ) ^ 2 * w548253 p n a c := by
  simp only [w548253, w271676, mul_add]

private theorem w701112 (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    w579473 p n (σ • a) (σ • c) = (σ : ℝ) * w579473 p n a c := by
  simp only [w579473, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem w096284 {m : ℕ} (hmn : m ≤ n) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 m a)
    (hc : w849085 m c) (k : ℕ) :
    v376252 p n (w518974 k a c) (w518974 k a c) = v376252 p m (w518974 k a c) (w518974 k a c) := by
  obtain ⟨-, -, -, hza⟩ := ha
  obtain ⟨-, -, -, w100591⟩ := hc
  unfold v376252
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have w588651 : m ≤ i := by simpa using hi
  have h0 : w518974 k a c i = 0 := by
    funext μ
    simp [w518974, hza i w588651, w100591 i w588651]
  simp [h0, w883580.v036057, w025060]

private theorem w556017 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    {m : ℕ} (hmn : m ≤ n) (ham : w849085 m a) (w672386 : w849085 m c)
    (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (w350689 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : w369767 (v908891 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (w328243 : ∀ m μ, a m μ = c m μ ∨ 1 / 2 ≤ (a m μ : ℝ) - c m μ) (w293437 : 4 * hi ≤ N.card * σ)
    (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w372404 S n (σ • a) (σ • c) E₁ E₂ v) s) ^ 2 ≤
      (N.card : ℝ) ^ 2 * σ ^ 2 * w548253 p n a c - 2 * N.card * σ * w579473 p n a c +
        2 * m * hi ^ 2 * Real.log 2 := by
  have w634888 := w655176 ha σ
  have w617200 := w655176 hc σ
  have w532320 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have w228869 : ∀ m, ∀ μ ∈ v383305 p, (σ • c) m μ ≤ (σ • a) m μ ∧ (σ • a) (m + 1) μ ≤ (σ • c) m μ :=
    fun m μ hμ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 σ.2, mul_le_mul_of_nonneg_left (hac m μ hμ).2 σ.2⟩
  have hd : ∀ m, ∀ μ ∈ v383305 p, (σ • a) m μ = (σ • c) m μ ∨
      (2 * μ / N.card ≤ ((σ • a) m μ : ℝ) - (σ • c) m μ ∧ ((σ • a) m μ : ℝ) - (σ • c) m μ ≤ μ) := by
    intro m μ _
    rcases w328243 m μ with h | h
    · left
      simp only [Pi.smul_apply, h]
    · right
      have ha0 : a m μ ≠ 0 := by
        intro h0
        rw [h0, NNReal.coe_zero] at h
        have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
        linarith
      obtain ⟨w573652, w491374⟩ := hsupp m μ ha0
      have w440422 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast w350689 m μ
      have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
      have w732630 : (0 : ℝ) ≤ σ := NNReal.coe_nonneg _
      have w733617 : (σ : ℝ) ≤ lo := by exact_mod_cast hσ
      have w149810 : 4 * (hi : ℝ) ≤ N.card * σ := by exact_mod_cast w293437
      have e : ((σ • a) m μ : ℝ) - (σ • c) m μ = σ * ((a m μ : ℝ) - c m μ) := by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        ring
      rw [e]
      constructor
      · rw [div_le_iff₀ w532320]
        nlinarith
      · nlinarith
  have w972619 : ∀ m μ, (σ • a) m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi := fun m μ h => by
    refine hsupp m μ fun h0 => h ?_
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have w800729 := w524470.w837177 (p := p) (n := m) (fun m μ hμ => (w228869 m μ hμ).1) hlo hhi w972619
    (k := N.card) (by omega)
  rw [w038003.w441396 S hW w634888 w617200 w228869 N hk hd hE s, w685600, w701112,
    w096284 hmn (w655176 ham σ) (w655176 w672386 σ)]
  nlinarith

end Depth

section Rat

variable {p : ℕ} [Fact p.Prime]

private theorem w560513 {a : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (w350689 : ∀ m μ, a m μ ≤ 1)
    {lo : ℝ} (w994966 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 lo) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioo 1 lo) :=
    Integrable.mono' hI (ham m).coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast w350689 m μ)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  by_contra h
  exact hμ.2 (w994966 m μ (fun h0 => h (by simp [h0])))

private theorem w304249 (hW : w356041) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (w994966 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    w548253 p n a c = w081091 n a a + w081091 n c c := by
  unfold w548253
  rw [w577445 hW hlo w994966 w994966, w577445 hW hlo hcs hcs]

private theorem w111647 (hW : w356041) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (ham : ∀ m, Measurable (a m)) (w672386 : ∀ m, Measurable (c m)) (w350689 : ∀ m μ, a m μ ≤ 1)
    (hc1 : ∀ m μ, c m μ ≤ 1) (w994966 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    w579473 p n a c = w942090 n a - w942090 n c := by
  unfold w579473 w942090
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have w743437 : v383305 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hmeas : MeasurableSet (v383305 p) := w743437 ▸ measurableSet_Ioo
  rw [← integral_indicator hmeas, w203020 (p := p)]
  · rw [← integral_sub (w560513 ham w350689 w994966 m) (w560513 w672386 hc1 hcs m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : μ ∈ v383305 p
    · simp only [Set.indicator_of_mem h]
      field_simp
    · rw [Set.indicator_of_notMem h, zero_div]
      have ha0 : a m μ = 0 := by
        by_contra h'
        exact h (w743437 ▸ ⟨(w994966 m μ h').1, lt_of_lt_of_le (w994966 m μ h').2 hlo⟩)
      have hc0 : c m μ = 0 := by
        by_contra h'
        exact h (w743437 ▸ ⟨(hcs m μ h').1, lt_of_lt_of_le (hcs m μ h').2 hlo⟩)
      simp [ha0, hc0]
  · intro μ hμ
    have h := Set.mem_of_indicator_ne_zero hμ
    rw [w743437] at h
    exact h

end Rat

theorem w464474 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, v477383.w318935 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ B : w131897 → Box Q, w369767 B →
      ∃ h : ℝ, 0 ≤ h ∧
        h ^ 2 ≤ w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') + 2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ∧
        w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y B) ≤
          h + (sc.T ^ c₁)⁻¹ + 20 / σ' := by
  obtain ⟨w156657, w457510⟩ := v841068 c₁
  refine ⟨max w156657 1, fun c hc w sc g w907243 hG σ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh J k ν hν hk w602379 w198784
    σ' hσ1 w733617 w293437 hΛ R hR1 w043364 s hs1 w944985 B hB => ?_⟩
  have w234599 : w156657 ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w874779 : sc.T ^ c ≤ g.β := w907243.2.2.2.1
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
  have w236722 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have w328243 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.w833329 ()
    have hH : 0 ≤ H := by linarith [hC.w587268]
    have hQ : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w236722 hH) hQ
      _ ≤ _ := h
  have w800729 := w457510 c w234599 e J hν hk w602379 hC.w587268 w198784 hC.w821431 w328243 σ' hσ1 hΛ R hR1 w043364 s hs1 w944985 w907243.1.1 B hB
  have hgp := w902274.w286360 c hc1 sc g w907243 ν hν w602379 hC.w587268 hC.w821431 w198784 s hs1 w944985
  obtain ⟨P, w572634, ⟨h7, hinj, hsne⟩, w068726⟩ := v052466.w953472.exists sc.ω (v052466.w953472.v873474 sc.ω hgp w800729)
    (by norm_num)
  have : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have w768970 := sc.w694196 P w572634
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have w320978 : 1 ≤ g.β * sc.T := by nlinarith
  have w773192 : g.β ≤ (g.β * sc.T) ^ c :=
    le_trans (by nlinarith : g.β ≤ g.β * sc.T) (le_self_pow₀ w320978 (by omega))
  have hQP : ∀ α, ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 w768970.2 _) (by positivity)) (hC.w311812 α)
  have hPQ : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h := hQP α
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ w320978)
    exact_mod_cast h1.trans h
  obtain ⟨E, w904687, w455779⟩ := w883580.w177933 (X := fun α o => B o α) hB hPQ
  have w644620 : w098394 sc.τ E (fun α => w136914 fun o => B o α) := by
    refine ⟨w904687, fun α => (w455779 α).trans ?_⟩
    have w332728 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have w869705 : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    push_cast
    rw [div_le_iff₀ w332728]
    calc ((P : ℕ) : ℝ) ^ sc.n ≤ g.β⁻¹ * (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) := by
          rw [← mul_assoc, mul_comm g.β⁻¹, mul_assoc]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [le_inv_mul_iff₀ (by linarith)]
          simpa using w773192
      _ ≤ sc.τ * Q α := mul_le_mul w907243.1.2 (hQP α) (by positivity) (le_trans (by positivity) w907243.1.2)
  have w645393 : Function.Injective fun v => ((ν v : ℤ) : w637941 P) := by
    intro v v' h
    refine hinj ((algebraMap (ZMod (P : ℕ)) (w637941 P)).injective ?_)
    simp only [map_intCast]
    exact h
  have hsK : ∀ v, (((s - ν v : ℤ)) : w637941 P) ≠ 0 := by
    intro v h
    refine hsne v ?_
    have h2 : ((s - ν v : ℤ) : ZMod (P : ℕ)) = 0 :=
      (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective (by rw [map_intCast, map_zero]; exact h)
    rw [Int.cast_sub, sub_eq_zero] at h2
    exact h2
  have w751357 := w902274.w776098 w P h7 e (fun α => (J α).w321324) hC.w284285 ν σ' s w904687
  have hd := w068726 E w644620 w645393 hsK _ w751357.1
  rw [w751357.2] at hd
  set X := w225675 (v812354 (P : ℕ) (w357961.w080701.w502244.v259673 P ν) (w902274.w061016 w P h7 sc.n e st σ' E)
    (w357961.w080701.w502244.v272779 P s)) with hX
  have hK : (0 : ℝ) < (k : ℝ) * σ' := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : (0 : ℝ) < (σ' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hσ1
    positivity
  have w966046 : 0 ≤ X := by rw [hX]; exact dist_nonneg
  refine ⟨((k : ℝ) * σ')⁻¹ * X, by positivity, ?_, ?_⟩
  · have w971163 : (0 : ℝ) ≤ lo := by linarith [hσ1, (show (1 : ℝ) ≤ σ' by exact_mod_cast hσ1)]
    have w094699 : (0 : ℝ) ≤ hi := by linarith
    have w378106 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal lo w971163
    have w790181 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal hi w094699
    have hcard : (w357961.w080701.w502244.v259673 (P : ℕ) ν).card = k := w357961.w080701.w502244.w612760 hinj
    have hwit := w556017 (w.sys        P h7) w.w012600 (a := st (e.up ())) (c := st (e.lo ()))
      (J _).w321324 (J _).w321324 hC.depth (hC.w321324 _) (hC.w321324 _)
      (fun j μ _ => ⟨(hC.w284285 () j  μ).1, (hC.w284285 () j μ).2.1⟩) (J _).le_one
      (lo := lo.toNNReal) (hi := hi.toNNReal)
      (NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_one, w378106]
        exact le_trans (by exact_mod_cast hσ1) w733617))
      (by rw [w790181, w378106]; exact hhi)
      (fun j μ h => by rw [w378106, w790181]; exact hs _ j μ h)
      (w902274.w116669                 w904687 (w902274.w703290 e))
      (w357961.w080701.w502244.v259673 (P : ℕ) ν) (by rw [hcard]; exact hk)
      (σ := σ') (NNReal.coe_le_coe.mp  (by rw [w378106]; exact w733617))
      (fun j μ => (hC.w284285 () j μ).2.2.2)
      (NNReal.coe_le_coe.mp (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, w790181, hcard]
        exact w293437))
      (w357961.w080701.w502244.v272779 (P : ℕ) s)
    have w006016 : sc.lo ≤ ((P : ℕ) : ℝ) := w768970.1
    rw [w304249 w.w012600 w006016 (J _).supp (J _).supp,
      w111647 w.w012600 w006016 (J _).w321324.1 (J _).w321324.1 (J _).le_one (J _).le_one (J _).supp (J _).supp,
      hcard] at hwit
    rw [w790181] at hwit
    have hsq : w249205 sc.n st = w081091 sc.n (st (e.up ())) (st (e.up ())) +
        w081091 sc.n (st (e.lo ()))    (st (e.lo ())) := by
      unfold w249205
      rw [(w902274.w335932 e).1,       Finset.sum_pair (w902274.w335932 e).2]
    have w375690 : w216725 e sc.n st = w942090 sc.n (st (e.up ())) - w942090 sc.n (st (e.lo ())) := by
      unfold w216725
      rw [Fintype.sum_unique]
    have w244328 : X ^ 2 ≤ ((k : ℝ) * σ') ^ 2 * w249205 sc.n st - 2 * ((k : ℝ) * σ') * w216725 e sc.n st +
        2 * m * hi ^ 2 * Real.log 2    := by
      rw [hsq, w375690]
      have : X ^ 2 = w225675 (v812354 (P : ℕ) (w357961.w080701.w502244.v259673 P ν)
          (fun v => w372404 (w.sys P   h7) sc.n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v)
          (w357961.w080701.w502244.v272779 P s)) ^ 2 := rfl
      rw [this]
      refine hwit.trans (le_of_eq ?_)
      ring
    calc (((k : ℝ) * σ')⁻¹ * X) ^ 2    = X ^ 2 / ((k : ℝ) * σ') ^ 2 := by
          rw [mul_pow, inv_pow, inv_mul_eq_div]
      _ ≤ (((k : ℝ) * σ') ^ 2 * w249205 sc.n st - 2 * ((k : ℝ) * σ') * w216725 e sc.n st +
            2 * m * hi ^ 2 * Real.log  2) / ((k : ℝ) * σ') ^ 2 :=
          div_le_div_of_nonneg_right   w244328 (by positivity)
      _ = _ := by
          field_simp
  · have h2 : w225675 ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).v133105 (v812354 (P : ℕ) (w357961.w080701.w502244.v259673 P ν)
        (w902274.w061016 w P h7 sc.n e st σ' E) (w357961.w080701.w502244.v272779 P s))) = ((k : ℝ) * σ')⁻¹ * X := by
      rw [w903466.w889675, ((w.core P).w870966 _ 0).2]
      push_cast
      rfl
    have h1 : w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y B) =
        w225675 (w.A.w420401 P ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y B)) :=
      (v746865.w466093 P _).symm
    rw [h1]
    have h3 := dist_triangle (w.A.w420401 P ((v477383.w482450 hν (s, 1) σ' R fun v =>
      w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y B))
      ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).v133105 (v812354 (P : ℕ) (w357961.w080701.w502244.v259673 P ν)
        (w902274.w061016 w P h7 sc.n e st σ' E) (w357961.w080701.w502244.v272779 P s))) 0
    change dist _ 0 ≤ _
    change _ ≤ _ + w225675 _ at h3
    rw [h2] at h3
    linarith

end w920300.w504676
