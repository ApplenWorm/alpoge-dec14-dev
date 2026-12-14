module
public import P.M25581
public import P.M88908
import P.M34694
public import P.M50171
public import P.M99386
public import P.M57946

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w439130.w181769.w476392 (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C₁ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : κ + 6 ≤ w439130.w181769.v080436.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.w637976 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) (z / 2 + s.w637976 n C₀) ε₁ D₁ →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (w288375 z)) ε₂ D₂ →
    (w439130.w181769.w219224 s) κ * (ε₁ + ε₂) ≤ √(v489123 (w439130.w181769.v066965 s)) / (16 * √n * √(w439130.w181769.v594492 s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j (α - 1 / (w439130.w181769.w219224 s) κ)) z
      (ε₁ + ε₂ + 2 * (w439130.w181769.v066965 s) * √(v489123 (w439130.w181769.v066965 s)) / (w439130.w181769.w219224 s) κ + (w439130.w181769.w485201 s) (κ + 5))
      (D₁ + D₂ + (w439130.w181769.v739766 s) * Real.log (w288375 z) + s.lam ^ C')) := by
  obtain ⟨C', w382823, h⟩ := w439130.w181769.v863677 (n := n) hA h₀ C₁ κ (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h,
    w439130.w181769.w933005 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j ((w439130.w181769.w219224 s) κ) hj h₁ h₂
omit hA in
theorem _root_.w439130.w181769.w031208 {j a c : ℕ} (hj : j ≤ n) (h : w439130.w181769.w647204 d n C₀ j (a + 1) c) (hA : w339979 d C)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w191378 : a + 2 ≤ w439130.w181769.v080436.al) : ∀ᶠ s : Sc in w439130.w181769.v620471,
    ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (z : ℝ), s.w637976 n C₀ ≤ z → z ≤ 30 * s.w637976 n C₀ →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) z ((w439130.w181769.w485201 s) a) (s.lam ^ c) := by
  filter_upwards [h,
    w439130.w181769.v412612 (n := n) hA h₀,
    w439130.w181769.w904956 n (C₀ := C₀) (by omega),
    w439130.w181769.w537993 n (C₀ := C₀) (by omega),
    w439130.w181769.w739528 2 0 a (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w639933 1 (a + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w705811,
    w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num))]
    with s h w592256 w104601 ⟨hΔ, _, hbase⟩ w270717 hti ⟨pos, _⟩ ht w513829 𝒮 z hz hz'
  clear w191378
  have hL := w355114 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.v929462 n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) w513829])) (one_le_pow₀ w513829)) hbase
  have size : Real.exp z ≤ s.v115716 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.w637976 n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.v929462 n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.w637976, Real.exp_log (by linarith)]
      _ ≤ (s.v929462 n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (w104601 z _ hz hL) fun ω => (w592819 (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at w270717
  exact w592256 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.w907751 j hj).eqv, (𝒮 p).T.w515524 j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem _root_.w439130.w181769.w931502 (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C₁ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : a' + 10 ≤ w439130.w181769.v080436.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ w439130.w181769.v080436.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    w439130.w181769.w647204 d n C₀ (j + 1) a c → w439130.w181769.w018435 d n C₀ C₁ j a c → w439130.w181769.w018435 d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c w297025 => ?_⟩
  obtain ⟨c', w382823, w065700⟩ := w439130.w181769.w476392 (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨M, w104022, hM⟩ := w439130.w181769.w506771 n h₀ C₁ c c' (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun w404670 hT => ?_⟩
  filter_upwards [w065700,
    hM,
    hT,
    w439130.w181769.w031208 (n := n) h₀ hj w404670 hA (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194994 C₁,
    w439130.w181769.w933005 (κ := a' + 3) (by omega),
    w439130.w181769.w420325 (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    w439130.w181769.w209968 a',
    w439130.w181769.w607795,
    w439130.w181769.w889128,
    w439130.w181769.w705811,
    w439130.w181769.w537993 n (C₀ := C₀) (by omega),
    w439130.w181769.w580555]
    with s w065700 ⟨hB, hM⟩ hT hbase w535351 ⟨_, hk, hk'⟩ w424931 w890221 ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, w326185, _⟩ 𝒮 z hz hzJ
  clear w191378 w297025 w382823 w104022
  change 0 ≤ (w439130.w181769.v739766 s) at σ
  change (w439130.w181769.v594492 s) ^ (a' + 3) ≤ (w439130.w181769.w219224 s) (a' + 3) at hk
  change ((w439130.w181769.w219224 s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((w439130.w181769.w219224 s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (w439130.w181769.v594492 s)⌋₊, (r : ℝ) ≤ 5 * (w439130.w181769.v594492 s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have w462571 : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (w439130.w181769.v739766 s) * (n * (s.w637976 n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (w439130.w181769.w485201 s) (a' + 3 + 6) + 2 * (w439130.w181769.v066965 s) * √(v489123 (w439130.w181769.v066965 s)) / k + (w439130.w181769.w485201 s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) z (w439130.w181769.v670591 s (a' + 3) k r)
    ((w439130.w181769.v739766 s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.w637976 n C₀ ≤ z → z ≤ 30 * s.w637976 n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, v645675.w917709]
    refine w439130.w181769.w603088 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (w439130.w181769.v739766 s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [w462571 c', mul_nonneg r.cast_nonneg (w462571 M)]
  have step : ∀ r < ⌊5 * (w439130.w181769.v594492 s)⌋₊, ∀ α z, 30 * s.w637976 n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.w637976 n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := v645675.w401774 (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (w288375 z) := Real.log_natCast_nonneg _
    have w755921 := (w890221 k r hk r.cast_nonneg hr').1
    have w027689 := (hM j (z - Real.log (w288375 z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine w439130.w181769.w603088 (w065700 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (w424931 k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [w462571 c'])) (le_of_eq ?_) ?_
    · simp only [w439130.w181769.v670591, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (v645675.w673677 (Δ := s.w637976 n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := v645675.w282843 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (w535351.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨w755921, fin⟩ := w890221 k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * (w439130.w181769.v594492 s)⌋₊ * (1 / k) * √(v489123 (w439130.w181769.v066965 s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, w953472.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := v645675.w533953 (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).w739804] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem _root_.w439130.w181769.w441047 (C₁ : ℝ) (a : ℕ) : w439130.w181769.w018435 d n C₀ C₁ 0 a 0 := by
  filter_upwards [w439130.w181769.w705811,
    w439130.w181769.w028810 0 (w439130.w181769.w056155 (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.v665726 hA).mono (by linarith) (by simp), w953472.v586705 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.w006941 E hE.1, w379801.w272226]
  exact ((w194888 p.1 0).2.trans w986523).trans_le (pos a).le
end w357961.w080701
