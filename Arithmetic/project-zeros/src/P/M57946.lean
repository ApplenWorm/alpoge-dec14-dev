module

public import P.M25581
public import P.M88908
import P.M34694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

def Sc.w219224 (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem w476392 (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471,
    ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.w637976 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) (z / 2 + s.w637976 n C₀) ε₁ D₁ →
    w978549 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (w288375 z)) ε₂ D₂ →
    s.w219224 κ * (ε₁ + ε₂) ≤ √(v489123 s.v066965) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 →
    D₂ ≤ s.J ^ 2 / 2 →
    w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j (α - 1 / s.w219224 κ)) z
      (ε₁ + ε₂ + 2 * s.v066965 * √(v489123 s.v066965) / s.w219224 κ + s.w485201 (κ + 5))
      (D₁ + D₂ + s.v739766 * Real.log (w288375 z) + s.lam ^ C') := by
  obtain ⟨C', hd⟩ := v645675.v863677 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [hd, v645675.w933005 (κ := κ) (by omega)] with s hd ⟨h5, _, h2⟩ 𝒮 j hj
  exact hd 𝒮 j (s.w219224 κ) hj h5 h2

omit hA in
theorem w031208 {j a c : ℕ} (hj : j ≤ n) (h : w647204 d n C₀ j (a + 1) c)
    (hA : w339979 d C) : ∀ᶠ s : Sc in v620471,
    ∀ (𝒮 : w889322 A n C₀ s) (z : ℝ), s.w637976 n C₀ ≤ z → z ≤ 30 * s.w637976 n C₀ →
    w978549 d 𝒮 (fun p => (𝒮 p).T.G j) z (s.w485201 a) (s.lam ^ c) := by
  filter_upwards [h, v645675.v412612 (n := n) hA h₀, v322820.w104601 n (C₀ := C₀) (by omega),
    w537993 n (C₀ := C₀) (by omega), w739528 2 0 a, w639933 1 (a + 1), w705811, w163605 1, w028810 0]
    with s h tr w104601 ⟨hΔ, _, _⟩ h2 hti ⟨_, anti, _⟩ w513829 ht 𝒮 z hz hz'
  have hz₀ : 0 ≤ z := by linarith
  have hb : (1 : ℝ) ≤ s.v929462 n C₀ := (one_le_pow₀ w513829).trans (Nat.le_ceil _)
  have w240261 : Real.exp z ≤ s.v115716 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp (30 * s.w637976 n C₀) := Real.exp_le_exp.2 hz'
      _ = Real.exp (s.w637976 n C₀) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (s.v929462 n C₀ : ℝ) ^ 30 := by rw [Sc.w637976, Real.exp_log (by linarith)]
      _ ≤ (s.v929462 n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ hb (by unfold ex; omega)
      _ ≤ s.v115716 n C₀ (ex n j) := by simp only [Sc.v115716]; push_cast; linarith
  have hL := w355114 (J := s.J) (by linarith) hz₀ 0
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (w104601 z _ hz hL) fun ω => (w592819 hz₀ 0 ω).trans w240261
  exact tr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.w907751 j hj).eqv, (𝒮 p).T.w515524 j hj⟩) hz hL hy hl
    (anti (by omega)) (by norm_num at h2 hti; linarith)

theorem w931502 (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    w647204 d n C₀ (j + 1) a c → w018435 d n C₀ C₁ j a c →
    w018435 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨C₂, hdb⟩ := w476392 (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := v645675.w506771 n h₀ C₁ c C₂
  refine ⟨M + 1, fun w387345 w240261 => ?_⟩
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  filter_upwards [hdb, hM, w031208 h₀ (a := a' + 3 + 5) hj w387345 hA, w240261, v645675.w194994 C₁,
    v645675.w933005 (κ := a' + 3) (by omega), v645675.w420325 (n := n) (by omega) (a' + 3),
    v645675.w209968 a', w537993 n (C₀ := C₀) (by omega), w705811, v645675.w607795, w580555]
    with s hdb ⟨hM₁, hM₂⟩ base w240261 w578199 ⟨w810295, w666504, w053627⟩ w032394 w890221 ⟨hΔ, _, _⟩ ⟨pos, _⟩ ⟨σ, _⟩
      ⟨ht, hl, _⟩ 𝒮 z hz hzJ
  have w320693 : (5 : ℝ) ≤ (s.w219224 (a' + 3) : ℝ) := by unfold Sc.w219224; exact_mod_cast w810295
  set k : ℝ := ((s.w219224 (a' + 3) : ℕ) : ℝ)
  have w104236 : 0 ≤ s.lam ^ M := pow_nonneg (by linarith) _
  replace σ : 0 ≤ s.v739766 := σ
  have w826227 : 0 ≤ s.w637976 n C₀ := by linarith
  have hcM : s.lam ^ c ≤ s.lam ^ M := by
    have := mul_nonneg σ (mul_nonneg n.cast_nonneg (show 0 ≤ s.w637976 n C₀ + 1 by linarith))
    linarith [pow_nonneg (show 0 ≤ s.lam by linarith) C₂]
  have w578864 : ∀ r < ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr.le).trans (Nat.floor_le (by linarith))
  have key := v645675.w282843 (Δ := s.w637976 n C₀) (Z := C₁ * s.J) (h := 1 / k)
    (N := ⌊5 * s.t⌋₊) (P := fun r α z => w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) z
      (v645675.v670591 s (a' + 3) k r) (s.v739766 * (j + 1) * z + (r + 1) * s.lam ^ M))
    (by linarith) (by positivity) (fun r z h₁ h₂ => by
      have e := base 𝒮 z (by linarith) h₂
      simp only [v645675.w917709]
      refine v645675.w603088 e ?_ ?_
      · have := pos (a' + 3 + 6); have := pos (a' + 3 + 5); have : 0 ≤ s.v066965 := sq_nonneg _
        exact le_add_of_nonneg_right (by positivity)
      · have : 0 ≤ s.v739766 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
        nlinarith [r.cast_nonneg (α := ℝ)]) (fun r hr α z h₁ h₂ hα₁ hα₂ hP => by
      obtain ⟨-, hq₁, hq₂⟩ := v645675.w401774 (z := z) (by linarith)
      have w755921 := (w890221 k r w666504 r.cast_nonneg (w578864 r hr)).1
      have e₂ := w240261 𝒮 (z - Real.log (w288375 z)) (by linarith) (by linarith)
      have D₁ := (hM₂ (j + 1) (z / 2 + s.w637976 n C₀) r hjn (by linarith) (by linarith) (w578864 r hr)).2
      have D₂ := (hM₂ j (z - Real.log (w288375 z)) 0 (by linarith) (by linarith) (by linarith)
        (by linarith)).2
      have e := hdb 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) hα₂ hP e₂
        (w032394 k r (by linarith) w053627 (w578864 r hr)) D₁ (by linarith)
      refine v645675.w603088 e (le_of_eq (by unfold v645675.v670591; push_cast; ring)) ?_
      have sc := mul_le_mul_of_nonneg_left (v645675.w673677 (j := j) (n := n)
        (Δ := s.w637976 n C₀) (by positivity) hjn w826227 hq₁ hq₂) σ
      push_cast
      linear_combination sc + hM₁)
  obtain ⟨α, hα₁, hα₂, hfin⟩ := key _ le_rfl z hz hzJ
    (hzJ.trans (w578199.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  have ⟨w755921, fin⟩ := w890221 k _ w666504 (Nat.cast_nonneg _) (Nat.floor_le (by linarith))
  intro L hL
  obtain ⟨y, hy, hlift⟩ := hfin L hL
  refine ⟨y, hy.mono le_rfl ?_, w953472.mono hlift ?_ fun p H E hE => ?_⟩
  · have := (hM₂ j z _ (by linarith) (by linarith) hzJ (Nat.floor_le (by linarith))).1
    push_cast; linarith
  · linarith [show 0 ≤ (⌊5 * s.t⌋₊ : ℝ) * (1 / k) * √(v489123 s.v066965) by positivity]
  refine (dist_triangle _ ((𝒮 p).v133105 ((𝒮 p).T.w950745 j α E)) _).trans ?_
  rw [w379801.w739804, v645675.w533953 (𝒮 p).T hj ⟨by linarith, hα₂⟩ hE.1]
  nlinarith [H E hE, Real.sqrt_nonneg (v489123 s.v066965)]

theorem w441047 (C₁ : ℝ) (a : ℕ) : w018435 d n C₀ C₁ 0 a 0 := by
  filter_upwards [w705811, w028810 0] with s ⟨hp, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.v665726 hA).mono (by linarith) (by simp), w953472.v586705 (hp a).le fun p E h => ?_⟩
  simpa [w196176.1 ((w194888 p.1 0).2.trans w986523), (𝒮 p).T.w006941 E h.1, w379801.w272226]
    using (hp a).le

end w357961.w080701
