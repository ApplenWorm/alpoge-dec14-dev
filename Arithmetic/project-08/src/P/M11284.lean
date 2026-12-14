module

public import P.M08893

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w849039
open w903466 w181844

structure w991617 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  w352388 : 2 ≤ q'
  w104601 : ∀ X : w131897 → ZMod q, w369767 X → ∃ E : w131897 → ZMod m, w369767 E ∧ v780494 (fun ω => E ω ≠ w398963 m (w136914 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  w011594 : ∀ Y : w131897 → ZMod q', w369767 Y → ∃ E : w131897 → ZMod m, w369767 E ∧ v780494 (fun ω => E ω ≠ w398963 m (w136914 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem w789936 {q : ℕ} (X : w131897 → ZMod q) : w704569 (w136914 X) X := by w539688

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev w248530 (v : ℕ) : w131897 → ZMod q := w205776 (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem w705083 {Δ : Type} {Z : w131897 → Δ} (hX : w704569 B.X Z) (hY : w704569 B.Y Z) (v : ℕ) : w704569 (w248530 B v) Z :=
  fun ω ω' e => by simp only [w248530, B.w315688, v156606, w136914, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem w439954 (v : ℕ) : w704569 (v908891 B.X B.Y) (v908891 B.Y (w248530 B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [w248530, B.w315688, v156606, w136914, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem w138632 {X : Type} [MulAction w328301 X] {z : X} (hz : v050344 (v908891 B.X B.Y) z) (v : ℕ) :
    v050344 (v908891 B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (w810160 (w705083 B (w918754 _ _) (w240671 _ _) v) 
    (w161581 (fun ω ω' e => (congrFun (B.w188252 v) ω).trans (e.trans (congrFun (B.w188252 v) ω').symm)) (w240671 _ _)))
omit [NeZero q] [NeZero q'] in
theorem w182532 {g : w328301} {X₀ : w131897 → ZMod q} (hX : w205776 g B.X = fun ω => B.X ω + X₀ ω) (hY : w205776 g B.Y = B.Y)
    (v : ℕ) : w205776 g (w248530 B v) = fun ω => w248530 B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [w248530, B.w315688]
  simp only [w205776, Function.comp_apply, v156606, w136914, e₁, e₂]
  ring

variable (h : w991617 s m q q')
include h
theorem w991617.w287994 (v : ℕ) : w369767 (v908891 (w248530 B v) B.Y) := by
  have := (B.w405995 h.two h.w352388).w205776 (B.g v)
  rwa [show w205776 (B.g v) (v908891 B.X B.Y) = v908891 (w248530 B v) (w205776 (B.g v) B.Y) from rfl, B.w188252] at this
theorem w991617.w147666 : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem w991617.w401992 {v : ℕ} (w573381 : v ≤ 6) :
    v780494 (fun ω => w136914 (w248530 B v) ω ≠ w136914 B.X ω + v * w136914 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨w275999, -, i⟩ := w250976.1 (B.w405995 h.two h.w352388)
  rw [w248530, B.w315688]
  refine (w357961.w080701.w401992 w275999 (w667195 i (by w539688)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast w573381) (w564940 _ ω) (abs_nonneg _) (by norm_num)
theorem w991617.w992735 {E₁ E₂ : w131897 → ZMod m} {a b : ℝ} (h₁ : v780494 (fun ω => E₁ ω ≠ w398963 m (w136914 B.X) ω) ≤ a)
    (h₂ : v780494 (fun ω => E₂ ω ≠ w398963 m (w136914 B.Y) ω) ≤ b) {v : ℕ} (w573381 : v ≤ 6) :
    v780494 (fun ω => v642264 E₁ E₂ v ω ≠ w398963 m (w136914 (w248530 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  w268309 (w278166 h₁ h₂) (h.w401992 B w573381) fun ω e e' => by
    simp only [not_or, not_not, w398963] at e e' ⊢
    simp [v642264, e.1, e.2, e']
theorem w991617.w131333 {E E₂ : w131897 → ZMod m} {a b : ℝ} (h₁ : v780494 (fun ω => E ω ≠ w398963 m (w136914 (w248530 B 6)) ω) ≤ a)
    (h₂ : v780494 (fun ω => E₂ ω ≠ w398963 m (w136914 B.Y) ω) ≤ b) :
    v780494 (fun ω => v642264 E E₂ (-6) ω ≠ w398963 m (w136914 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  w268309 (w278166 h₁ h₂) (h.w401992 B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, w398963] at e e' ⊢
    simp [v642264, e.1, e.2, e']
theorem w991617.w201635 {E : w131897 → ZMod m} {v : ℕ} (hE : w648824 s E (w136914 (w248530 B v))) : w648824 s (w205776 (B.g v)⁻¹ E) (w136914 B.X) := by
  have := hE.w205776 ((w250976.1 (h.w287994 B v)).1.1.w966344 (w789936 _)) (B.g v)⁻¹
  rwa [show w205776 (B.g v)⁻¹ (w136914 (w248530 B v)) = w136914 (w205776 (B.g v)⁻¹ (w248530 B v)) from rfl, w037094] at this
theorem w991617.w923158 : Loc (w136914 B.Y) := (B.w405995 h.two h.w352388).1.w966344 (by w539688)
theorem w991617.w753670 {E : w131897 → ZMod m} (hE : w648824 s E (w136914 B.Y)) (v : ℕ) : w648824 s (w205776 (B.g v)⁻¹ E) (w136914 B.Y) := by
  have := hE.w205776 (h.w923158 B) (B.g v)⁻¹
  rwa [show w205776 (B.g v)⁻¹ (w136914 B.Y) = w136914 (w205776 (B.g v)⁻¹ B.Y) from rfl,
    show w205776 (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.w188252 v).symm).trans (w037094 _ _)] at this
end Box

theorem w634792 (v : Fin 3) : w074350 v ≤ 6 := by revert v; decide
theorem w369835 {s : Sc} {m : ℕ} [NeZero m] {E E' : w131897 → ZMod m} {V : w131897 → ℤ} (h : w648824 s E V) (h' : w648824 s E' V) :
    v780494 (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ w268309 h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem w019939 {s : Sc} {m : ℕ} [NeZero m] {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w648824 s E V) {Δ : Type}
    {Z : w131897 → Δ} (w512847 : Loc Z) (hV : w704569 V Z) {g : w328301} (hg : w205776 g Z = Z) : w648824 s (w205776 g E) V :=
  w999899 hg hV ▸ h.w205776 (w512847.w966344 hV) g

theorem w984633 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [w163605 7] with s w513829 p
  exact_mod_cast (w513829.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem w487545 (n C₀ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J,
    v364617 ((p.1 : ℕ) ^ n) s.lam s.v066965 (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [w580555, w213420 1, w028810 (n * (C₀ + 1)), w861565 1 2, w194841 80, w163605 2] with
    s ⟨ht, w326185, w308795⟩ w176568 hn hl h80 w513829 p
  have w632629 : 0 < s.J := by linarith
  have w308160 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have w503663 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have w536605 : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨w308160.le, by unfold Sc.v066965; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, w536605⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := w176568 _ _ (by positivity) share (w536605.trans (by linarith))
    rw [Sc.w109547, pow_one, pow_one, ← le_div_iff₀' w308160] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem w180059 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    w991617 s ((p.1 : ℕ) ^ n) (s.v115716 n C₀ k') (s.v115716 n C₀ k) := by
  filter_upwards [w742222 n (C₀ := C₀) (by omega), w537993 n (C₀ := C₀) (by omega), w163605 18] with
    s w104601 ⟨_, _, base⟩ w513829 p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.v929462 n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.v929462 n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have w678616 : ∀ i, 1 ≤ i → s.v929462 n C₀ ≤ s.v115716 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.w361384 _ _ _, s.w361384 _ _ _, fun X hX => (w104601 _ X (w678616 k' (by omega)) hX).2 p,
    fun Y hY => (w104601 _ Y (w678616 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.v115716 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.v115716, Sc.v115716]
    push_cast
    have pow : (1 : ℝ) ≤ s.v929462 n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.v929462 n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.v929462 n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.v929462 n C₀ : ℝ) ^ k * s.v929462 n C₀ := by gcongr
      _ ≤ (s.v929462 n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end w357961.w080701.w849039
