module

public import P.M00514

namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w918754 w240671 w812984 w949131)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.w849039
export _root_.w357961.w080701.w849039 (w037094)
end w357961.w534253.w357961.w080701.w849039
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w353565 v620471 w687751 w163605 w213420 w861565)
export _root_.w357961.w080701 (w194841 w028810 w742222 w401992 w398963)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (t)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w849039
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w849039
open w903466 w181844

structure w991617 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  w352388 : 2 ≤ q'
  w104601 : ∀ X : w131897 → ZMod q, w369767 X → ∃ E : w131897 → ZMod m, w369767 E ∧
    v780494 (fun ω => E ω ≠ w398963 m (w136914 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  w011594 : ∀ Y : w131897 → ZMod q', w369767 Y → ∃ E : w131897 → ZMod m, w369767 E ∧
    v780494 (fun ω => E ω ≠ w398963 m (w136914 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem w789936 {q : ℕ} (X : w131897 → ZMod q) : w704569 (w136914 X) X :=
  fun _ _ e => congrArg (fun x : ZMod q => (x.val : ℤ)) e

theorem w019939 {s : Sc} {m : ℕ} [NeZero m] {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w648824 s E V)
    {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z) (hV : w704569 V Z) {g : w328301} (hg : w205776 g Z = Z) :
    w648824 s (w205776 g E) V :=
  w999899 hg hV ▸ h.w205776 (w512847.w966344 hV) g

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev w248530 (v : ℕ) : w131897 → ZMod q := w205776 (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem w705083 {Δ : Type} {Z : w131897 → Δ} (hX : w704569 B.X Z) (hY : w704569 B.Y Z) (v : ℕ) :
    w704569 (w248530 B v) Z := by
  rw [w248530, B.w315688 v]
  exact fun ω ω' e => congrArg₂ (fun x (y : ZMod q') => x + ((v * y.val : ℤ) : ZMod q))
    (hX ω ω' e) (hY ω ω' e)

omit [NeZero q] [NeZero q'] in
theorem w439954 (v : ℕ) : w704569 (v908891 B.X B.Y) (v908891 B.Y (w248530 B v)) := by
  intro ω ω' e
  have e₁ : v724479 q' B.w369714 ω = v724479 q' B.w369714 ω' := congrArg Prod.fst e
  have e₂ : w248530 B v ω = w248530 B v ω' := congrArg Prod.snd e
  rw [w248530, B.w315688 v] at e₂
  simp only [v156606, w136914, e₁] at e₂
  exact Prod.ext (add_right_cancel e₂) e₁

omit [NeZero q] [NeZero q'] in
theorem w138632 {X : Type} [MulAction w328301 X] {z : X} (hz : v050344 (v908891 B.X B.Y) z) (v : ℕ) :
    v050344 (v908891 B.X B.Y) (B.g v • z) := by
  refine (hz.smul (B.g v)).mono fun ω ω' e => Prod.ext
    (w705083 B (w063112.w918754 _ _) (w063112.w240671 _ _) v ω ω' e) ?_
  have hY := congrFun (B.w188252 v)
  exact (hY ω).trans ((congrArg Prod.snd e).trans (hY ω').symm)

omit [NeZero q] [NeZero q'] in
theorem w182532 {g : w328301} {X₀ : w131897 → ZMod q} (hX : w205776 g B.X = fun ω => B.X ω + X₀ ω)
    (hY : w205776 g B.Y = B.Y) (v : ℕ) : w205776 g (w248530 B v) = fun ω => w248530 B v ω + X₀ ω := by
  funext ω
  have e := congrFun (B.w315688 v)
  have hY' : v724479 q' B.w369714 (g.1.symm ω) = v724479 q' B.w369714 ω := congrFun hY ω
  have hX' : v724479 q B.w688841 (g.1.symm ω) = v724479 q B.w688841 ω + X₀ ω := congrFun hX ω
  change w205776 (B.g v) (v724479 q B.w688841) (g.1.symm ω) = w205776 (B.g v) (v724479 q B.w688841) ω + X₀ ω
  rw [e, e]
  simp only [v156606, w136914, hY', hX']
  ring

variable (h : w991617 s m q q')
include h
theorem w991617.w287994 (v : ℕ) : w369767 (v908891 (w248530 B v) B.Y) := by
  have e : v908891 (w248530 B v) B.Y = w205776 (B.g v) (v908891 B.X B.Y) :=
    funext fun ω => Prod.ext rfl (congrFun (B.w188252 v) ω).symm
  exact e ▸ (B.w405995 h.two h.w352388).w205776 (B.g v)

theorem w991617.w147666 : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap

theorem w991617.w401992 {v : ℕ} (w573381 : v ≤ 6) :
    v780494 (fun ω => w136914 (w248530 B v) ω ≠ w136914 B.X ω + v * w136914 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨hX, -, hi⟩ := w250976.1 (B.w405995 h.two h.w352388)
  have hb : ∀ ω, |((v * w136914 B.Y ω : ℤ) : ℝ)| ≤ 6 * q' := fun ω => by
    push_cast; rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast w573381) (w564940 _ _) (abs_nonneg _) (by norm_num)
  rw [w248530, B.w315688 v]
  exact (w080701.w401992 hX (w667195 hi fun _ _ e => by simp only [w136914, e]) hb).trans h.wrap

theorem w991617.w992735 {E₁ E₂ : w131897 → ZMod m} {a b : ℝ} (h₁ : v780494 (fun ω => E₁ ω ≠ w398963 m (w136914 B.X) ω) ≤ a)
    (h₂ : v780494 (fun ω => E₂ ω ≠ w398963 m (w136914 B.Y) ω) ≤ b) {v : ℕ} (w573381 : v ≤ 6) :
    v780494 (fun ω => v642264 E₁ E₂ v ω ≠ w398963 m (w136914 (w248530 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine w268309 (w278166 h₁ h₂) (h.w401992 B w573381) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [v642264, n₁.1, n₁.2, w398963, n₂]; push_cast; ring

theorem w991617.w131333 {E E₂ : w131897 → ZMod m} {a b : ℝ}
    (h₁ : v780494 (fun ω => E ω ≠ w398963 m (w136914 (w248530 B 6)) ω) ≤ a)
    (h₂ : v780494 (fun ω => E₂ ω ≠ w398963 m (w136914 B.Y) ω) ≤ b) :
    v780494 (fun ω => v642264 E E₂ (-6) ω ≠ w398963 m (w136914 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine w268309 (w278166 h₁ h₂) (h.w401992 B le_rfl) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [v642264, n₁.1, n₁.2, w398963, n₂]; push_cast; ring

theorem w991617.w201635 {E : w131897 → ZMod m} {v : ℕ} (hE : w648824 s E (w136914 (w248530 B v))) :
    w648824 s (w205776 (B.g v)⁻¹ E) (w136914 B.X) := by
  have := hE.w205776 ((w063112.w812984 (h.w287994 B v)).1.comp fun x => (x.val : ℤ)) (B.g v)⁻¹
  rwa [show w205776 (B.g v)⁻¹ (w136914 (w248530 B v)) = w136914 (w205776 (B.g v)⁻¹ (w248530 B v)) from rfl, w037094] at this

theorem w991617.w923158 : Loc (w136914 B.Y) :=
  (w063112.w949131 (B.w405995 h.two h.w352388)).1.comp fun x => (x.val : ℤ)

theorem w991617.w753670 {E : w131897 → ZMod m} (hE : w648824 s E (w136914 B.Y)) (v : ℕ) :
    w648824 s (w205776 (B.g v)⁻¹ E) (w136914 B.Y) :=
  w019939 hE (w063112.w949131 (B.w405995 h.two h.w352388)).1 (w789936 _)
    ((congrArg (w205776 (B.g v)⁻¹) (B.w188252 v).symm).trans (w037094 _ _))

end Box

theorem w634792 (v : Fin 3) : w074350 v ≤ 6 := by
  fin_cases v <;> simp [w074350]

theorem w369835 {s : Sc} {m : ℕ} [NeZero m] {E E' : w131897 → ZMod m} {V : w131897 → ℤ} (h : w648824 s E V)
    (h' : w648824 s E' V) : v780494 (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 := by
  refine (w268309 h.2 h'.2 fun ω n₁ n₂ (n : E ω ≠ E' ω) => ?_).trans_eq (by ring)
  exact n ((not_not.1 n₁).trans (not_not.1 n₂).symm)

theorem w984633 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [w163605 7] with s w513829 p
  exact_mod_cast w513829.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1)

private theorem w818463 {l S : ℝ} (hl : 5 ≤ l) (hS0 : 0 ≤ S) (h : l ^ 2 * S ≤ l⁻¹ ^ 2) :
    4 * S ≤ (20 * l)⁻¹ := by
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ l ^ 2)
  rw [← mul_assoc, ← pow_add, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow] at h4
  rw [← one_div, le_div_iff₀ (by positivity)]
  have w308160 := mul_nonneg hS0 (by linarith : 0 ≤ l)
  have w491648 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3) w308160
  norm_num at w491648 h4
  nlinarith

theorem w487545 (n C₀ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J,
    v364617 ((p.1 : ℕ) ^ n) s.lam s.v066965 (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [w213420 2, w163605 2, w194841 5, w028810 (n * (C₀ + 1) + 1), w861565 1 2,
    w687751 1 1] with s hF w513829 hl ht hlt w055339 p
  have hi : 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact w513829
  have w802658 : 0 ≤ s.J⁻¹ := by positivity
  have hτ : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by nlinarith [pow_nonneg w802658 3]
  have w846707 : (0 : ℝ) ≤ n * (C₀ + 1) := by positivity
  have h1 : 1 ≤ Real.log s.J := by unfold Sc.t at ht; linarith
  have hN : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    have := Real.log_le_log (by exact_mod_cast p.1.2.pos)
      (p.2.2.trans (by rw [pow_succ']; gcongr) : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1))
    rw [Real.log_pow] at this
    rw [ZMod.card, Nat.cast_pow, Real.log_pow, sq]; unfold Sc.t at *
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨by linarith, sq_nonneg _,
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1),
    ⟨by nlinarith [pow_le_of_le_one w802658 (by linarith) (show 3 ≠ 0 by norm_num)], w818463 hl
    (Real.sqrt_nonneg _) (hF _ _ (by positivity) hτ (hN.trans (by linarith)))⟩,
    Real.sqrt_le_iff.2 ⟨by linarith, hN⟩⟩

theorem w180059 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (k k' : ℕ),
    1 ≤ k → k < k' → w991617 s ((p.1 : ℕ) ^ n) (s.v115716 n C₀ k') (s.v115716 n C₀ k) := by
  filter_upwards [w742222 n (by omega : 1 ≤ C₀), w163605 8] with s hs w513829 p k k' hk hk'
  have w632629 : 0 < s.J := by linarith
  have hb : ∀ j, j ≠ 0 → s.v929462 n C₀ ≤ s.v115716 n C₀ j := fun j hj =>
    (Nat.le_self_pow hj _).trans (Nat.le_add_right _ 2)
  have hB : s.J ^ 20 ≤ (s.v929462 n C₀ : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith)).trans (Nat.le_ceil _)
  have hB1 : (1 : ℝ) ≤ s.v929462 n C₀ := (one_le_pow₀ (by linarith)).trans hB
  have hq : (s.v929462 n C₀ : ℝ) * (s.v929462 n C₀ : ℝ) ^ k ≤ (s.v929462 n C₀ : ℝ) ^ k' := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hB1 hk'
  have hc : 18 ≤ s.J⁻¹ ^ 5 * s.v929462 n C₀ := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) w513829 15, pow_pos w632629 5]
  refine ⟨s.w361384 _ _ _, s.w361384 _ _ _, fun X hX => (hs _ X (hb k' (by omega)) hX).2 p,
    fun Y hY => (hs _ Y (hb k (by omega)) hY).2 p, ?_, ?_⟩
  · simp only [Sc.v115716]; push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s.J⁻¹ ^ 5),
      mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (s.v929462 n C₀ : ℝ) ^ k),
      one_le_pow₀ (n := k) hB1, (by positivity : 0 ≤ s.J⁻¹ ^ 5)]
  · have w376869 : 8 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one w632629]; exact w513829
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 w632629.le) 4]

end w357961.w534253.w357961.w080701.w849039
