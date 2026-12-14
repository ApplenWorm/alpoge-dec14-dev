import P.M35780
import P.M90223
import P.M25418
import P.M06210

set_option autoImplicit false
noncomputable section
namespace w399838.w276988
open w581521 w581521.w063846 Filter K
variable {D : w063846} {R a a' b i j k n : ℕ} {F : ℕ → ℕ}

theorem w763140 {K β : Type} [Field K] [v405338 K β] {x : β} (h : w436018 K a x) (l : a ≤ b) : w436018 K b x := fun j => w060607.w758391 (h j) l
theorem w899648 (h : w224615 D a) (l : a ≤ b) : w224615 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, w763140 h.2.2 l⟩
theorem w999189 {σ τ : Type} {α : Matrix σ τ ℚ} (h : w599178 a α) (l : a ≤ b) : w599178 b α := fun i j => w060607.w758391 (h i j) l
theorem w410405 {γ : w473129 n} (h : w421579 a γ) (l : a ≤ b) : w421579 b γ := fun i j => (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem w356506 {α : w427199 D.n ℚ} (h : w630828 D a α) (l : a ≤ b) : w630828 D b α := ⟨h.1, w999189 h.2 l⟩
theorem w580305 (l : a ≤ b) : w865836 D a ⊆ w865836 D b := fun _ h => ⟨h.1, h.2.trans (Nat.cast_le.2 l)⟩
theorem w026055 {c : D.w498032} (h : w779472 a c) (l : a ≤ b) : w779472 b c := ⟨fun j i => (h.N j i).trans (Nat.cast_le.2 l),
  h.K.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.w779923.imp fun _ k => ⟨fun i => w999189 (k.1 i) l, k.2⟩⟩

theorem w099830 (g : w265480 F) (h : w224615 D R) (j : ℕ) : w224615 D (F^[j] R) := w899648 h (J.w844177 g j.zero_le R)
theorem w283641 (g : w265480 F) (R : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j (F^[i] R) ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  rw [Function.iterate_add_apply]
  exact w349825 g (by omega) _
theorem w298627 (g : w265480 F) (l : w733626 F R ≤ b) (h : j ≤ 99 := by omega) : F^[j] R ≤ b := (J.w844177 g h R).trans l
theorem w139441.at {P} (h : w139441 F P) (g : w265480 F) (s : w224615 D R) (i j : ℕ) (l : i < j := by omega) : P D (F^[i] R) (F^[j] R) :=
  h D _ _ (w099830 g s i) ((Function.iterate_succ_apply' F i R).ge.trans (J.w844177 g l R))

section
variable {E E' : Type} [SeminormedAddGroup E] [SeminormedAddGroup E'] {y : E} {y' : E'}
theorem w984496 (h : 1 ≤ b) : 1 ≤ b * (1 + ‖y‖) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 h) (le_add_of_nonneg_right (norm_nonneg _))
theorem w159653 : 1 ≤ v132842 b y := b.eq_zero_or_pos.elim (· ▸ (pow_zero _).ge) fun h => one_le_pow₀ (w984496 h)
theorem w338283 : 0 < v132842 b y := one_pos.trans_le w159653
theorem w695156 (l : k ≤ b) : (b * (1 + ‖y‖)) ^ k ≤ v132842 b y :=
  b.eq_zero_or_pos.elim (fun h => by subst h; rw [Nat.le_zero.1 l]; rfl) fun h => pow_le_pow_right₀ (w984496 h) l
theorem w498320 (l : a ≤ b) : v132842 a y ≤ (b * (1 + ‖y‖)) ^ a := by unfold v132842; gcongr
theorem w530454 (l : a ≤ b) : v132842 a y ≤ v132842 b y := (w498320 l).trans (w695156 l)
theorem w726036 (h : 1 ≤ b) : b * (1 + ‖y‖) ≤ v132842 b y := (pow_one _).ge.trans (w695156 h)
theorem w542220 (h : 1 ≤ b) : b ≤ v132842 b y := (le_mul_of_one_le_right b.cast_nonneg (le_add_of_nonneg_right (norm_nonneg _))).trans (w726036 h)
theorem w018514 (l : a + a' ≤ b) : v132842 a y * v132842 a' y ≤ v132842 b y :=
  (mul_le_mul (w498320 (by omega)) (w498320 (by omega)) w338283.le (by positivity)).trans ((pow_add _ _ _).ge.trans (w695156 l))
theorem w047202 (l : a * (k + 1) ≤ b) : v132842 a y ^ k ≤ v132842 b y :=
  (pow_le_pow_left₀ w338283.le (w498320 (by nlinarith)) k).trans ((pow_mul _ _ _).ge.trans (w695156 (by nlinarith)))
theorem w925313 (h : ‖y'‖ ≤ ‖y‖) : v132842 b y' ≤ v132842 b y := by unfold v132842; gcongr
theorem w567631 (h : ‖y'‖ ≤ v132842 a y) (l : (a + 2 * a' + 1) * (a' + 1) ≤ b) : v132842 a' y' ≤ v132842 b y := by
  refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (w018514 (a := 2 * a' + 1) (a' := a) (by omega))) a') (w047202 l)
  have := w542220 (y := y) (b := 2 * a' + 1) (by omega)
  have u := w159653 (y := y) (b := a)
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left h a'.cast_nonneg, mul_le_mul_of_nonneg_left u a'.cast_nonneg]
theorem w931963 (h : ‖y‖ ≤ a) (l : (a' * (1 + a)) ^ a' ≤ b) : v132842 a' y ≤ b :=
  le_trans (by unfold v132842; push_cast; gcongr) (Nat.cast_le.2 l)
end

variable (B : w524132 R)
include B
theorem w765904 {S : ℝ → Prop} (h : w580425 R S) (e : ∀ᶠ u in atTop, S u) (l : A 1 R ≤ b) {u : ℝ} (k : b ≤ u := by rfl) : S u :=
  (v783589.w617739 R B).1 S h e.frequently u ((Nat.cast_le.2 l).trans k)
theorem w258362 {S : ℝ × ℝ → Prop} (h : w580425 R S) (e : ∀ t, ∀ᶠ u in atTop, S (t, u)) (m : ∀ t t' u, 0 ≤ t → t ≤ t' → S (t', u) → S (t, u))
    (l : A 1 R ≤ b) {t u : ℝ} (t0 : 0 ≤ t) (k : (b * (1 + t)) ^ b ≤ u) : S (t, u) := by
  have w747348 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 ((w693945.w220534 B (by omega)).trans l)
  refine m t (b * (1 + t)) u t0 (by nlinarith) ((v783589.w617739 R B).2 S h _ ((Nat.cast_le.2 l).trans (by nlinarith)) (e _).frequently u ?_)
  exact (pow_le_pow_right₀ (by nlinarith) l).trans k
theorem w139283 {K β : Type} [Field K] [v405338 K β] {T : w385834 K} (w : w460388 T) (v : T.W) (c : v811181 K β ≤ R) {S : β → Prop} (h : w108942 T R fun _ => S)
    (r : ∀ x : β, w816339 K (A 4 R) () x → w436018 K (A 5 R) x) {x : β} (m : S x) :
    (∃ x', S x' ∧ w436018 K (A 5 R) x') ∧ ({x | S x}.Countable → w436018 K (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) := by
  have : w219439 (w975141 B) (v811181 K β) 0 := ⟨c⟩
  obtain ⟨⟨x', p, q⟩, u⟩ := w Unit β _ (w693945.w641148 B) (o097893 (w975141 B) _ 2) (o097893 (w975141 B) _ 2) (fun _ p => S p.2)
    ((w673381.v376620 (s := w975141 B) h).comp (Unit × β) Prod.snd _).up.h v () x m
  exact ⟨⟨x', p, r _ q⟩, fun k => ⟨r _ (u k).1, w693945.up (j := 4) (u k).2⟩⟩
theorem w577477 {β : Type} [v405338 ℝ β] (c : v811181 ℝ β ≤ R) {S : β → Prop} (h : w580425 R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ w436018 ℝ (A 5 R) x') ∧ ({x | S x}.Countable → w436018 ℝ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  w139283 B v783589.w352129 () c h (fun x => v783589.w761550.2.1 Unit β _ (w693945.w641148 B) (o097893 (w975141 B) _ 4) (w693945.v381367 c) () x (·.elim)) m
theorem w356777 {β : Type} [v405338 ℂ β] (c : v811181 ℂ β ≤ R) {S : β → Prop} (h : w671894 R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ w436018 ℂ (A 5 R) x') ∧ ({x | S x}.Countable → w436018 ℂ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  w139283 B v783589.w180934 () c h (fun x => v783589.w761550.1 Unit β _ (w693945.w641148 B) (o097893 (w975141 B) _ 4) (w693945.v381367 c) () x (·.elim)) m

end w399838.w276988
