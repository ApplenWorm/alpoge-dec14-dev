import P.M14079

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w399838.w930260
open Filter
def w278451 (P : ℕ → Prop) : w632472 := ⟨fun R => ∀ c ≥ R, P c, fun h l c m => h c (l.trans m)⟩
def v288669 {α : Type} (b f : α → ℝ) : w632472 := ⟨fun R => ∀ x, 2 ≤ b x → |f x| ≤ b x ^ R, fun h l x m =>
  (h x m).trans (pow_le_pow_right₀ (one_le_two.trans m) l)⟩
def w570428 (X : ℕ) : ℝ := X + 2
def w369169 {α : Type} (b : α → ℝ) (f : α → ℕ) : w632472 := v288669 b fun x => f x
variable [Sc] {S : w632472} {i j n : ℕ} {P Q : ℕ → Prop} {α : Type} {b f g : α → ℝ} {u v : α → ℕ}
theorem w448947 (h : ∀ᶠ c in atTop, P c) : w213904 (w278451 P) 0 w943200 P := .v376620 h.exists fun R s => ⟨R, le_refl R, s R le_rfl⟩
theorem w399698 (h : ∀ᶠ c in atTop, P c) : w213904 (w278451 P) 0 w943200 fun a => ∀ c ≥ a, P c := .v376620 (eventually_atTop.1 h) fun R s => ⟨R, le_refl R, s⟩
theorem w405995 {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : w213904 (w278451 fun c => ∀ e ≤ n, P e c) 0 w943200 fun c => ∀ e ≤ n, P e c :=
  w448947 ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e)
theorem w224045 (h : ∃ c, P c) : w213904 (w278451 P) 0 w943200 P := .v376620 h fun R s => ⟨R, le_refl R, s R le_rfl⟩
namespace w488775
instance w601257 [w488775 S (w278451 P) i] [w488775 S (w278451 Q) j] : w488775 S (w278451 fun c => P c ∧ Q c) (Nat.add i j) :=
  w822515 (T := (w278451 P).v873474 (w278451 Q)) fun _ h c m => ⟨h.1 c m, h.2 c m⟩
instance w146358 [w488775 S (w943200 n) i] : w488775 S (w278451 fun c => n ≤ c) i := w822515 (T := w943200 n) fun _ h _ m => le_trans h m
instance w006389 [w488775 S (w943200 n.succ) i] : w488775 S (w278451 fun c => n < c) i := w146358
instance w313791 {P : ℕ → ℕ → Prop} [x : w488775 S (w943200 n) i] [y : ∀ e, w488775 (S.v873474 (w943200 e)) (w278451 (P e)) j] :
    w488775 S (w278451 fun c => ∀ e ≤ n, P e c) (Nat.add j i) := ⟨fun R h c m e l =>
  (y e).le _ ⟨S.mono h (w214441 i R), le_trans l (x.le R h)⟩ c ((w317782 j i R).ge.trans m)⟩
instance w329663 {f : ℝ → ℝ} [w488775 S (v288669 (· + 2) f) i] : w488775 S (w278451 fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) i :=
  w822515 (T := v288669 (· + 2) f) fun _ h _ m x l => (v288669 (· + 2) f).mono h m x (le_add_of_nonneg_left l)
instance w143572 {u : ℕ → ℕ} [w488775 S (w369169 (↑) u) i] : w488775 S (w278451 fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i :=
  w822515 (T := w369169 (↑) u) fun _ h _ m X l => by
    exact_mod_cast (le_abs_self (u X : ℝ)).trans ((w369169 (↑) u).mono h m X (by exact_mod_cast l))
instance w369671 {u : ℕ → ℕ} [w488775 S (w369169 w570428 u) i] : w488775 S (w278451 fun c => ∀ X, u X ≤ (X + 2) ^ c) i :=
  w822515 (T := w369169 w570428 u) fun _ h _ m X => by
    have := (le_abs_self (u X : ℝ)).trans ((w369169 w570428 u).mono h m X (le_add_of_nonneg_left X.cast_nonneg))
    rw [w570428] at this; exact_mod_cast this
theorem w940284 (h : ∀ x, 2 ≤ b x → |f x| ≤ b x) : w488775 S (v288669 b f) 2 :=
  w822515 (T := w943200 (1 : ℕ)) fun _ l => (v288669 b f).mono (R := 1) (fun x m => (h x m).trans (pow_one _).ge) l
instance w381843 [w488775 S (v288669 b f) i] [w488775 S (v288669 b g) j] : w488775 S (v288669 b fun x => f x + g x) (Nat.add 1 (Nat.add i j)) :=
  w285731 (T := v288669 b f) (U := v288669 b g) fun R h h' => (v288669 b _).mono (fun x m => (abs_add_le _ _).trans (by
    rw [pow_succ]; nlinarith [h x m, h' x m, (abs_nonneg _).trans (h x m)])) (w857491 R).2.2
instance w598344 [w488775 S (v288669 b f) i] [w488775 S (v288669 b g) j] : w488775 S (v288669 b fun x => f x * g x) (Nat.add 1 (Nat.add i j)) :=
  w285731 (T := v288669 b f) (U := v288669 b g) fun R h h' => (v288669 b _).mono (fun x m => (abs_mul _ _).trans_le (by
    rw [pow_add]; exact mul_le_mul (h x m) (h' x m) (abs_nonneg _) ((abs_nonneg _).trans (h x m)))) (w857491 R).1
instance w101418 [w488775 S (v288669 b f) i] [w488775 S (w943200 n) j] : w488775 S (v288669 b fun x => f x ^ n) (Nat.add 1 (Nat.add i j)) :=
  w285731 (T := v288669 b f) (U := w943200 n) fun R h h' => (v288669 b _).mono (fun x m => (abs_pow _ _).trans_le (by
    rw [pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (h x m) n)) ((Nat.mul_le_mul_left R h').trans (w857491 R).2.1)
instance w761964 [h : w488775 S (w369169 b u) i] : w488775 S (v288669 b fun x => u x) i := h
instance w890722 : w488775 S (v288669 (· + 2) fun x : ℝ => x) 2 := w940284 fun x m => by rw [abs_of_nonneg (by linarith)]; linarith
instance w631338 {a : ℝ} [w488775 S (w943200 a) i] : w488775 S (v288669 b fun _ => a) i := w822515 (T := w943200 a) fun R h x m =>
  le_trans h (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two m R))
theorem w344125 [h : w488775 S (v288669 b f) i] (e : ∀ x, (u x : ℝ) = f x) : w488775 S (w369169 b u) i := (congrArg (fun f => w488775 S (v288669 b f) i) (funext e)).mpr h
theorem w805611 [w488775 S (w369169 b v) i] (e : ∀ x, u x ≤ v x) : w488775 S (w369169 b u) i := w822515 (T := w369169 b v) fun _ h x m =>
  le_trans (by simpa using e x) (h x m)
instance w926738 [w488775 S (w369169 b u) i] [w488775 S (w369169 b v) j] : w488775 S (w369169 b fun x => u x + v x) (Nat.add 1 (Nat.add i j)) :=
  w344125 (h := w381843) fun _ => Nat.cast_add _ _
instance w239934 [w488775 S (w369169 b u) i] [w488775 S (w369169 b v) j] : w488775 S (w369169 b fun x => u x * v x) (Nat.add 1 (Nat.add i j)) :=
  w344125 (h := w598344) fun _ => Nat.cast_mul _ _
instance w503800 [w488775 S (w369169 b u) i] [w488775 S (w943200 n) j] : w488775 S (w369169 b fun x => u x ^ n) (Nat.add 1 (Nat.add i j)) :=
  w344125 (h := w101418) fun _ => Nat.cast_pow _ _
instance w418114 [w488775 S (w369169 b u) i] : w488775 S (w369169 b fun x => u x - v x) i := w805611 fun _ => Nat.sub_le _ _
instance w486823 [w488775 S (w369169 b u) i] : w488775 S (w369169 b fun x => u x / v x) i := w805611 fun _ => Nat.div_le_self _ _
instance w216399 [w488775 S (w369169 b fun x => u x + v x) i] : w488775 S (w369169 b fun x => max (u x) (v x)) i :=
  w805611 (v := fun x => u x + v x) fun _ => max_le le_self_add le_add_self
instance w672267 : w488775 S (w369169 (↑) fun X : ℕ => X) 2 := w940284 fun X _ => (Nat.abs_cast X).le
instance w957391 : w488775 S (w369169 w570428 fun X : ℕ => X) 2 := w940284 fun X _ => (Nat.abs_cast X).trans_le (le_add_of_nonneg_right zero_le_two)
instance w877573 [w488775 S (w943200 n) i] : w488775 S (w369169 b fun _ => n) i := w631338
instance w717860 {f : ℝ → ℝ} [w488775 S (v288669 (fun x => x) f) i] : w488775 S (w278451 fun c => ∀ x : ℝ, 2 ≤ x → f x ≤ x ^ c) i :=
  w822515 (T := v288669 (fun x => x) f) fun _ h _ m x l => (le_abs_self _).trans ((v288669 (fun x => x) f).mono h m x l)
instance w927057 : w488775 S (v288669 (fun x => x) fun x : ℝ => x) 2 := w940284 fun x m => (abs_of_nonneg (zero_le_two.trans m)).le
theorem w795824 [h : w488775 S (v288669 b g) i] (e : ∀ x, f x = g x) : w488775 S (v288669 b f) i := funext e ▸ h
instance w729321 [w488775 S (v288669 b f) i] : w488775 S (v288669 b fun x => -f x) i := w822515 (T := v288669 b f) fun _ h x m => (abs_neg _).trans_le (h x m)
instance w203759 [w488775 S (v288669 b fun x => f x + -g x) i] : w488775 S (v288669 b fun x => f x - g x) i := w795824 fun _ => sub_eq_add_neg _ _
section
open Polynomial
variable {p q : ℝ[X]} {r s : ℕ[X]} {a : ℝ}
instance [w488775 S (v288669 b fun x => p.eval (f x) + q.eval (f x)) i] : w488775 S (v288669 b fun x => (p + q).eval (f x)) i := w795824 fun _ => eval_add
instance [w488775 S (v288669 b fun x => p.eval (f x) * q.eval (f x)) i] : w488775 S (v288669 b fun x => (p * q).eval (f x)) i := w795824 fun _ => eval_mul
instance [w488775 S (v288669 b fun x => p.eval (f x) ^ n) i] : w488775 S (v288669 b fun x => (p ^ n).eval (f x)) i := w795824 fun _ => eval_pow _
instance [w488775 S (v288669 b f) i] : w488775 S (v288669 b fun x => X.eval (f x)) i := w795824 fun _ => eval_X
instance [w488775 S (w943200 a) i] : w488775 S (v288669 b fun x => (C a).eval (f x)) i := w795824 (h := w631338) fun _ => eval_C
instance : w488775 S (v288669 b fun x => (1 : ℝ[X]).eval (f x)) 2 := w795824 (h := w631338) fun _ => eval_one
instance [w488775 S (w943200 n) i] : w488775 S (v288669 b fun x => (n : ℝ[X]).eval (f x)) i := w795824 (h := w631338) fun _ => eval_natCast
instance [n.AtLeastTwo] [w488775 S (w943200 n) i] : w488775 S (v288669 b fun x => (OfNat.ofNat n : ℝ[X]).eval (f x)) i :=
  w795824 (g := fun _ => n) (h := w631338) fun _ => eval_natCast
instance [w488775 S (w369169 b fun x => r.eval (u x) + s.eval (u x)) i] : w488775 S (w369169 b fun x => (r + s).eval (u x)) i := w805611 fun _ => eval_add.le
instance [w488775 S (w369169 b fun x => r.eval (u x) * s.eval (u x)) i] : w488775 S (w369169 b fun x => (r * s).eval (u x)) i := w805611 fun _ => eval_mul.le
instance [w488775 S (w369169 b fun x => r.eval (u x) ^ n) i] : w488775 S (w369169 b fun x => (r ^ n).eval (u x)) i := w805611 fun _ => (eval_pow _).le
instance [w488775 S (w369169 b u) i] : w488775 S (w369169 b fun x => X.eval (u x)) i := w805611 fun _ => eval_X.le
instance [w488775 S (w943200 n) i] : w488775 S (w369169 b fun x => (C n).eval (u x)) i := w805611 (v := fun _ => n) fun _ => eval_C.le
instance : w488775 S (w369169 b fun x => (1 : ℕ[X]).eval (u x)) 2 := w805611 (v := fun _ => 1) fun _ => eval_one.le
instance [w488775 S (w943200 n) i] : w488775 S (w369169 b fun x => (n : ℕ[X]).eval (u x)) i := w805611 (v := fun _ => n) fun _ => eval_natCast.le
instance [n.AtLeastTwo] [w488775 S (w943200 n) i] : w488775 S (w369169 b fun x => (OfNat.ofNat n : ℕ[X]).eval (u x)) i :=
  w805611 (v := fun _ => n) fun _ => eval_natCast.le
end
instance v480059 {g : ℕ → ℕ} {a : ℕ} [w488775 S (w369169 w570428 g) i] [w488775 S (w943200 (max n a)) j] :
    w488775 S (w943200 (g^[n] a)) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  up (T := .v376620 fun M => g^[n] a ≤ (M + 2) ^ (M + 2)) (fun _ ⟨_, l, h⟩ => le_trans h (by gcongr; omega)) (x := w285731 (T := w369169 w570428 g)
    (U := w943200 (max n a)) fun R h h' => ⟨_, le_rfl, by
      have k : ∀ m, g^[m] a + 2 ≤ (R + 2) ^ (R + 2) ^ m := fun m => by
        induction m with
        | zero => simpa using le_of_max_le_right h'
        | succ m k =>
          have : g (g^[m] a) ≤ (g^[m] a + 2) ^ R := by
            have := (le_abs_self (g _ : ℝ)).trans (h (g^[m] a) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
            rw [w570428] at this; exact_mod_cast this
          rw [Function.iterate_succ_apply', pow_succ _ m, pow_mul]
          refine le_trans ?_ (Nat.pow_le_pow_left k _)
          rw [pow_add]
          have := Nat.mul_le_mul_left ((g^[m] a + 2) ^ R) (Nat.pow_le_pow_left (Nat.le_add_left 2 (g^[m] a)) 2)
          have := Nat.one_le_pow R (g^[m] a + 2) (Nat.succ_pos _)
          omega
      exact le_self_add.trans ((k n).trans (w596892 (by have := (w857491 R).2.2; omega) (w596892 le_rfl (le_of_max_le_left h'))))⟩)
end w488775
def w497977 (f : ℕ → ℕ) : Prop := w213904 (w278451 fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c) 0 w943200 fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c
def w719490 (f : ℕ → ℕ) : Prop := w213904 (w278451 fun c => ∀ X, f X ≤ (X + 2) ^ c) 0 w943200 fun c => ∀ X, f X ≤ (X + 2) ^ c
namespace w497977
variable {u v : ℕ → ℕ}
theorem const (n : ℕ) : w497977 fun _ => n := w224045 ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem v011996 : w497977 fun X => X := w224045 ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul (h : w497977 u) (h' : w497977 v) : w497977 fun X => u X * v X := let ⟨c, a⟩ := h.w570199; let ⟨d, b⟩ := h'.w570199
  w224045 ⟨c + d, fun X l => pow_add X c d ▸ Nat.mul_le_mul (a X l) (b X l)⟩
theorem pow (n : ℕ) (h : w497977 u) : w497977 fun X => u X ^ n := let ⟨c, a⟩ := h.w570199
  w224045 ⟨c * n, fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (a X l) n⟩
theorem add (h : w497977 u) (h' : w497977 v) : w497977 fun X => u X + v X := let ⟨c, a⟩ := h.w570199; let ⟨d, b⟩ := h'.w570199
  w224045 ⟨c + d + 1, fun X l => by
    have a := (a X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have b := (b X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [pow_succ]; nlinarith⟩
end w497977

end w399838.w930260
