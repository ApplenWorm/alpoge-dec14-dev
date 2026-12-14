import P.M58304
import P.M62421
set_option autoImplicit false
noncomputable section
namespace w299695
variable {i j k R a : ℕ} {α β : Type}
theorem w261255 (hR : w524132 R) (h : Le 99 (E 0 R) a) : a ≤ w731930 99 R := h hR
namespace Le
theorem v514491 (h : a ≤ R) : Le j (E k R) a := v570375 (w718892 k h)
theorem v056575 (h : a ≤ E i R) (hik : i ≤ k) : Le j (E k R) a := v570375 (up h hik)
theorem w581959 {x : Fintype (Fin a)} (h : Le j R a) : Le j R (@Fintype.card (Fin a) x) := h.v558824 (by convert (Fintype.card_fin a).le)
theorem w254598 [Fintype α] [Fintype β] {x : Fintype (α ⊕ β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α ⊕ β) x) := (h.add h').v558824 (by convert Fintype.card_sum.le)
theorem w718084 [Fintype α] [Fintype β] {x : Fintype (α × β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α × β) x) := (h.mul h').v558824 (by convert (Fintype.card_prod α β).le)
theorem w953080 [Fintype α] {x : Fintype (Option α)} (h : Le j R (Fintype.card α)) :
    Le (j + 1) R (@Fintype.card (Option α) x) := (h.add (b := 1) v952775).v558824 (by convert Fintype.card_option.le)
theorem w521442 [Fintype α] {p : α → Prop} {x : Fintype {y // p y}} (h : Le j R (Fintype.card α)) :
    Le j R (@Fintype.card {y // p y} x) := h.v558824 (Fintype.card_subtype_le p)
theorem w350092 [Fintype α] [Fintype β] {x : Fintype (α → β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 2) R (@Fintype.card (α → β) x) := (h'.pow h).v558824 (by classical convert (Fintype.card_fun (α := α) (β := β)).le)
end Le
theorem w490702 {b b' c y B : ℕ} {x A : ℝ} (hb : w524132 b') (h1 : b ≤ b') (h2 : c ≤ b') (w160042 : 0 ≤ A) (hx : x ≤ A ^ c)
    (hy : (y : ℝ) ≤ A ^ c) (hB : B ≤ E j (b + ⌈x⌉₊)) : B + y ≤ E (j + 2) (b' + ⌈A⌉₊) := by
  have p : A ^ c ≤ (⌈A⌉₊ ^ c : ℕ) := by push_cast; exact pow_le_pow_left₀ w160042 (Nat.le_ceil A) c
  have hR : w524132 (b' + ⌈A⌉₊) := hb.mono (Nat.le_add_right _ _)
  have q : b + ⌈A⌉₊ ^ c ≤ E 1 (b' + ⌈A⌉₊) := w938564 hR ((Le.v570375 (h1.trans (Nat.le_add_right _ _))).add
    ((Le.v570375 (Nat.le_add_left _ _)).pow (Le.v570375 (h2.trans (Nat.le_add_right _ _)))))
  refine v791119 hR ((Le.v570375 ?_).add (Le.v570375 (up ((Nat.cast_le.1 (hy.trans p)).trans ((Nat.le_add_left _ _).trans q)) (by omega))))
  rw [← w579519]
  exact hB.trans (w689939 j ((Nat.add_le_add_left (Nat.ceil_le.2 (hx.trans p)) b).trans q))
end w299695

namespace w228282
def w868128 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace w868128
variable {f f' : ℝ → ℝ} {c c' : ℕ}
theorem v651521 (h : w868128 c f) (b : c ≤ c') : ∃ c ≤ c', ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c := ⟨c, b, h⟩
theorem const (a : ℕ) : w868128 a fun _ => a := fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩
theorem v122109 : w868128 1 fun _ => 1 := by simpa using const 1
theorem v224196 : w868128 2 fun _ => 2 := by simpa using const 2
theorem v011996 : w868128 1 fun A => A := fun A h => ⟨by linarith, by simp⟩
theorem mul (h : w868128 c f) (h' : w868128 c' f') : w868128 (c + c') fun A => f A * f' A := fun A hA =>
  ⟨mul_nonneg (h A hA).1 (h' A hA).1, by rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩
theorem add (h : w868128 c f) (h' : w868128 c' f') : w868128 (c + c' + 1) fun A => f A + f' A := fun A hA => by
  refine ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : w868128 c f) (n : ℕ) : w868128 (c * n) fun A => f A ^ n := fun A hA =>
  ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩
end w868128
def w004981 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ c
namespace w004981
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem v651521 (x : w004981 a f) (y : a ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c := ⟨a, y, x⟩
theorem const (k : ℕ) : w004981 k fun _ => k := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)
theorem v011996 : w004981 1 fun W => W := fun _ _ => by simp
theorem mul (x : w004981 a f) (y : w004981 b h) : w004981 (a + b) fun W => f W * h W := fun W w =>
  pow_add W a b ▸ Nat.mul_le_mul (x W w) (y W w)
theorem add (x : w004981 a f) (y : w004981 b h) : w004981 (a + b + 1) fun W => f W + h W := fun W w => by
  have h1 := (x W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (W ^ (a + b)) w
  rw [pow_succ]
  show f W + h W ≤ _
  omega
theorem pow (x : w004981 a f) (k : ℕ) : w004981 (a * k) fun W => f W ^ k := fun W w => pow_mul W a k ▸ Nat.pow_le_pow_left (x W w) k
end w004981
def w661183 (e : ℕ) (f : ℕ → ℕ) : Prop := ∀ N, f N ≤ (N + 2) ^ e
namespace w661183
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem v651521 (x : w661183 a f) (y : a ≤ b) : ∃ c ≤ b, ∀ N, f N ≤ (N + 2) ^ c := ⟨a, y, x⟩
theorem mono (x : w661183 a f) (y : a ≤ b) : w661183 b f := fun N => (x N).trans (Nat.pow_le_pow_right (by omega) y)
theorem const (c : ℕ) : w661183 c fun _ => c := fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
theorem v011996 : w661183 1 fun N => N := fun N => by simp
theorem mul (x : w661183 a f) (y : w661183 b h) : w661183 (a + b) fun N => f N * h N := fun N =>
  pow_add (N + 2) a b ▸ Nat.mul_le_mul (x N) (y N)
theorem add (x : w661183 a f) (y : w661183 b h) : w661183 (a + b + 1) fun N => f N + h N := fun N => by
  have h1 := (x N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  show f N + h N ≤ _
  nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]
theorem pow (x : w661183 a f) (k : ℕ) : w661183 (a * k) fun N => f N ^ k := fun N =>
  pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (x N) k
theorem comp (x : w661183 a f) (y : w661183 b h) : w661183 ((b + 2 + 1) * a) fun N => f (h N) := fun N =>
  (x _).trans ((y.add (const 2)).pow a N)
theorem w236842 (κ : Type) [Fintype κ] : w661183 ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ) (w556393.w236842 κ) :=
  (const _).mul ((v011996.add (const 1)).pow _)
theorem w091031 (κ : Type) [Fintype κ] : w661183 ((Fintype.card κ + (1 + 1) + 2 + 1) *
    ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ)) (w556393.w091031 κ) := (w236842 κ).comp ((const _).mul (v011996.mul v011996))
end w661183
end w228282
