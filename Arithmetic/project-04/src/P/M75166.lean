import P.M07940
set_option autoImplicit false

namespace w456828
def w524132 (R : ℕ) : Prop := 65536 ≤ R
theorem w835149 (k x : ℕ) : w731930 (k + 1) x = 2 ^ w731930 k x := rfl
theorem w506559 (a b x : ℕ) : w731930 a (w731930 b x) = w731930 (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [w835149, ih, Nat.add_right_comm, w835149]
theorem w249048 {a b : ℕ} (h : a ≤ b) (x : ℕ) : w731930 a x ≤ w731930 b x :=
  monotone_nat_of_le_succ (f := fun k => w731930 k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem w765902 (k x : ℕ) : x ≤ w731930 k x := w249048 (Nat.zero_le k) x
theorem w566885 (k : ℕ) {x y : ℕ} (h : x ≤ y) : w731930 k x ≤ w731930 k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem w524132.mono {R w678882 : ℕ} (h : w524132 R) (h2 : R ≤ w678882) : w524132 w678882 := le_trans h h2
def Le (j R a : ℕ) : Prop := w524132 R → a ≤ w731930 j R
theorem v032406 {x : ℕ} (h : w524132 x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem w524132.w731930 {R : ℕ} (h : w524132 R) (j : ℕ) : w524132 (w731930 j R) := h.mono (w765902 j R)
namespace Le
variable {j R a b : ℕ}
theorem v570375 (h : a ≤ R) : Le j R a := fun _ => h.trans (w765902 j R)
theorem v952775 (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (w765902 j R)
theorem v458496 (h : a ≤ 65536) : Le j R a := v952775 h
theorem v558824 (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (w249048 hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (v032406 (hR.w731930 j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := v032406 (hR.w731930 j); have h4 : 65536 ≤ w731930 j R := hR.w731930 j
  rw [w835149]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ w731930 j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (w731930 j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ w731930 (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (v032406 (hR.w731930 j)))
theorem v576702 (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).v558824 a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem v121055 (ha : Le j R a) : Le j R (a - b) := ha.v558824 (Nat.sub_le _ _)
theorem v078602 {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (v032406 (hR.w731930 j)))
end Le
def w090616 (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace w090616
variable {j R b : ℕ} {x y : ℝ}
theorem v570375 (h0 : 0 ≤ x) (h : x ≤ R) : w090616 j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.v570375 le_rfl⟩
theorem v952775 (h : |x| ≤ 65536 := by norm_num) : w090616 j R x := ⟨65536, by exact_mod_cast h, Le.v952775⟩
theorem v508012 (h : Le j R b) : w090616 j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem v558824 (h : |x| ≤ |y|) (hy : w090616 j R y) : w090616 j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : w090616 j R x) (hjk : j ≤ k := by norm_num) : w090616 k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : w090616 j R x) (hy : w090616 j R y) : w090616 (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : w090616 j R x) (hy : w090616 j R y) : w090616 (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : w090616 j R x) (hb : Le j R b) : w090616 (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : w090616 j R x) (hy : w090616 j R y) : w090616 j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem v146156 (hx : w090616 j R x) : w090616 j R |x| := hx.v558824 (abs_abs x).le
theorem exp (hx : w090616 j R x) : w090616 (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.v952775 h2⟩
theorem v365686 (hx : w090616 j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.v558824 (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end w090616

def T (k x : ℕ) : ℕ := w731930 k (x + 65536)
theorem w896229 (k x : ℕ) : w524132 (T k x) := (Nat.le_add_left _ _).trans (w765902 k _)
theorem w433651 (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (w765902 k _)
theorem w459084 {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (w249048 h _).trans (w566885 _ (Nat.add_le_add_right h' _))
theorem w161764 {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (w459084 hjk hxy)
theorem w718892 {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (w433651 k x)
theorem w560616 {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  w161764 ((h (w896229 k x)).trans_eq (w506559 j k _)) hn le_rfl
theorem w117147 {a : ℝ} {n x : ℕ} (j k : ℕ) (h : w090616 j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self a).trans h1).trans (Nat.cast_le.2 (w560616 j k h2 hn))
theorem Le.T {j R a : ℕ} (k : ℕ) (h : Le j R a) : Le (k + (j + 1)) R (T k a) := fun hR =>
  (w566885 k ((h.add Le.v952775) hR)).trans_eq (w506559 _ _ _)
theorem w938509 {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x := w560616 (j + (0 + 1)) k ((Le.v570375 h).T j)
theorem w594116 (j n x : ℕ) : (T j)^[n] x ≤ T ((j + 1) * n) x := by
  induction n with
  | zero => exact w433651 _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact w161764 (w938509 ih) (le_of_eq (by ring))
theorem w714058 (k x : ℕ) : x + k ≤ w731930 k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)
theorem w746912 (k x : ℕ) : T k x ≤ w731930 (k + x + 4) 1 := by
  rw [← w506559, ← w506559, T, add_comm]
  exact w566885 _ (w714058 x _)

example {x a b : ℕ} (ha : a ≤ x) (hb : b ≤ T 3 x) : (a + 2) ^ b * b.factorial + 7 ≤ T 20 x := by
  have ha := w718892 3 ha
  refine w560616 9 3 ?_
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702

end w456828
