import P.M64480

set_option autoImplicit false
namespace w299695

theorem w284523 (k x : ℕ) : w731930 k x = w920401.w731930 k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [w731930, w920401.w731930, ih]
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
theorem w781078 (k R : ℕ) : E (k + 1) R = w731930 (E k R) (E k R) := rfl
theorem w360356 (R : ℕ) : E 0 R = R := rfl
theorem w579519 (a b R : ℕ) : E a (E b R) = E (a + b) R := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [w781078, ih, Nat.add_right_comm, w781078]
theorem w848451 {a b : ℕ} (h : a ≤ b) (R : ℕ) : E a R ≤ E b R :=
  monotone_nat_of_le_succ (f := fun k => E k R) (fun _ => w765902 _ _) h
theorem w633640 (k R : ℕ) : R ≤ E k R := w848451 (Nat.zero_le k) R
theorem w689939 (k : ℕ) {R R' : ℕ} (h : R ≤ R') : E k R ≤ E k R' := by
  induction k with
  | zero => exact h
  | succ k ih => exact (w249048 ih _).trans (w566885 _ ih)
theorem w524132.mono {R R' : ℕ} (h : w524132 R) (h' : R ≤ R') : w524132 R' := le_trans h h'
theorem w524132.E {R : ℕ} (h : w524132 R) (k : ℕ) : w524132 (E k R) := h.mono (w633640 k R)
theorem up {a j k R : ℕ} (h : a ≤ E j R) (hjk : j ≤ k := by norm_num) : a ≤ E k R := h.trans (w848451 hjk R)
theorem w718892 {a R : ℕ} (k : ℕ) (h : a ≤ R) : a ≤ E k R := h.trans (w633640 k R)
theorem w956890 {x : ℝ} {j k R : ℕ} (h : x ≤ E j R) (hjk : j ≤ k := by norm_num) : x ≤ E k R :=
  h.trans (Nat.cast_le.2 (w848451 hjk R))
theorem w003310 {x : ℝ} {R : ℕ} (k : ℕ) (h : x ≤ R) : x ≤ E k R := h.trans (Nat.cast_le.2 (w633640 k R))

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
theorem v791119 {k R a : ℕ} (hR : w524132 R) (h : Le 99 (E k R) a) : a ≤ E (k + 1) R :=
  (h (hR.E k)).trans (w249048 (le_trans (by norm_num) (hR.E k)) _)
theorem w938564 {R a : ℕ} (hR : w524132 R) (h : Le 99 R a) : a ≤ E 1 R := v791119 (k := 0) hR h
theorem v480059 {R n : ℕ} (hR : w524132 R) (hn : n ≤ R) : w731930 (99 * n) R ≤ E 2 R :=
  (w249048 (w938564 hR ((Le.mul Le.v952775 (Le.v570375 hn) : Le 1 R _).mono)) R).trans (w566885 _ (w633640 1 R))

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
theorem w117147 {k R : ℕ} {x : ℝ} (hR : w524132 R) (h : w090616 99 (E k R) x) : x ≤ E (k + 1) R :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self x).trans h1).trans (Nat.cast_le.2 (v791119 hR h2))

example {R a b : ℕ} (hR : w524132 R) (ha : a ≤ R) (hb : b ≤ E 3 R) : (a + 2) ^ b * b.factorial + 7 ≤ E 5 R := by
  have ha := w718892 4 ha
  have hb : b ≤ E 4 R := up hb
  refine v791119 hR ?_
  repeat' first | exact Le.v570375 ha | exact Le.v570375 hb | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702

theorem w767388.w641148 {g M b : ℕ} (h : w767388 g M b) : w524132 b :=
  le_trans (le_trans (show 65536 ≤ w731930 2 4 from le_rfl) ((w566885 2 (by omega)).trans (w249048 (by norm_num) _)))
    (h.low.trans h.le.1)
theorem w767388.w131021 {g M b : ℕ} (h : w767388 g M b) : g ≤ b :=
  (Nat.le_add_right g 8).trans ((w765902 3 _).trans (h.low.trans h.le.1))
theorem w767388.v585129 {g M b : ℕ} (h : w767388 g M b) : 0 < M := h.w441847.1

end w299695
