import P.M60241

namespace w823596

open Complex ComplexConjugate

def w632472 {A : Type} [Primcodable A] (f : A → ℂ) : Prop :=
  ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - ((q (a, n)).1.1 + (q (a, n)).1.2 * I) / ((q (a, n)).2 + 1)‖ ≤ 1 / 2 ^ n

variable {A B : Type} [Primcodable A] [Primcodable B] {f g : A → ℂ}

noncomputable def w466967 (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

def w547451 (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * (t.2 + 1) + t.1.1 * (s.2 + 1), s.1.2 * (t.2 + 1) + t.1.2 * (s.2 + 1)),
    s.2 * t.2 + s.2 + t.2)

def w875695 (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * t.1.1 - s.1.2 * t.1.2, s.1.1 * t.1.2 + s.1.2 * t.1.1), s.2 * t.2 + s.2 + t.2)

def w259709 (t : (ℤ × ℤ) × ℕ) : ℕ := t.1.1.natAbs + t.1.2.natAbs

@[fun_prop] theorem w197958 {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => w547451 (s a) (t a) := by
  unfold w547451
  fun_prop

@[fun_prop] theorem w685145 {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => w875695 (s a) (t a) := by
  unfold w875695
  fun_prop

@[fun_prop] theorem w386340 {s : A → (ℤ × ℤ) × ℕ} (hs : Computable s) :
    Computable fun a => w259709 (s a) := by
  unfold w259709
  fun_prop

theorem w250714 (s t : ℕ) : ((s * t + s + t : ℕ) : ℂ) + 1 = (s + 1) * (t + 1) := by
  push_cast
  ring

theorem w570134 (s t : (ℤ × ℤ) × ℕ) : w466967 (w547451 s t) = w466967 s + w466967 t := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) s.2
  have := Nat.cast_add_one_ne_zero (R := ℂ) t.2
  simp only [w466967, w547451, w250714]
  push_cast
  field_simp
  ring

theorem w330177 (s t : (ℤ × ℤ) × ℕ) : w466967 (w875695 s t) = w466967 s * w466967 t := by
  simp only [w466967, w875695, w250714]
  rw [div_mul_div_comm]
  congr 1
  push_cast
  linear_combination (-(s.1.2 * t.1.2 : ℂ)) * I_mul_I

theorem w443153 (t : (ℤ × ℤ) × ℕ) : (w466967 t).re = t.1.1 / (t.2 + 1) := by
  rw [w466967, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_re]
  simp

theorem w140486 (t : (ℤ × ℤ) × ℕ) : (w466967 t).im = t.1.2 / (t.2 + 1) := by
  rw [w466967, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_im]
  simp

theorem w831635 (t : (ℤ × ℤ) × ℕ) : ‖w466967 t‖ ≤ w259709 t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have : (1 : ℝ) ≤ |(t.2 : ℝ) + 1| := by
    rw [abs_of_pos (by positivity)]
    simp
  simp only [w443153, w140486, abs_div, w259709, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  exact add_le_add (div_le_self (abs_nonneg _) this) (div_le_self (abs_nonneg _) this)

theorem w073535 (z : ℂ) {ε : ℝ} (h : 0 < ε) : ∃ t, ‖z - w466967 t‖ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos h)
  have u : ∀ x : ℝ, |x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1)| ≤ 1 / (k + 1) := fun x => by
    have w450000 : (0 : ℝ) < k + 1 := by positivity
    rw [show x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1) = Int.fract (x * (k + 1)) / (k + 1) by
      rw [Int.fract]; field_simp, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) w450000.le)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le w450000.le
  refine ⟨((⌊z.re * (k + 1)⌋, ⌊z.im * (k + 1)⌋), k), (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [sub_re, sub_im, w443153, w140486]
  linarith [u z.re, u z.im]

theorem w631202 : w632472 f ↔ ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - w466967 (q (a, n))‖ ≤ 1 / 2 ^ n := Iff.rfl

theorem w912704 {q : A × ℕ → (ℤ × ℤ) × ℕ} {c : A → ℕ} (hq : Computable q) (hc : Computable c)
    (h : ∀ a n, ‖f a - w466967 (q (a, n))‖ ≤ c a / 2 ^ n) : w632472 f := by
  refine w631202.2 ⟨fun x => q (x.1, x.2 + c x.1), by fun_prop, fun a n => (h a _).trans ?_⟩
  have : (c a : ℝ) ≤ 2 ^ c a := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem w693032 {t : A → (ℤ × ℤ) × ℕ} (h : Computable t) : w632472 fun a => w466967 (t a) :=
  w631202.2 ⟨fun x => t x.1, by fun_prop, fun a n => by simp⟩

theorem w304331 (h : w632472 f) : REPred fun a => 0 < (f a).re := by
  obtain ⟨q, a, b⟩ := w631202.1 h
  refine (w454763.w934944 (q := fun x => (q x).2 + 1 < (q x).1.1.toNat * 2 ^ x.2)
    (w686899.w919419 (by fun_prop) (by fun_prop))).of_eq fun x => ?_
  have e : ∀ n, (q (x, n)).2 + 1 < (q (x, n)).1.1.toNat * 2 ^ n ↔
      1 / 2 ^ n < (w466967 (q (x, n))).re := fun n => by
    rw [w443153, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    generalize (q (x, n)).1.1 = z
    generalize (q (x, n)).2 = k
    rcases le_total 0 z with c | c
    · lift z to ℕ using c
      rw [Int.toNat_natCast, Int.cast_natCast]
      norm_cast
    · refine iff_of_false (by simp [Int.toNat_eq_zero.2 c]) (not_lt.2 ?_)
      have : (z : ℝ) ≤ 0 := by exact_mod_cast c
      exact (mul_nonpos_of_nonpos_of_nonneg this (by positivity)).trans (by positivity)
  have u : ∀ n, |(f x).re - (w466967 (q (x, n))).re| ≤ 1 / 2 ^ n := fun n =>
    (abs_re_le_norm (f x - _)).trans (b x n)
  simp only [e]
  refine ⟨fun ⟨n, hn⟩ => by linarith [(abs_le.1 (u n)).1], fun c => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos c) (one_half_lt_one (α := ℝ))
  rw [one_div, inv_pow, ← one_div] at hn
  exact ⟨n, by linarith [(abs_le.1 (u n)).2]⟩

theorem w689122 {x y : ℂ} {c : ℝ} {n : ℕ} (h : ‖x‖ ≤ c) (k : ‖x - y‖ ≤ 1 / 2 ^ n) :
    ‖y‖ ≤ c + 1 := by
  have : (1 : ℝ) / 2 ^ n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  linarith [norm_le_insert x y]

theorem w494420 {x y x' y' : ℂ} {a b c d : ℝ} (h : ‖x - x'‖ ≤ a) (k : ‖y - y'‖ ≤ b)
    (h' : ‖y‖ ≤ c) (k' : ‖x'‖ ≤ d) : ‖x * y - x' * y'‖ ≤ a * c + d * b := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring]
  exact norm_add_le_of_le (norm_mul_le_of_le h h') (norm_mul_le_of_le k' k)

theorem w632472.v712382 (h : w632472 f) (k : ∀ a, f a = g a) : w632472 g := by
  obtain rfl : f = g := funext k
  exact h

theorem w632472.comp (h : w632472 f) {s : B → A} (hs : Computable s) : w632472 fun b => f (s b) := by
  obtain ⟨q, a, b⟩ := h
  exact ⟨fun x => q (s x.1, x.2), by fun_prop, fun x n => b _ _⟩

theorem w632472.int {n : A → ℤ} (h : Computable n) : w632472 fun a => (n a : ℂ) := by
  exact (w693032 (t := fun a => ((n a, 0), 0)) (by fun_prop)).v712382 fun a => by simp [w466967]

theorem w632472.v284890 {n : A → ℕ} (h : Computable n) : w632472 fun a => (n a : ℂ) := by
  exact (w632472.int (w686899.natCast h)).v712382 fun a => by simp

theorem w632472.i : w632472 fun _ : A => I := by
  exact (w693032 (t := fun _ => ((0, 1), 0)) (by fun_prop)).v712382 fun a => by simp [w466967]

theorem w632472.bound (h : w632472 f) : ∃ b : A → ℕ, Computable b ∧ ∀ a, ‖f a‖ ≤ b a := by
  obtain ⟨q, a, b⟩ := w631202.1 h
  refine ⟨fun x => w259709 (q (x, 0)) + 1, by fun_prop, fun x => ?_⟩
  have := b x 0
  have := w831635 (q (x, 0))
  have := norm_le_insert' (f x) (w466967 (q (x, 0)))
  push_cast
  norm_num at *
  linarith

theorem w632472.add (h : w632472 f) (k : w632472 g) : w632472 fun a => f a + g a := by
  obtain ⟨q, a, b⟩ := w631202.1 h
  obtain ⟨q', a', b'⟩ := w631202.1 k
  refine w912704 (q := fun x => w547451 (q x) (q' x)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  rw [w570134, add_sub_add_comm]
  refine (norm_add_le_of_le (b x n) (b' x n)).trans_eq ?_
  push_cast
  ring

theorem w632472.v480196 (h : w632472 f) : w632472 fun a => -f a := by
  obtain ⟨q, a, b⟩ := w631202.1 h
  refine w631202.2 ⟨fun x => ((-(q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← norm_neg]
  congr 1
  simp only [w466967]
  push_cast
  ring

theorem w632472.v121055 (h : w632472 f) (k : w632472 g) : w632472 fun a => f a - g a := by
  exact (h.add k.v480196).v712382 fun a => (sub_eq_add_neg _ _).symm

theorem w632472.mul (h : w632472 f) (k : w632472 g) : w632472 fun a => f a * g a := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨d, d₁, d₂⟩ := k.bound
  obtain ⟨q, a, b⟩ := w631202.1 h
  obtain ⟨q', a', b'⟩ := w631202.1 k
  refine w912704 (q := fun x => w875695 (q x) (q' x)) (c := fun x => c x + d x + 1) (by fun_prop)
    (by fun_prop) fun x n => ?_
  have := w494420 (b x n) (b' x n) (d₂ x) ((w689122 (c₂ x) (b x n)))
  rw [w330177]
  refine this.trans_eq ?_
  push_cast
  ring

theorem w632472.conj (h : w632472 f) : w632472 fun a => conj (f a) := by
  obtain ⟨q, a, b⟩ := w631202.1 h
  refine w631202.2 ⟨fun x => (((q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← Complex.norm_conj (f x - _)]
  congr 1
  simp [w466967]

theorem w632472.v947633 {p : A → Prop} [DecidablePred p] (hp : ComputablePred p) (h : w632472 f) (k : w632472 g) :
    w632472 fun a => if p a then f a else g a := by
  obtain ⟨q, a, b⟩ := w631202.1 h
  obtain ⟨q', a', b'⟩ := w631202.1 k
  refine w631202.2 ⟨fun x => if p x.1 then q x else q' x,
    w686899.v947633 (w686899.w536098 hp Computable.fst) a a', fun x n => ?_⟩
  by_cases c : p x
  · simpa only [if_pos c] using b x n
  · simpa only [if_neg c] using b' x n

theorem w632472.v269580 (h : w632472 f) (k : w632472 g) : REPred fun a => ‖f a‖ < ‖g a‖ := by
  refine (w304331 ((k.mul k.conj).v121055 (h.mul h.conj))).of_eq fun a => ?_
  rw [mul_conj', mul_conj', ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_re, sub_pos]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero

theorem w632472.v164908 (h : w632472 f) (k : w632472 g) : REPred fun a => f a ≠ g a := by
  exact ((w632472.v284890 (Computable.const 0)).v269580 (h.v121055 k)).of_eq fun a => by simp [sub_eq_zero]

theorem w632472.v308409 (h : w632472 f) (k : ∀ a, f a ≠ 0) : w632472 fun a => (f a)⁻¹ := by
  obtain ⟨c, c₁, c₂⟩ := w454763.w658861 ((w632472.v284890 (Computable.const 1)).v269580
    ((h.comp Computable.fst).mul (w632472.v284890 (A := A × ℕ) Computable.snd))) fun a => by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖f a‖⁻¹
      refine ⟨m, ?_⟩
      rw [inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 (k a))] at hm
      simpa using hm
  obtain ⟨q, q₁, q₂⟩ := w454763.w658861 (A := A × ℕ) (B := (ℤ × ℤ) × ℕ)
    (((((h.comp (s := fun x : (A × ℕ) × (ℤ × ℤ) × ℕ => x.1.1) (by fun_prop)).mul
      (w693032 Computable.snd)).v121055 (w632472.v284890 (Computable.const 1))).mul
      (w632472.v284890 (n := fun x => 2 ^ x.1.2) (by fun_prop))).v269580 (w632472.v284890 (Computable.const 1)))
    fun a => by
      have w085608 := norm_pos_iff.2 (k a.1)
      obtain ⟨t, ht⟩ := w073535 (f a.1)⁻¹ (ε := (‖f a.1‖ * 2 ^ a.2)⁻¹) (by positivity)
      refine ⟨t, ?_⟩
      have e : f a.1 * w466967 t - 1 = -(f a.1 * ((f a.1)⁻¹ - w466967 t)) := by
        rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
      rw [← one_div (_ * _), lt_div_iff₀ (by positivity)] at ht
      simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
        Nat.cast_ofNat, Complex.norm_ofNat]
      linarith
  refine w912704 q₁ c₁ fun a n => ?_
  have u := c₂ a
  have v := q₂ (a, n)
  have e : f a * w466967 (q (a, n)) - 1 = -(f a * ((f a)⁻¹ - w466967 (q (a, n)))) := by
    rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
  simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
    Nat.cast_ofNat, Complex.norm_ofNat, Complex.norm_natCast] at u v
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ ‖(f a)⁻¹ - w466967 (q (a, n))‖ * 2 ^ n := by positivity
  have : (0 : ℝ) ≤ c a := by positivity
  nlinarith

theorem w632472.v054060 {s : A × ℕ → ℂ} (h : w632472 s) (k : ∀ a n, ‖f a - s (a, n)‖ ≤ 1 / 2 ^ n) : w632472 f := by
  obtain ⟨q, a, b⟩ := w631202.1 h
  refine w912704 (q := fun x => q (x, x.2)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s (x, n)) _).trans
    ((add_le_add (k x n) (b (x, n) n)).trans_eq ?_)
  push_cast
  ring

theorem w632472.v945294 {s : A × B → ℂ} (h : w632472 s) {l : A → List B} (hl : Computable l) :
    w632472 fun a => ((l a).map fun b => s (a, b)).sum := by
  obtain ⟨q, a, b⟩ := w631202.1 h
  refine w912704 (q := fun x => (l x.1).foldr (fun y t => w547451 (q ((x.1, y), x.2)) t) ((0, 0), 0))
    (c := fun x => (l x).length) (by fun_prop) (by fun_prop) fun x n => ?_
  dsimp only
  induction l x with
  | nil => simp [w466967]
  | cons y L ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons, w570134, add_sub_add_comm]
    refine (norm_add_le_of_le (b _ n) ih).trans_eq ?_
    rw [List.length_cons]
    push_cast
    ring

theorem w632472.v967958 {s : A × B → ℂ} (h : w632472 s) {l : A → List B} (hl : Computable l) :
    w632472 fun a => ((l a).map fun b => s (a, b)).prod := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨q, a, b⟩ := w631202.1 h
  refine w912704 (q := fun x => (l x.1).foldr (fun y t => w875695 (q ((x.1, y), x.2)) t) ((1, 0), 0))
    (c := fun x => (l x).length * (((l x).map fun y => c (x, y)).sum + 1) ^ (l x).length)
    (by fun_prop) (by fun_prop) fun x n => ?_
  have hM : ∀ y ∈ l x, c (x, y) ≤ ((l x).map fun y => c (x, y)).sum := fun y hy =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
  dsimp only
  generalize ((l x).map fun y => c (x, y)).sum = M at hM
  have w064955 : (0 : ℝ) ≤ M := by positivity
  suffices ‖((l x).map fun b => s (x, b)).prod‖ ≤ (M + 1) ^ (l x).length ∧ _ from this.2
  generalize l x = L at hM ⊢
  induction L with
  | nil => simp [w466967]
  | cons y L ih =>
    obtain ⟨i₁, i₂⟩ := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
    have u : ‖s (x, y)‖ ≤ M := (c₂ _).trans (Nat.cast_le.2 (hM y List.mem_cons_self))
    rw [List.map_cons, List.prod_cons, List.foldr_cons, w330177, List.length_cons, norm_mul]
    have : (0 : ℝ) ≤ (M + 1) ^ L.length := by positivity
    refine ⟨?_, (w494420 (b _ n) i₂ i₁ (w689122 u (b _ n))).trans ?_⟩
    · rw [pow_succ']
      exact mul_le_mul (by linarith) i₁ (norm_nonneg _) (by positivity)
    · rw [← sub_nonneg]
      push_cast
      ring_nf
      positivity

theorem w632472.w431746 {s : A × ℕ → ℂ} (h : w632472 s) {n : A → ℕ} (hn : Computable n) :
    w632472 fun a => ∑ k ∈ Finset.range (n a), s (a, k) := by
  exact (h.v945294 (w686899.v377363 hn)).v712382 fun a => by
    induction n a with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem w632472.pow (h : w632472 f) {n : A → ℕ} (hn : Computable n) : w632472 fun a => f a ^ n a := by
  exact ((h.comp (B := A × ℕ) Computable.fst).v967958 (w686899.v377363 hn)).v712382 fun a => by simp

end w823596
