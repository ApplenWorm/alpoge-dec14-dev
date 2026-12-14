import P.M76127

namespace w595962.v556251

open Finset

variable {H : ℕ → ℕ} {s x y z u v w i j k l m n : ℕ}

theorem w767388.le (h : w767388 H) (b : ℕ) : b ≤ H b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h.2 b)

theorem w767388.w324033 (h : w767388 H) (o : i ≤ j) (b : ℕ) : H^[i] b ≤ H^[j] b :=
  Function.monotone_iterate_of_id_le h.le o b

class v752461 (H : ℕ → ℕ) (s x : ℕ) (i : outParam ℕ) : Prop where
  le : w767388 H → x ≤ H^[i] s

structure w098372 (H : ℕ → ℕ) (s i : ℕ) where
  val : ℕ
  level : v752461 H s val i

attribute [instance] w098372.level

namespace v752461

theorem v558824 (h : v752461 H s x i) (o : i ≤ j) : v752461 H s x j := ⟨fun g => (h.le g).trans (g.w324033 o s)⟩

theorem v929462 (h : x ≤ s) : v752461 H s x 0 := ⟨fun _ => h⟩

theorem v791119 [a : v752461 H s x i] [b : v752461 H s y j] (h : ∀ t, x ≤ t → y ≤ t → z ≤ (t + 2) ^ (t + 2)) :
    v752461 H s z (max i j + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h _ ((a.v558824 (le_max_left i j)).le g) ((b.v558824 (le_max_right i j)).le g)).trans (g.2 _)⟩

theorem w788277 (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)

instance add [v752461 H s x i] [v752461 H s y j] : v752461 H s (no_index (x + y)) (max i j + 1) :=
  v791119 (x := x) (y := y) fun t _ _ => le_trans (by nlinarith) (w788277 t)

instance mul [v752461 H s x i] [v752461 H s y j] : v752461 H s (x * y) (max i j + 1) :=
  v791119 fun t a b => le_trans ((Nat.mul_le_mul a b).trans (by nlinarith)) (w788277 t)

instance pow [v752461 H s x i] [v752461 H s y j] : v752461 H s (x ^ y) (max i j + 1) :=
  v791119 (x := x) (y := y) fun t _ _ =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

instance v038148 [v752461 H s x i] : v752461 H s x.factorial (max i i + 1) :=
  ⟨fun g => x.factorial_le_pow.trans ((pow (x := x) (y := x)).le g)⟩

theorem w338968 (h : x ≤ 10 ^ 4) : v752461 H s x 2 := ⟨fun g => by
  have : 4 ≤ H s := (Nat.pow_le_pow_left (Nat.le_add_left 2 s) 2).trans ((w788277 s).trans (g.2 s))
  exact h.trans (le_trans (by norm_num) ((g.2 4).trans (g.1 this)))⟩

instance : v752461 H s 0 2 := w338968 (by decide)
instance : v752461 H s 1 2 := w338968 (by decide)
instance : v752461 H s 2 2 := w338968 (by decide)
instance : v752461 H s 3 2 := w338968 (by decide)
instance : v752461 H s 4 2 := w338968 (by decide)
instance : v752461 H s 5 2 := w338968 (by decide)
instance : v752461 H s 8 2 := w338968 (by decide)
instance : v752461 H s 9 2 := w338968 (by decide)
instance : v752461 H s 10 2 := w338968 (by decide)
instance : v752461 H s 16 2 := w338968 (by decide)
instance : v752461 H s 32 2 := w338968 (by decide)
instance : v752461 H s 48 2 := w338968 (by decide)

instance v078602 {f : ℕ → ℕ} [a : v752461 H s x i] [b : ∀ g : w098372 H s i, v752461 H s (f g.val) j] :
    v752461 H s (∑ g ∈ range x, f g) (max i j + 1) :=
  have : v752461 H s (H^[j] s) j := ⟨fun _ => le_rfl⟩
  ⟨fun g => (sum_le_card_nsmul _ _ _ fun t o => (b ⟨t, ⟨fun _ => (mem_range.1 o).le.trans (a.le g)⟩⟩).le g).trans (by
    rw [card_range]
    exact (mul (x := x) (y := H^[j] s)).le g)⟩

instance v945294 {f : ℕ → ℕ} [v752461 H s x i] [∀ g : w098372 H s i, v752461 H s (f g.val) j] :
    v752461 H s ((List.range x).map f).sum (max i j + 1) := v078602

theorem w340776 (c : ℕ) (h : ∀ t, (∀ y j, j ≤ i → v752461 H s y j → v752461 H t y 0) → v752461 H t x c) :
    v752461 H s x (i + c) := ⟨fun g => by
  rw [add_comm, Function.iterate_add_apply]
  exact (h _ fun y j o a => v929462 ((a.v558824 o).le g)).le g⟩

variable [a : v752461 H s x i] [b : v752461 H s y j] [c : v752461 H s z k] [d : v752461 H s u l] [e : v752461 H s v m]
  [f : v752461 H s w n] {r q : ℕ}

variable (x)

include a in
theorem w135209 (h : ∀ t [v752461 H t x 0], v752461 H t r q) : v752461 H s r (i + q) :=
  w340776 q fun t o => @h t (o _ _ le_rfl a)

variable (y)

include a b in
theorem lift₂ (h : ∀ t [v752461 H t x 0] [v752461 H t y 0], v752461 H t r q) : v752461 H s r (max i j + q) :=
  w340776 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b)

variable (z)

include a b c in
theorem lift₃ (h : ∀ t [v752461 H t x 0] [v752461 H t y 0] [v752461 H t z 0], v752461 H t r q) :
    v752461 H s r (max i (max j k) + q) :=
  w340776 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c)

variable (u)

include a b c d in
theorem w038751 (h : ∀ t [v752461 H t x 0] [v752461 H t y 0] [v752461 H t z 0] [v752461 H t u 0], v752461 H t r q) :
    v752461 H s r (max i (max j (max k l)) + q) :=
  w340776 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d)

variable (v)

include a b c d e in
theorem w195344 (h : ∀ t [v752461 H t x 0] [v752461 H t y 0] [v752461 H t z 0] [v752461 H t u 0] [v752461 H t v 0], v752461 H t r q) :
    v752461 H s r (max i (max j (max k (max l m))) + q) := w340776 q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)

variable (w)

include a b c d e f in
theorem w415616 (h : ∀ t [v752461 H t x 0] [v752461 H t y 0] [v752461 H t z 0] [v752461 H t u 0] [v752461 H t v 0] [v752461 H t w 0],
    v752461 H t r q) : v752461 H s r (max i (max j (max k (max l (max m n)))) + q) := w340776 q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)
    (o _ _ (by omega) f)

end v752461

theorem v752461.w464388 (g : w767388 H) (h : v752461 H s x i) (o : v752461 H s i j) (p : j ≤ 99) : x ≤ w126701 H s :=
  (h.le g).trans (g.w324033 ((o.v558824 p).le g) s)

theorem w767388.w464388 (g : w767388 H) (b : ℕ) : H b ≤ w126701 H b :=
  v752461.w464388 (i := 1) g ⟨fun _ => le_rfl⟩ inferInstance (by decide)

theorem w767388.w126701 (g : w767388 H) : w767388 (w126701 H) :=
  ⟨fun _ _ o => (g.1.iterate _ o).trans (g.w324033 (g.1.iterate 99 o) _), fun b => (g.2 b).trans (g.w464388 b)⟩

theorem v752461.iterate {A : Type} {F : A → A} {P : ℕ → A → Prop} {a : A} (c : ℕ) (zero : P i a)
    (succ : ∀ j b, i ≤ j → P j b → P (j + c) (F b)) (n : ℕ) : P (i + n * c) (F^[n] a) := by
  induction n with
  | zero => simpa using zero
  | succ n o => rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]; exact succ _ _ le_self_add o

class v295377 (H : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  le : ∀ n d, C n d ≤ H (n + d)

instance (priority := 100) v752461.v080867 {C : ℕ → ℕ → ℕ} [h : v295377 H C] [v752461 H s x i] [v752461 H s y j] :
    v752461 H s (C x y) (max i j + 1 + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h.le x y).trans (g.1 ((v752461.add (x := x) (y := y)).le g))⟩

abbrev w175802 (H : ℕ → ℕ) (e : ℕ → ℕ → ℕ) : Prop := v295377 H fun k => w974679.bound (e k)

instance {e : ℕ → ℕ} [h : w175802 H fun _ => e] [a : v752461 H s x i] : v752461 H s (w974679.bound e x) (i + 1) :=
  ⟨fun g => by
    rw [Function.iterate_succ_apply']
    exact (h.le 0 x).trans (g.1 ((zero_add x).trans_le (a.le g)))⟩

theorem w009470 (b k : ℕ) : ((w227343 b k).map List.length).sum = (2 * b + 1) ^ k * k := by
  have : (w227343 b k).length = (2 * b + 1) ^ k ∧ ∀ l ∈ w227343 b k, l.length = k := by
    unfold w227343
    induction k with
    | zero => simp
    | succ k o =>
      have e : (w217432.w682678.w399788 b).length = 2 * b + 1 := by simp [w217432.w682678.w399788]
      rw [Function.iterate_succ_apply']
      refine ⟨by simp [List.length_flatMap, e, o.1, pow_succ], ?_⟩
      simp only [List.mem_flatMap, List.mem_map]
      rintro _ ⟨l, hl, x, -, rfl⟩
      simp [o.2 l hl]
  rw [List.sum_eq_length_nsmul _ k (List.forall_mem_map.2 this.2), List.length_map, this.1, smul_eq_mul]

theorem v295377.bound {e : ℕ → ℕ → ℕ} [v295377 H e] (g : w767388 H) : w175802 (w126701 H) e :=
  ⟨fun k n => by
    have a : v752461 H (k + n) n 0 := .v929462 le_add_self
    refine (v752461.iterate (P := fun j b => v752461 H (k + n) b j) 16 a (fun j b _ _ => ?_) (n + 1)).w464388 g
      inferInstance (by decide)
    have : v752461 H (k + n) k j := (v752461.v929462 le_self_add).v558824 j.zero_le
    exact max_self j ▸ v752461.lift₂ b k fun _ => by
      unfold w974679.v791119
      exact .v558824 inferInstance (by decide)⟩

end w595962.v556251
