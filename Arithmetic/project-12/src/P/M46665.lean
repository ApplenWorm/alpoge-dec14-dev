import P.M53959
import P.M66118
import P.M67170

namespace w439130.w559789.w451509
open w387988

theorem w336451 (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => rfl
  | succ k h => exact (ack_succ_right_le_ack_succ_left m _).trans ((h _).trans_eq (by congr 1; omega))

theorem w080053 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (b + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m h

theorem w580046 {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ x) (hy : ack 4 (x + 3) ≤ y) :
    a + b ≤ y ∧ a * b ≤ y ∧ a ^ b ≤ y := by
  have p : ∀ y, 2 * 2 ^ y ≤ ack 3 y := fun y => by
    have := Nat.one_le_two_pow (n := y); rw [ack_three, pow_add]; omega
  have q : ∀ y z, y ≤ z → 2 ^ y ≤ ack 3 z := fun y z h => by
    have := p y; have : ack 3 y ≤ ack 3 z := ack_mono_right 3 h; omega
  have l : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have h1 : x + x ≤ ack 3 x := by have := p x; omega
  have h2 : x * x ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul l l).trans (pow_add 2 x x ▸ q _ _ h1)
  have h3 : a ^ b ≤ ack 3 (ack 3 (ack 3 x)) := (Nat.pow_le_pow_left (ha.trans l) b).trans
    (pow_mul 2 x b ▸ q _ _ ((Nat.mul_le_mul_left x hb).trans h2))
  have h4 : ack 3 (ack 3 (ack 3 x)) ≤ y := (w080053 3 3 x).trans hy
  have := lt_ack_right 3 (ack 3 x); have := lt_ack_right 3 (ack 3 (ack 3 x)); have := Nat.mul_le_mul ha hb
  omega

theorem w710386 {a b x : ℕ} (m : ℕ) (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ ack (m + 7) x ∧ a * b ≤ ack (m + 7) x ∧ a ^ b ≤ ack (m + 7) x :=
  w580046 ha hb ((w336451 4 x 3).trans (ack_mono_left x (by omega)))

theorem w793718 (b : ℕ) : (b + 2) ^ (b + 2) ≤ (ack 4)^[5] b := by
  refine (w580046 le_rfl le_rfl (ack_mono_right 4 (?_ : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 b)))))).2.2
  have := add_lt_ack 4 b; have := lt_ack_right 4 (ack 4 b); have := lt_ack_right 4 (ack 4 (ack 4 b))
  have := lt_ack_right 4 (ack 4 (ack 4 (ack 4 b)))
  omega

structure Le (m j x a : ℕ) : Prop where
  le : a ≤ (ack (m + 7))^[j] x

variable {m i j x a b : ℕ}
theorem Le.v791119 {c : ℕ} (h : c ≤ ack (m + 7) ((ack (m + 7))^[j] x)) : Le m (j + 1) x c :=
  ⟨by rwa [Function.iterate_succ_apply']⟩
theorem Le.add (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a + b) := .v791119 (w710386 m ha.le hb.le).1
theorem Le.mul (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a * b) := .v791119 (w710386 m ha.le hb.le).2.1
theorem Le.pow (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a ^ b) := .v791119 (w710386 m ha.le hb.le).2.2
theorem Le.v350253 {k : ℕ} (h : b ≤ ack k a) (hk : k ≤ m + 7) (ha : Le m j x a) : Le m (j + 1) x b :=
  .v791119 (h.trans (ack_le_ack hk ha.le))
theorem Le.mono (ha : Le m i x a) (h : i ≤ j) : Le m j x a := by
  induction h with
  | refl => exact ha
  | step _ k => exact .v791119 (k.le.trans (lt_ack_right _ _).le)
theorem Le.v929462 (h : a ≤ x) : Le m j x a := Le.mono (i := 0) ⟨h⟩ j.zero_le
theorem Le.max (ha : Le m j x a) (hb : Le m j x b) : Le m j x (max a b) := ⟨max_le ha.le hb.le⟩

macro "w842031" : tactic => `(tactic| repeat' first
  | exact Le.mono (by with_reducible assumption) (by omega)
  | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.v929462 (by omega))

theorem v160903 {e H n : ℕ} (hx : 4 ≤ x) (he : Le 0 j x e) (hH : Le 0 j x H) (hn : Le 0 j x n) :
    (Le 0 (j + 30) x (w394946 e) ∧ Le 0 (j + 30) x (w580644 e H + H) ∧ Le 0 (j + 30) x (e * (n + 1))) ∧
    Le 0 (j + 30) x (w293370 e H n) ∧ Le 0 (j + 30) x (w717333 e H n) ∧
    Le 0 (j + 30) x (w630223 e H) ∧ Le 0 (j + 30) x (w124985 e H) := by
  have a : Le 0 (j + 4) x (w948698 e H) := by unfold w948698; w842031
  have b : Le 0 (j + 18) x (w664298 e H) := by
    unfold w664298; rw [w948698.eq_1 (2 * e + 1)]; unfold w068272 w863184 w599519; w842031
  have c : Le 0 (j + 5) x (w813098 e H) := by unfold w813098; w842031
  have d : Le 0 (j + 12) x (w423874 e H) := by unfold w423874; w842031
  unfold w394946 w580644 w036827 w293370 w717333 w630223 w124985
    w558655 w859182 w429007 w418842
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> w842031

theorem w205574 (hx : 4 ≤ x) (k : ℕ) : ∀ j e H n, Le 0 j x e → Le 0 j x H → Le 0 j x n →
    Le 0 (j + 32 * k + 30) x (w378798 k (e, H, n)) ∧ Le 0 (j + 32 * k + 30) x (w199487 k (e, H, n)) := by
  induction k with
  | zero => exact fun j e H n he hH hn => have s := (v160903 hx he hH hn).2; ⟨s.1, s.2.1⟩
  | succ k ih =>
    intro j e H n he hH hn
    obtain ⟨⟨s1, s2, w624511⟩, w886459, w407511, -⟩ := v160903 hx he hH hn
    have w215507 : Le 0 (j + 30) x (w580644 e H) := ⟨(Nat.le_add_right _ _).trans s2.le⟩
    obtain ⟨t1, t2⟩ := ih _ _ _ _ s1 w215507 w624511
    refine ⟨(w886459.mono (by omega)).max (t1.mono (by omega)), (w407511.mono (by omega)).max ?_⟩
    exact ((t2.add ((v160903 hx s1 w215507 w624511).2.2.2.1.mono (by omega))).add
      ((v160903 hx s1 s2 w624511).2.2.2.2.mono (by omega))).mono (by omega)

theorem w014367 {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (hx : 84 ≤ x) : Le 5 19 x (bound x ((x + 3) ^ 3) G (w452801 w365714 w602439 K)) ∧
      Le 5 19 x (2 * v258725 ((x + 3) ^ 3) + 2) := by
  have hn : Le 5 2 x ((x + 3) ^ 3) := by w842031
  generalize (x + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (v258725 n) := by unfold v258725; w842031
  have h2 : Le 5 4 x (w354734 n) := by unfold w354734; w842031
  have h3 : Le 5 6 x (G (w354734 n ^ 4)) := .v350253 (hG _) le_rfl (by w842031)
  have h4 : Le 5 7 x (w123713 n + 1) := by unfold w123713; w842031
  have h5 : Le 5 7 x (2 * v258725 n) := by w842031
  have w911673 : Le 5 4 x (6 * n ^ 2) := by w842031
  have h7 : Le 5 16 x ((Finset.range (6 * n ^ 2 + 1)).sup fun d =>
      w452801 w365714 w602439 K d (w123713 n) (2 * v258725 n)) := ⟨Finset.sup_le fun d hd => by
    have hd : Le 5 4 x d := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans w911673.le⟩
    have hy : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := w205574 (Le.v929462 (m := 5) (j := 7) (show 4 ≤ x by omega)).le d 0 _ _ _
      ⟨(hd.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = y at hy a b
    have a : Le 5 9 x (w365714 d (w123713 n) (2 * v258725 n)) := .v350253 (a.le.trans (w080053 _ _ _)) (by omega) (by w842031)
    have b : Le 5 9 x (w602439 d (w123713 n) (2 * v258725 n)) := .v350253 (b.le.trans (w080053 _ _ _)) (by omega) (by w842031)
    have c : Le 5 13 x (K (w365714 d (w123713 n) (2 * v258725 n))) := .v350253 (hK _) (by omega) (by w842031)
    refine Le.le ?_
    unfold w452801; w842031⟩
  unfold bound w771071
  constructor <;> w842031

theorem w460608 {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (he : x = ack 12 8) {R k : ℕ} (hR : R ≠ 0) (hk : k ≤ 2 * v258725 ((x + 3) ^ 3) + 2) :
    bound x ((x + 3) ^ 3) G (w452801 w365714 w602439 K) * R ^ k ≤ (2 * R) ^ ack 13 28 := by
  subst he
  have hx : 84 ≤ ack 12 8 := le_trans (by norm_num) (w710386 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := w014367 hG hK hx
  have c : (ack (5 + 7))^[19] (ack 12 8) ≤ ack 13 28 :=
    (Function.iterate_succ_apply (ack 12) 19 8).ge.trans (w080053 12 20 8)
  rw [mul_pow]
  exact Nat.mul_le_mul ((a.trans c).trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) (hk.trans (b.trans c)))

end w439130.w559789.w451509
