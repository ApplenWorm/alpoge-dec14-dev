import Mathlib

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace w399838.T
open Finset

class Sc where
  F : ℕ → ℕ
  mono : Monotone F
  le : ∀ R, ack 6 R ≤ F R
def w779882 [Sc] (k R : ℕ) : ℕ := Sc.F^[k] R
structure w632472 where
  p : ℕ → Prop
  mono : ∀ {R R'}, p R → R ≤ R' → p R'
class v686540 (α : Type*) where
  w943200 : α → w632472
def w943200 {α : Type*} [v686540 α] (x : α) : w632472 := v686540.w943200 x
def w632472.v873474 (S T : w632472) : w632472 := ⟨fun R => S.p R ∧ T.p R, fun h l => ⟨S.mono h.1 l, T.mono h.2 l⟩⟩
def w632472.top : w632472 := ⟨fun _ => True, fun _ _ => trivial⟩
def w632472.all {ι : Sort*} (T : ι → w632472) : w632472 := ⟨fun R => ∀ i, (T i).p R, fun h l i => (T i).mono (h i) l⟩
def w632472.v376620 (p : ℕ → Prop) : w632472 := ⟨fun R => ∃ R' ≤ R, p R', fun ⟨r, a, b⟩ l => ⟨r, a.trans l, b⟩⟩
class w231743 (S T : w632472) : Prop where
  le : ∀ R, S.p R → T.p R
class w694117 (a b : Bool) : Prop where
  eq : a = b
instance (a : Bool) : w694117 a a := ⟨rfl⟩
class Le (j k : ℕ) : Prop where
  le : j ≤ k
class w630910 (j : ℕ) : Prop
instance (priority := 10) (j : ℕ) : w630910 j := ⟨⟩
instance (i j : ℕ) [w630910 i] [w630910 j] : w630910 (Nat.add i j) := ⟨⟩
instance {j k : ℕ} [w630910 j] [w630910 k] [h : w694117 (Nat.ble j k) true] : Le j k := ⟨Nat.le_of_ble_eq_true h.eq⟩
class w508236 (j m : ℕ) : Prop where
  le : j ≤ m
class w830823 (j m : ℕ) (n : outParam ℕ) : Prop where
  le : j ≤ n * m
section
variable {i j k m n c d : ℕ}
instance [w630910 j] : w630910 (Nat.mul n j) := ⟨⟩
instance : w508236 j j := ⟨le_rfl⟩
instance [h : w694117 (Nat.ble j m) true] : w508236 j m := ⟨Nat.le_of_ble_eq_true h.eq⟩
instance [h : w508236 j m] : w508236 j (Nat.add m i) := ⟨h.le.trans (m.le_add_right i)⟩
instance [h : w508236 j m] : w508236 j (Nat.add i m) := ⟨h.le.trans (m.le_add_left i)⟩
instance [x : w830823 i m c] [y : w830823 j m d] : w830823 (Nat.add i j) m (Nat.add c d) := ⟨(Nat.add_le_add x.le y.le).trans (Nat.add_mul c d m).ge⟩
instance [x : w830823 j m c] : w830823 (Nat.mul n j) m (Nat.mul n c) := ⟨(Nat.mul_le_mul_left n x.le).trans (Nat.mul_assoc n c m).ge⟩
instance [h : w508236 j m] : w830823 j m 1 := ⟨h.le.trans (one_mul m).ge⟩
instance (priority := 10) [w630910 j] [x : w830823 j m c] [h : w694117 (Nat.ble c n) true] : Le j (Nat.mul n m) :=
  ⟨x.le.trans (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true h.eq))⟩
end
abbrev v836415 (h : ℕ) : ℕ := Nat.pow (Nat.pow 10 100) h
instance w231743.self {S : w632472} : w231743 S S := ⟨fun _ => id⟩
instance w231743.v206528 {S T U : w632472} [x : w231743 S T] : w231743 (S.v873474 U) T := ⟨fun R s => x.le R s.1⟩
instance w231743.snd {S T U : w632472} [x : w231743 S T] : w231743 (U.v873474 S) T := ⟨fun R s => x.le R s.2⟩
section
variable [Sc]
class w588642 (S T : w632472) (k : ℕ) : Prop where
  le : ∀ R, S.p R → T.p (w779882 k R)
class w488775 (S T : w632472) (k : outParam ℕ) : Prop where
  le : ∀ R, S.p R → T.p (w779882 k R)
inductive w213904 {β : Type*} (S : w632472) (k : ℕ) (F : β → w632472) (P : β → Prop) : Prop
  | intro (c : β) [b : w588642 S (F c) k] (h : P c)

variable {S T U V : w632472} {i j k a b R R' : ℕ} {α β : Type*}
theorem w317782 (i j R : ℕ) : w779882 (i + j) R = w779882 i (w779882 j R) := Function.iterate_add_apply _ _ _ _
theorem w214441 (k R : ℕ) : R ≤ w779882 k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le.trans (Sc.le n)) k R
theorem w894628 (h : j ≤ k) (h' : R ≤ R') : w779882 j R ≤ w779882 k R' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact (Sc.mono.iterate j h').trans (w317782 d j R' ▸ w214441 d _)
theorem w641148 (M : ℕ) : (M + 2) ^ (M + 2) ≤ w779882 1 M ∧ 250 ≤ w779882 1 M := by
  have h : _ < ack 6 M := (ack_ack_lt_ack_max_add_two 3 3 M).trans_le (ack_mono_left M (show max 3 3 + 2 ≤ 6 by decide))
  have e : 8 ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right two_pos (show 3 ≤ M + 3 by omega)
  have s : ∀ n, (n + 2) * (n + 2) + 1 ≤ 2 ^ (n + 3) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; nlinarith
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)] at h
  have u := Nat.pow_le_pow_right two_pos (s M)
  have v := Nat.pow_le_pow_right two_pos e
  have w := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M + 2)).le (M + 2)
  rw [← pow_mul] at w
  rw [pow_succ] at u
  exact ⟨le_trans (by omega) (Sc.le M), le_trans (by omega) (Sc.le M)⟩
theorem w488775.w822515 (h : ∀ R, T.p R → U.p R) [x : w488775 S T i] : w488775 S U i := ⟨fun R s => h _ (x.le R s)⟩
theorem w488775.up (h : ∀ R, T.p R → U.p ((R + 2) ^ (R + 2))) [x : w488775 S T i] : w488775 S U (Nat.add 1 i) :=
  ⟨fun R s => U.mono (h _ (x.le R s)) ((w641148 _).1.trans_eq (w317782 1 i R).symm)⟩
instance (priority := 50) w588642.v376620 [w694117 (Nat.ble k k) true] [x : w488775 S T j] [Le j k] : w588642 S T k := ⟨fun R s => T.mono (x.le R s) (w894628 Le.le le_rfl)⟩
instance (priority := 100) w488775.v570375 [x : w588642 U T i] [y : w488775 S U j] : w488775 S T (Nat.add i j) :=
  ⟨fun R s => T.mono (x.le _ (y.le R s)) (w317782 i j R).ge⟩
instance (priority := 2000) w488775.self [x : w231743 S T] : w488775 S T 0 := ⟨x.le⟩
instance w488775.top : w488775 S .top 0 := ⟨fun _ _ => trivial⟩
instance w488775.v873474 [x : w488775 S T i] [y : w488775 S U j] : w488775 S (T.v873474 U) (Nat.add i j) :=
  ⟨fun R s => ⟨T.mono (x.le R s) (w894628 (i.le_add_right j) le_rfl), U.mono (y.le R s) (w894628 (j.le_add_left i) le_rfl)⟩⟩
theorem w488775.w285731 (h : ∀ R, T.p R → U.p R → V.p ((R + 2) ^ (R + 2))) [w488775 S T i] [w488775 S U j] : w488775 S V (Nat.add 1 (Nat.add i j)) :=
  .up (T := T.v873474 U) fun R s => h R s.1 s.2
theorem w588642.mono (x : w588642 S T j) (h : j ≤ k) : w588642 S T k := ⟨fun R s => T.mono (x.le R s) (w894628 h le_rfl)⟩
instance (priority := 40) w588642.v910903 [w694117 (Nat.ble a a) true] [x : w488775 S T j] [Le j (Nat.mul a k)] : w588642 S T (Nat.mul a k) :=
  w588642.mono ⟨x.le⟩ Le.le
class Ext (S U T V : w632472) : Prop where
  w236842 : ∀ {i}, w488775 S U i → w488775 T V i
instance : Ext S U S U := ⟨id⟩
instance {W : w632472} [e : Ext S U T V] : Ext S U (W.v873474 T) (W.v873474 V) := ⟨fun x => ⟨fun R s => ⟨W.mono s.1 (w214441 _ R), (e.w236842 x).le R s.2⟩⟩⟩

namespace w213904
variable {F : β → w632472} {P Q : β → Prop}
theorem ex (h : w213904 S k F P) : ∃ c, w588642 S (F c) k ∧ P c := by obtain ⟨c, h⟩ := h; exact ⟨c, inferInstance, h⟩
theorem w570199 (h : w213904 S k F P) : ∃ c, P c := h.ex.imp fun _ => And.right
theorem elim {q : Prop} (h : w213904 S k F P) (f : ∀ c, P c → [w588642 S (F c) k] → q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem v817128 (h : w213904 T i F P) (f : ∀ c, P c → Q c) [w488775 S T j] [Le (Nat.add i j) k] : w213904 S k F Q := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := w588642.mono ⟨(w488775.v570375 (U := T) (i := i)).le⟩ Le.le) (f c h)
theorem up (h : w213904 S j F P) [Le j k] : w213904 S k F P := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := w588642.mono (j := j) inferInstance Le.le) h
theorem lift (h : w213904 V j F P) (x : w488775 S U i) [e : Ext S U T V] [Le (Nat.add j i) k] : w213904 T k F P := have := e.w236842 x; h.v817128 fun _ h => h
theorem imp' (h : w213904 S k F P) (f : ∀ c, P c → [w588642 S (F c) k] → Q c) : w213904 S k F Q := by obtain ⟨c, h⟩ := h; exact ⟨c, f c h⟩
def choose (h : w213904 S k F P) : β := h.ex.choose
theorem v346426 (h : w213904 S k F P) : P h.choose := h.ex.choose_spec.2
instance (h : w213904 T i F P) : w588642 T (F h.choose) i := h.ex.choose_spec.1
theorem v376620 (o : ∃ c, P c) (h : ∀ R, S.p R → ∃ c, (F c).p (w779882 k R) ∧ P c) : w213904 S k F P := by
  classical
  by_cases e : ∃ R, S.p R
  · obtain ⟨c, b, h⟩ := h _ (Nat.find_spec e)
    exact .intro c (b := ⟨fun R s => (F c).mono b (w894628 le_rfl (Nat.find_min' e s))⟩) h
  · exact o.elim fun c h => .intro c (b := ⟨fun R s => (e ⟨R, s⟩).elim⟩) h
theorem v651521 (h : w213904 S k F P) (s : S.p R) : ∃ c, (F c).p (w779882 k R) ∧ P c := h.ex.imp fun _ h => ⟨h.1.le R s, h.2⟩
end w213904
end

variable {S T U V : w632472} {i j k a b R R' : ℕ} {α β : Type*}
instance : v686540 ℕ := ⟨fun a => ⟨(a ≤ ·), le_trans⟩⟩
instance : v686540 ℤ := ⟨fun a => w943200 a.natAbs⟩
instance : v686540 ℚ := ⟨fun a => (w943200 a.num).v873474 (w943200 a.den)⟩
instance : v686540 ℝ := ⟨fun x => ⟨fun R => |x| ≤ R, fun h l => h.trans (Nat.cast_le.2 l)⟩⟩
instance (n : ℕ) : v686540 (Fin n) := ⟨fun _ => .top⟩
instance [v686540 β] : v686540 (α → β) := ⟨fun f => .all fun i => w943200 (f i)⟩
instance {α' : Type*} [v686540 β] : v686540 (Matrix α α' β) := ⟨fun f => .all fun i => .all fun j => w943200 (f i j)⟩
instance [v686540 α] [v686540 β] : v686540 (α × β) := ⟨fun x => (w943200 x.1).v873474 (w943200 x.2)⟩
instance [v686540 α] : v686540 (Finset α) := ⟨fun s => (w943200 s.card).v873474 (.all fun x : s => w943200 x.1)⟩
def w856118 (x : ℝ) : w632472 := w943200 x⁻¹
theorem w857491 (R : ℕ) : R + R ≤ (R + 2) ^ (R + 2) ∧ R * R ≤ (R + 2) ^ (R + 2) ∧ R + 1 ≤ (R + 2) ^ (R + 2) := by
  have := Nat.pow_le_pow_right (show 0 < R + 2 by omega) (show 2 ≤ R + 2 by omega)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem w596892 (h : a ≤ R + 2) (h' : b ≤ R) : a ^ b ≤ (R + 2) ^ (R + 2) :=
  (Nat.pow_le_pow_left h b).trans (Nat.pow_le_pow_right (by omega) (by omega))
def w889322 (s : Finset α) (f : α → ℕ) : w632472 := (w943200 s.card).v873474 (.all fun x : s => w943200 (f x))
variable [Sc]
namespace w488775
instance (priority := 1500) v458496 [h : w694117 (Nat.ble a (Nat.pow 2 250)) true] : w488775 S (w943200 a) 2 := ⟨fun R _ => show a ≤ _ from
  ((Nat.le_of_ble_eq_true h.eq).trans (w596892 (a := 2) (by omega) (w641148 R).2)).trans ((w641148 _).1.trans_eq (w317782 1 1 R).symm)⟩
section
variable [w488775 S (w943200 a) i]
instance v639272 : w488775 S (w943200 a.succ) (Nat.add 1 i) := up (T := w943200 a) fun R h => (Nat.succ_le_succ h).trans (w857491 R).2.2
instance v121055 : w488775 S (w943200 (a - b)) i := w822515 (T := w943200 a) fun _ h => (Nat.sub_le a b).trans h
instance v964276 : w488775 S (w943200 (a / b)) i := w822515 (T := w943200 a) fun _ h => (Nat.div_le_self a b).trans h
instance v236714 : w488775 S (w943200 a.factorial) (Nat.add 1 i) := up (T := w943200 a) fun _ h => (Nat.factorial_le_pow a).trans (w596892 (le_add_right h) h)
instance w943602 : w488775 S (w943200 (a.choose b)) (Nat.add 1 i) := up (T := w943200 a) fun _ h => (Nat.choose_le_two_pow a b).trans (w596892 (by omega) h)
instance v498858 : w488775 S (w943200 (range a)) i := w822515 (T := w943200 a) fun _ h => ⟨(card_range a).trans_le h, fun x => (mem_range.1 x.2).le.trans h⟩
instance w162210 : w488775 S (w943200 (Fintype.card (Fin a))) i := w822515 (T := w943200 a) fun _ h => (Fintype.card_fin a).trans_le h
instance v930430 : w488775 S (w943200 (a : ℤ)) i := w822515 (T := w943200 a) fun _ h => h
instance v708981 : w488775 S (w943200 (a : ℝ)) i := w822515 (T := w943200 a) fun _ h => (Nat.abs_cast a).trans_le (Nat.cast_le.2 h)
instance w072722 [a.AtLeastTwo] : w488775 S (w943200 (no_index (OfNat.ofNat a : ℝ))) i := v708981
variable [w488775 S (w943200 b) j]
instance add : w488775 S (w943200 (a + b)) (Nat.add 1 (Nat.add i j)) := w285731 (T := w943200 a) (U := w943200 b) fun R h h' => (Nat.add_le_add h h').trans (w857491 R).1
instance mul : w488775 S (w943200 (a * b)) (Nat.add 1 (Nat.add i j)) := w285731 (T := w943200 a) (U := w943200 b) fun R h h' => (Nat.mul_le_mul h h').trans (w857491 R).2.1
instance pow : w488775 S (w943200 (a ^ b)) (Nat.add 1 (Nat.add i j)) := w285731 (T := w943200 a) (U := w943200 b) fun _ h => w596892 (le_add_right h)
instance w382937 : w488775 S (w943200 (max a b)) (Nat.add i j) := w822515 (T := (w943200 a).v873474 (w943200 b)) fun _ h => max_le h.1 h.2
instance v480012 : w488775 S (w943200 (a.lcm b)) (Nat.add 1 (Nat.add i j)) := v964276
instance v947633 {c : Prop} [Decidable c] : w488775 S (w943200 (if c then a else b)) (Nat.add i j) :=
  w822515 (T := (w943200 a).v873474 (w943200 b)) fun _ h => by split_ifs; exacts [h.1, h.2]
end
instance w715703 {z : ℤ} [x : w488775 S (w943200 z) i] : w488775 S (w943200 z.natAbs) i := x
instance w937949 {z : ℤ} [w488775 S (w943200 z) i] : w488775 S (w943200 z.toNat) i := w822515 (T := w943200 z) fun R (h : z.natAbs ≤ R) => show z.toNat ≤ R by omega
instance w460357 {z : ℤ} [w488775 S (w943200 z) i] : w488775 S (w943200 (-z)) i := w822515 (T := w943200 z) fun _ h => z.natAbs_neg.trans_le h
instance w544969 {z : ℤ} [w488775 S (w943200 z) i] : w488775 S (w943200 |z|) i := w822515 (T := w943200 z) fun _ h => z.natAbs_abs.trans_le h
instance w647501 {z w : ℤ} [w488775 S (w943200 (z.natAbs + w.natAbs)) i] : w488775 S (w943200 (z + w)) i :=
  w822515 (T := w943200 (z.natAbs + w.natAbs)) fun _ h => (z.natAbs_add_le w).trans h
instance w029762 {z w : ℤ} [w488775 S (w943200 (z.natAbs * w.natAbs)) i] : w488775 S (w943200 (z * w)) i :=
  w822515 (T := w943200 (z.natAbs * w.natAbs)) fun _ h => (z.natAbs_mul w).trans_le h
instance v802288 {z : ℤ} [w488775 S (w943200 (z.natAbs ^ a)) i] : w488775 S (w943200 (z ^ a)) i := w822515 (T := w943200 (z.natAbs ^ a)) fun _ h => (z.natAbs_pow a).trans_le h
instance det {M : Matrix (Fin a) (Fin a) ℤ} [w488775 S (w943200 a) i] [w488775 S (w943200 M) j] : w488775 S (w943200 M.det) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  have : w488775 S ⟨fun R => M.det.natAbs ≤ R * R, fun h l => h.trans (Nat.mul_le_mul l l)⟩ (Nat.add 1 (Nat.add i j)) :=
    w285731 (T := w943200 a) (U := w943200 M) fun R h h' => by
      have := Matrix.det_le (A := M) (abv := .abs) (x := R) fun x y => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h' x y))
      rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
      exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul ((Nat.factorial_le_pow a).trans (w596892 (le_add_right h) h))
        (w596892 (a := R) (by omega) h))
  up (x := this) fun R h => le_trans h (w857491 R).2.1
instance den {q : ℚ} [w488775 S (w943200 q) i] : w488775 S (w943200 q.den) i := w822515 (T := w943200 q) fun _ h => h.2
instance v952775 {q : ℚ} [w488775 S (w943200 q) i] : w488775 S (w943200 q.num) i := w822515 (T := w943200 q) fun _ h => h.1
instance card [v686540 α] {s : Finset α} [w488775 S (w943200 s) i] : w488775 S (w943200 s.card) i := w822515 (T := w943200 s) fun _ h => h.1
instance (priority := 60) v987712 [v686540 β] {f : α → β} {x : α} [w488775 S (w943200 f) i] : w488775 S (w943200 (f x)) i := w822515 (T := w943200 f) fun _ h => h x
instance (priority := 60) w248783 {α' : Type*} [v686540 β] {f : Matrix α α' β} {x y} [w488775 S (w943200 f) i] : w488775 S (w943200 (f x y)) i :=
  w822515 (T := w943200 f) fun _ h => h x y
instance v908891 [v686540 α] [v686540 β] {x : α} {y : β} [w488775 S (w943200 x) i] [w488775 S (w943200 y) j] : w488775 S (w943200 (x, y)) (Nat.add i j) := w488775.v873474
instance v206528 [v686540 α] [v686540 β] {x : α × β} [w488775 S (w943200 x) i] : w488775 S (w943200 x.1) i := w822515 (T := w943200 x) fun _ h => h.1
instance snd [v686540 α] [v686540 β] {x : α × β} [w488775 S (w943200 x) i] : w488775 S (w943200 x.2) i := w822515 (T := w943200 x) fun _ h => h.2
variable {s : Finset α} {f : α → ℕ}
instance w002935 [v686540 α] [x : w488775 S (w943200 s) i] [y : ∀ z, w488775 (S.v873474 (w943200 z)) (w943200 (f z)) j] : w488775 S (w889322 s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(x.le R h).1.trans (w894628 (i.le_add_left j) le_rfl), fun z => ((y z).le _ ⟨S.mono h (w214441 i R), (x.le R h).2 z⟩).trans (w317782 j i R).ge⟩⟩
instance w650965 [Fintype α] [x : w488775 S (w943200 (Fintype.card α)) i] [y : ∀ z, w488775 S (w943200 (f z)) j] : w488775 S (w889322 s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(card_le_univ s).trans ((x.le R h).trans (w894628 (i.le_add_left j) le_rfl)), fun z => ((y z).le R h).trans
    (w894628 (j.le_add_right i) le_rfl)⟩⟩
section
variable [w488775 S (w889322 s f) i]
instance v078602 : w488775 S (w943200 (∑ x ∈ s, f x)) (Nat.add 1 i) := up (T := w889322 s f) fun R h =>
  (sum_le_card_nsmul s f R fun x m => h.2 ⟨x, m⟩).trans ((Nat.mul_le_mul_right R h.1).trans (w857491 R).2.1)
instance v227210 : w488775 S (w943200 (∏ x ∈ s, f x)) (Nat.add 1 i) := up (T := w889322 s f) fun R h =>
  (prod_le_pow_card s f R fun x m => h.2 ⟨x, m⟩).trans (w596892 (by omega) h.1)
omit [w488775 S (w889322 s f) i] in
instance w413046 {g : α → ℤ} [w488775 S (w943200 (∑ x ∈ s, (g x).natAbs)) j] : w488775 S (w943200 (∑ x ∈ s, g x)) j :=
  w822515 (T := w943200 (∑ x ∈ s, (g x).natAbs)) fun _ h => (Int.natAbs_sum_le s g).trans h
instance v479243 : w488775 S (w943200 (s.sup f)) i := w822515 (T := w889322 s f) fun _ h => Finset.sup_le fun x m => h.2 ⟨x, m⟩
end
variable {x y : ℝ}
instance w575353 : w488775 S (w943200 (0 : ℝ)) 0 := ⟨fun R _ => abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance v385814 : w488775 S (w943200 (1 : ℝ)) 2 := Nat.cast_one (R := ℝ) ▸ v708981
instance w569985 [h : w488775 S (w856118 x) i] : w488775 S (w943200 x⁻¹) i := h
instance v642264 : w488775 S (w856118 (a : ℝ)) 2 := w822515 (T := w943200 (1 : ℝ)) fun _ h => le_trans (by
  rw [abs_one, abs_inv, Nat.abs_cast]; exact Nat.cast_inv_le_one a) h
instance w446746 [a.AtLeastTwo] : w488775 S (w856118 (no_index (OfNat.ofNat a))) 2 := v642264
instance v596482 : w488775 S (w856118 1) 2 := Nat.cast_one (R := ℝ) ▸ v642264
section
variable [h : w488775 S (w943200 x) i]
instance w978337 : w488775 S (w856118 x⁻¹) i := (congrArg (w488775 S · i) (congrArg w943200 (inv_inv x))).mpr h
instance w116279 : w488775 S (w943200 (-x)) i := w822515 (T := w943200 x) fun _ h => (abs_neg x).trans_le h
instance w939397 : w488775 S (w943200 |x|) i := w822515 (T := w943200 x) fun _ h => (abs_abs x).trans_le h
instance v365686 : w488775 S (w943200 ⌈x⌉₊) i := w822515 (T := w943200 x) fun _ h => Nat.ceil_le.2 ((le_abs_self x).trans h)
instance v089797 : w488775 S (w943200 ⌊x⌋₊) i := w822515 (T := w943200 ⌈x⌉₊) fun _ h => (Nat.floor_le_ceil x).trans h
instance v129402 [w488775 S (w943200 b) j] : w488775 S (w943200 (x ^ b)) (Nat.add 1 (Nat.add i j)) := w285731 (T := w943200 x) (U := w943200 b) fun R h h' =>
  (abs_pow x b).trans_le ((pow_le_pow_left₀ (abs_nonneg x) h b).trans (by exact_mod_cast w596892 (by omega) h'))
instance exp : w488775 S (w943200 (Real.exp x)) (Nat.add 1 i) := up (T := w943200 x) fun R h => (Real.abs_exp x).trans_le
  ((Real.exp_le_exp.2 ((le_abs_self x).trans h)).trans (by
    rw [← Real.exp_one_pow]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) R).trans ?_
    obtain rfl | r := R.eq_zero_or_pos
    · norm_num
    · exact_mod_cast w596892 (by omega) le_rfl))
instance w579852 : w488775 S (w856118 (Real.exp x)) (Nat.add 1 i) := (congrArg (w488775 S · _) (congrArg w943200 (Real.exp_neg x))).mp exp
variable [w488775 S (w943200 y) j]
instance w492924 : w488775 S (w943200 (x + y)) (Nat.add 1 (Nat.add i j)) := w285731 (T := w943200 x) (U := w943200 y) fun R h h' =>
  (abs_add_le x y).trans ((add_le_add h h').trans (by exact_mod_cast (w857491 R).1))
instance w353355 : w488775 S (w943200 (x * y)) (Nat.add 1 (Nat.add i j)) := w285731 (T := w943200 x) (U := w943200 y) fun R h h' =>
  (abs_mul x y).trans_le ((mul_le_mul h h' (abs_nonneg y) R.cast_nonneg).trans (by exact_mod_cast (w857491 R).2.1))
instance w742268 : w488775 S (w943200 (x - y)) (Nat.add 1 (Nat.add i j)) := (sub_eq_add_neg x y).symm ▸ w492924
instance w994316 : w488775 S (w943200 (max x y)) (Nat.add i j) := w822515 (T := (w943200 x).v873474 (w943200 y)) fun _ h => (max_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
instance w634968 : w488775 S (w943200 (min x y)) (Nat.add i j) := w822515 (T := (w943200 x).v873474 (w943200 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end
instance w878372 [w488775 S (w943200 x) i] [w488775 S (w856118 y) j] : w488775 S (w943200 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ w353355
variable [w488775 S (w856118 x) i]
instance w320867 [w488775 S (w943200 b) j] : w488775 S (w856118 (x ^ b)) (Nat.add 1 (Nat.add i j)) := (congrArg (w488775 S · _) (congrArg w943200 (inv_pow x b))).mp v129402
instance v922937 [w488775 S (w856118 y) j] : w488775 S (w856118 (x * y)) (Nat.add 1 (Nat.add i j)) := (congrArg (w488775 S · _) (congrArg w943200 (mul_inv x y))).mpr w353355
instance w107959 [w488775 S (w943200 y) j] : w488775 S (w856118 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ v922937
instance w585385 [w488775 S (w856118 y) j] : w488775 S (w856118 (min x y)) (Nat.add i j) :=
  w822515 (T := (w856118 x).v873474 (w856118 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end w488775

example (f : ℕ → ℕ) [∀ d, w588642 (w943200 d) (w943200 (f d)) (v836415 3)] (x : ℝ) [w588642 (w943200 a) (w856118 x) (v836415 2)] :
    w588642 ((w943200 a).v873474 (w943200 b)) (w943200 (∑ d ∈ range (a + 1), f d * b.factorial + ⌈2 * (a : ℝ) ^ 3 / x + 1⌉₊)) (v836415 4) := inferInstance
theorem w229042 {P Q : ℕ → Prop} (x : w213904 S i w943200 fun c => ∀ d ≥ c, P d) (y : w213904 S j w943200 fun c => ∀ d ≥ c, Q d) :
    w213904 S (Nat.mul 50 (Nat.add (v836415 1) (Nat.add i j))) w943200 fun c => ∀ d ≥ c, P d ∧ Q d := by
  obtain ⟨c, x⟩ := x
  obtain ⟨c', y⟩ := y
  exact ⟨c + c', fun d h => ⟨x d (by omega), y d (by omega)⟩⟩
example {P : ℕ → Prop} (x : w213904 S i w943200 fun c => ∀ d ≥ c, P d) : w213904 S (Nat.mul 2500 (Nat.add (v836415 2) i)) w943200 fun c => ∀ d ≥ c, P d :=
  (w229042 x x).v817128 fun _ h d e => (h d e).1
theorem w588642.w309973 (h : a ≤ b) : w588642 (w943200 b) (w943200 a) 0 := ⟨fun _ e => h.trans e⟩
example {P : ℕ → Prop} (x : w213904 S (v836415 3) w943200 fun c => ∀ d ≥ c, P d) : w213904 S (v836415 4) w943200 fun c => ∀ d ≥ c, P d ∧ P d ∧ P d :=
  .up (by have y := x; exact w229042 x (w229042 y x))

end w399838.T
