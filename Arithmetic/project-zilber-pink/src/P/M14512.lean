import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w399838.N

def v858917 (F : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := F^[k]
variable {F G : ℕ → ℕ} {i j k R R' a b : ℕ} {x y : ℝ}
theorem w641148 (b : ℕ) : 2 ^ 2 ^ (b + 5) ≤ ack 6 b := by
  have h : ∀ n, 2 ^ n ≤ ack 3 n := fun n => by rw [ack_three, pow_add]; have := Nat.one_le_two_pow (n := n); omega
  calc 2 ^ 2 ^ (b + 5) ≤ ack 3 (ack 3 (ack 4 b)) := (h _).trans (ack_mono_right 3 ((h _).trans (ack_mono_right 3 (by
        have := add_add_one_le_ack 4 b; omega))))
    _ = ack 4 (b + 1 + 1) := by rw [ack_succ_succ 3, ack_succ_succ 3]
    _ ≤ _ := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem v791119 (b : ℕ) : (b + 3) ^ (b + 3) ≤ 2 ^ 2 ^ (b + 5) := by
  have h : (b + 3) * (b + 3) ≤ 2 ^ (b + 5) := by
    induction b with
    | zero => simp
    | succ b h => rw [show b + 1 + 5 = b + 5 + 1 from rfl, pow_succ]; nlinarith
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos h))
class Sc (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ b, 2 ^ 2 ^ (b + 5) ≤ F b
class w736679 (F : ℕ → ℕ) : Prop where le : ∀ b, ack 6 b ≤ F b
variable [γ : Sc F]
omit γ in
theorem w545652 (k R : ℕ) : v858917 F (k + 1) R = F (v858917 F k R) := Function.iterate_succ_apply' _ _ _
omit γ in
theorem w317782 (j i R : ℕ) : v858917 F (i + j) R = v858917 F j (v858917 F i R) := by rw [add_comm]; exact Function.iterate_add_apply _ _ _ _
theorem w894628 (k : ℕ) (h : R ≤ R') : v858917 F k R ≤ v858917 F k R' := γ.mono.iterate k h
theorem w214441 (k R : ℕ) : R ≤ v858917 F k R := Function.id_le_iterate_of_id_le (fun n =>
  (le_self_add.trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le).trans (γ.le n)) k R
class w646213 (α : Type) where w894435 : α → ℝ
instance : w646213 ℕ := ⟨(↑)⟩
instance : w646213 ℝ := ⟨abs⟩
instance : w646213 ℤ := ⟨fun z => z.natAbs⟩
instance : w646213 ℚ := ⟨fun q => (max q.num.natAbs q.den : ℕ)⟩
variable {α : Type} [w646213 α] {c : α} {P Q : α → Prop}
class w536022 (G : semiOutParam (ℕ → ℕ)) (R : semiOutParam ℕ) (c : α) : Prop where le : w646213.w894435 c ≤ G R
class w901829 (F : ℕ → ℕ) (k R : ℕ) (c : α) : Prop where le : w646213.w894435 c ≤ v858917 F k R
class w508236 (j k : ℕ) (i : outParam ℕ) : Prop where eq : k = i + j
class w161820 (b : Bool) : Prop where eq : b = true
instance : w161820 (no_index true) := ⟨rfl⟩
class w231743 (R c : ℕ) : Prop where le : c ≤ R
inductive w209639 (G : ℕ → ℕ) (R : ℕ) (P : α → Prop) : Prop
  | intro (c : α) [n : w536022 G R c] (h : P c) : w209639 G R P
instance : w508236 j (no_index (i + j)) i := ⟨rfl⟩
instance [h : w231743 b a] : w231743 (R + b) a := ⟨h.le.trans le_add_self⟩
instance [h : w231743 b a] : w231743 (b + R) a := ⟨h.le.trans le_self_add⟩
instance : w231743 a a := ⟨le_rfl⟩
theorem w901829.v284890 (h : w901829 F k R a) : a ≤ v858917 F k R := Nat.cast_le.1 h.le
theorem w901829.v376620 (h : a ≤ v858917 F k R) : w901829 F k R a := ⟨Nat.cast_le.2 h⟩
theorem w901829.up (h : w646213.w894435 c ≤ ((v858917 F k R : ℝ) + 3) ^ (v858917 F k R + 3)) : w901829 F (k + 1) R c := ⟨h.trans (by
  rw [w545652]; exact_mod_cast (v791119 _).trans (γ.le _))⟩
theorem w901829.w285731 (h : w646213.w894435 c ≤ ((v858917 F k R : ℝ) + 3) ^ 2) : w901829 F (k + 1) R c :=
  .up (h.trans (pow_le_pow_right₀ (by linarith [(v858917 F k R).cast_nonneg (α := ℝ)]) (by omega)))
set_option synthInstance.checkSynthOrder false in
instance [w161820 (Nat.ble k k)] [h : w901829 F k R c] : w536022 (v858917 F k) R c := ⟨h.le⟩
instance (priority := 9) w901829.w533252 [h : w536022 id R' c] [h' : w901829 F k R R'] : w901829 F k R c := ⟨h.le.trans h'.le⟩
instance (priority := 10) w901829.v570375 [h : w536022 (v858917 F j) R' c] [e : w508236 j k i] [h' : w901829 F i R R'] : w901829 F k R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [e.eq, w317782]; exact w894628 j h'.v284890))⟩
instance (priority := 11) w901829.w809962 [h : w536022 F R' c] [h' : w901829 F k R R'] : w901829 F (k + 1) R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [w545652]; exact γ.mono h'.v284890))⟩
instance (priority := 20) [h : w231743 R a] : w901829 F k R a := .v376620 (h.le.trans (w214441 k R))
instance (priority := high) [e : w161820 (Nat.ble a 4000000000)] : w901829 F (k + 1) R a := .v376620 (by
  have : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ (v858917 F k R + 5) := by gcongr; omega
  rw [w545652]; exact le_trans (le_trans (show a ≤ _ by have := Nat.le_of_ble_eq_true e.eq; omega) this) (γ.le _))
section
variable [h : w901829 F k R x] [h' : w901829 F k R y] [u : w901829 F k R a] [v : w901829 F k R b]
instance w901829.add : w901829 F (k + 1) R (x + y) := .w285731 ((abs_add_le _ _).trans (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; nlinarith [(v858917 F k R).cast_nonneg (α := ℝ)]))
instance w901829.mul : w901829 F (k + 1) R (x * y) := .w285731 ((abs_mul _ _).trans_le (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; rw [sq]; gcongr <;> linarith))
instance w901829.pow : w901829 F (k + 1) R (x ^ a) := .up ((abs_pow _ _).trans_le ((pow_le_pow_left₀ (abs_nonneg _) (h.le.trans (le_add_of_nonneg_right
  zero_le_three)) _).trans (pow_le_pow_right₀ (by linarith [(v858917 F k R).cast_nonneg (α := ℝ)]) (u.v284890.trans le_self_add))))
instance w901829.v508012 : w901829 F k R (a : ℝ) := ⟨(Nat.abs_cast a).trans_le u.le⟩
omit u in
theorem w901829.w415405 (u : w901829 F k R (a : ℝ)) : w901829 F k R a := ⟨(Nat.abs_cast a).ge.trans u.le⟩
instance : w901829 F k R (-x) := ⟨(abs_neg x).trans_le h.le⟩
instance : w901829 F k R |x| := ⟨(abs_abs x).trans_le h.le⟩
instance : w901829 F (k + 1) R (x - y) := sub_eq_add_neg x y ▸ inferInstance
instance : w901829 F k R (max x y) := max_rec' (w901829 F k R) h h'
instance : w901829 F k R ⌈x⌉₊ := .v376620 (Nat.ceil_le.2 ((le_abs_self x).trans h.le))
instance : w901829 F k R ⌊x⌋₊ := .v376620 ((Nat.floor_le_ceil x).trans (w901829.v284890 inferInstance))
instance : w901829 F (k + 1) R (Real.exp x) := .up ((abs_of_pos (Real.exp_pos x)).trans_le ((Real.exp_le_exp.2 ((le_abs_self x).trans
  (h.le.trans (Nat.cast_le.2 le_self_add)))).trans ((Real.exp_one_pow _).ge.trans (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith [(v858917 F k R).cast_nonneg (α := ℝ), Real.exp_one_lt_three]) _))))
instance : w901829 F (k + 1) R (a + b) := .w415405 (Nat.cast_add (R := ℝ) a b ▸ inferInstance)
instance : w901829 F (k + 1) R (a * b) := .w415405 (Nat.cast_mul (α := ℝ) a b ▸ inferInstance)
instance : w901829 F (k + 1) R (a ^ b) := .w415405 (Nat.cast_pow (α := ℝ) a b ▸ inferInstance)
instance : w901829 F (k + 1) R a.succ := .w285731 ((Nat.cast_succ a).trans_le (by have : (a : ℝ) ≤ _ := u.le; nlinarith [(v858917 F k R).cast_nonneg (α := ℝ)]))
instance : w901829 F (k + 1) R a.factorial := .v376620 (a.factorial_le_pow.trans (w901829.v284890 inferInstance))
instance : w901829 F (k + 1) R (a.choose b) := .v376620 ((Nat.choose_le_pow a b).trans (w901829.v284890 inferInstance))
instance : w901829 F k R (max a b) := max_rec' (w901829 F k R) u v
omit v
instance : w901829 F k R (a - b) := .v376620 ((Nat.sub_le a b).trans u.v284890)
instance : w901829 F k R (a / b) := .v376620 ((Nat.div_le_self a b).trans u.v284890)
end
instance [a.AtLeastTwo] [u : w901829 F k R (OfNat.ofNat a : ℕ)] : w901829 F k R (no_index (OfNat.ofNat a : ℝ)) := w901829.v508012 (u := u)
instance : w901829 F k R (0 : ℝ) := ⟨abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance : w901829 F (k + 1) R (1 : ℝ) := Nat.cast_one (R := ℝ) ▸ inferInstance
instance : w901829 F (k + 1) R Real.pi := ⟨(abs_of_pos Real.pi_pos).trans_le (Real.pi_le_four.trans (by
  exact_mod_cast (inferInstance : w901829 F (k + 1) R 4).v284890))⟩
section
variable {z : ℤ} {q : ℚ}
instance [h : w901829 F k R x] [w901829 F k R y⁻¹] : w901829 F (k + 1) R (x / y) := (div_eq_mul_inv x y).symm ▸ inferInstance
instance [h : w901829 F k R x] : w901829 F k R x⁻¹⁻¹ := (inv_inv x).symm ▸ h
instance [w901829 F k R x⁻¹] [w901829 F k R y⁻¹] : w901829 F (k + 1) R (x * y)⁻¹ := (mul_inv x y).symm ▸ inferInstance
instance [w901829 F k R x⁻¹] [w901829 F k R y] : w901829 F (k + 1) R (x / y)⁻¹ := (inv_div x y).symm ▸ inferInstance
instance [w901829 F k R x⁻¹] [w901829 F k R a] : w901829 F (k + 1) R (x ^ a)⁻¹ := inv_pow x a ▸ inferInstance
instance [h : w901829 F k R x⁻¹] [h' : w901829 F k R y⁻¹] : w901829 F k R (min x y)⁻¹ := min_rec' (fun x : ℝ => w901829 F k R x⁻¹) h h'
instance [h : w901829 F k R x] [h' : w901829 F k R y] : w901829 F k R (min x y) := min_rec' (w901829 F k R) h h'
instance [w901829 F k R x] : w901829 F (k + 1) R (Real.exp x)⁻¹ := Real.exp_neg x ▸ inferInstance
theorem w901829.v434802 [h : w901829 F k R y] (l : |x| ≤ y) : w901829 F k R x := ⟨l.trans ((le_abs_self y).trans h.le)⟩
theorem w901829.v339440 [h : w901829 F k R b] (l : a ≤ b) : w901829 F k R a := .v376620 (l.trans h.v284890)
theorem w901829.v308409 (l : 1 ≤ x) : w901829 F (k + 1) R x⁻¹ := .v434802 (y := 1) ((abs_of_nonneg (by positivity)).trans_le (inv_le_one_of_one_le₀ l))
instance w901829.w395049 : w901829 F (k + 1) R (a : ℝ)⁻¹ := .v434802 (y := 1) ((abs_of_nonneg (by positivity)).trans_le a.cast_inv_le_one)
instance [a.AtLeastTwo] : w901829 F (k + 1) R (no_index (OfNat.ofNat a : ℝ))⁻¹ := w901829.w395049
instance : w901829 F (k + 1) R (1 : ℝ)⁻¹ := .v308409 le_rfl
instance : w901829 F (k + 1) R Real.pi⁻¹ := .v308409 (one_le_two.trans Real.two_le_pi)
instance [w901829 F k R x] : w901829 F (k + 1) R √x := .v434802 (y := Real.exp x) ((abs_of_nonneg x.sqrt_nonneg).trans_le
  (Real.sqrt_le_iff.2 ⟨(Real.exp_pos x).le, by rw [← Real.exp_nat_mul]; nlinarith [Real.add_one_le_exp ((2 : ℕ) * x), Real.exp_pos ((2 : ℕ) * x),
    show ((2 : ℕ) : ℝ) = 2 from rfl]⟩))
instance [w901829 F k R a] : w901829 F k R (Real.log a) := .v434802 (y := a) ((abs_of_nonneg (Real.log_natCast_nonneg a)).trans_le
  (Real.log_le_self a.cast_nonneg))
instance [h : w901829 F k R z] : w901829 F k R z.natAbs := ⟨h.le⟩
instance [h : w901829 F k R z] : w901829 F k R (z : ℝ) := ⟨(Int.cast_abs.symm.trans (Nat.cast_natAbs z).symm).trans_le h.le⟩
instance [h : w901829 F k R a] : w901829 F k R (a : ℤ) := ⟨h.le⟩
instance [h : w901829 F k R q] : w901829 F k R q.den := ⟨(Nat.cast_le.2 (le_max_right _ _)).trans h.le⟩
instance [h : w901829 F k R q] : w901829 F k R q.num := ⟨(Nat.cast_le.2 (le_max_left _ _)).trans h.le⟩
instance [w901829 F (k + 1) R q] : w901829 F (k + 2) R (q : ℝ) := (Rat.cast_def (K := ℝ) q).symm ▸ inferInstance
instance [w901829 F k R a] (t : Fin a) : w901829 F k R t.1 := .v339440 t.2.le
instance [h : w901829 F k R a] : w901829 F k R (Fintype.card (Fin a)) := (Fintype.card_fin a).symm ▸ h
instance [s : w736679 F] [h : w901829 F k R a] [e : w161820 (Nat.ble b 6)] : w901829 F (k + 1) R (ack b a) := .v376620 (by
  rw [w545652]; exact (ack_le_ack (Nat.le_of_ble_eq_true e.eq) h.v284890).trans (s.le _))
instance (priority := 15) [h : w901829 F k R a] : w901829 F (k + 1) R (no_index (F a)) := .v376620 (by rw [w545652]; exact γ.mono h.v284890)
theorem w901829.v479243 {ι : Type*} (s : Finset ι) {f : ι → ℕ} (h : ∀ t ∈ s, w901829 F k R (f t)) : w901829 F k R (s.sup f) :=
  .v376620 (Finset.sup_le fun t m => (h t m).v284890)
theorem w901829.v078602 {ι : Type*} (s : Finset ι) {f : ι → ℕ} [w901829 F k R s.card] (h : ∀ t ∈ s, w901829 F k R (f t)) : w901829 F (k + 1) R (∑ t ∈ s, f t) :=
  have := w901829.v479243 s h; .v339440 (b := s.card * s.sup f) (Finset.sum_le_card_nsmul s f _ fun _ => Finset.le_sup)
theorem w901829.v227210 {ι : Type*} (s : Finset ι) {f : ι → ℕ} [w901829 F k R s.card] (h : ∀ t ∈ s, w901829 F k R (f t)) : w901829 F (k + 1) R (∏ t ∈ s, f t) :=
  have := w901829.v479243 s h; .v339440 (Finset.prod_le_pow_card s f _ fun _ => Finset.le_sup)
theorem w901829.v558972 (h : w901829 F k R c) : w536022 (v858917 F k) R c := ⟨h.le⟩
theorem w180749 (a : ℕ) [h : w901829 F k R a] : a ≤ F^[k] R := h.v284890
theorem w224467 (x : ℝ) [h : w901829 F k R x] : |x| ≤ (F^[k] R : ℕ) := h.le
instance : Sc (ack 6) := ⟨ack_mono_right 6, w641148⟩
instance : w736679 (ack 6) := ⟨fun _ => le_rfl⟩
instance : Sc (v858917 F (k + 1)) := ⟨γ.mono.iterate _, fun R => (γ.le R).trans (w214441 k _)⟩
end
omit γ
theorem w539718 (h : a ≤ G R) : w536022 G R a := ⟨Nat.cast_le.2 h⟩
theorem w017113 (h : a ≤ R) : w536022 id R a := w539718 h
theorem w209639.elim {q : Prop} (h : w209639 G R P) (f : ∀ c, P c → ∀ [w536022 G R c], q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem w209639.iff {P : ℕ → Prop} : w209639 G R P ↔ ∃ c ≤ G R, P c :=
  ⟨(·.elim fun c h => ⟨c, Nat.cast_le.1 (w536022.le (c := c)), h⟩), fun ⟨c, l, h⟩ => have := w539718 l; ⟨c, h⟩⟩
theorem w209639.ex (h : w209639 G R P) : ∃ c, P c := h.elim fun c h => ⟨c, h⟩
def w119390 (G : ℕ → ℕ) (R : ℕ) : ℕ := G R
instance : w536022 G R (w119390 G R) := ⟨le_rfl⟩
theorem w209639.v817128 {G' : ℕ → ℕ} (f : ∀ c, P c → ∀ [w536022 G' R' c], Q c) (h : w209639 G' R' P) [u : w536022 G R (w119390 G' R')] : w209639 G R Q :=
  h.elim fun c h => have q := f c h; have : w536022 G R c := ⟨(w536022.le (G := G') (R := R')).trans u.le⟩; ⟨c, q⟩
inductive w705596 (G : ℕ → ℕ) (R : ℕ) (P : ℝ → Prop) : Prop
  | intro (c : ℝ) [n : w536022 G R c⁻¹] (h : P c) : w705596 G R P
theorem w209639.v157470 {ι : Sort*} {r : ι → ℕ} {P : ι → α → Prop} (h : ∀ e, w209639 G (r e) (P e)) :
    ∃ c : ι → α, (∀ e, w536022 G (r e) (c e)) ∧ ∀ e, P e (c e) := by
  have : ∀ e, ∃ c, w536022 G (r e) c ∧ P e c := fun e => (h e).elim fun c h => ⟨c, inferInstance, h⟩
  choose c a b using this
  exact ⟨c, a, b⟩

def w820043 (F : ℕ → ℕ) (k R : ℕ) (P : ℕ → Prop) : Prop := ∀ c, v858917 F k R ≤ c → P c
theorem w820043.v873474 {P Q : ℕ → Prop} (h : w820043 F k R P) (h' : w820043 F k R Q) : w820043 F k R fun c => P c ∧ Q c := fun c l => ⟨h c l, h' c l⟩
theorem w820043.mono {P Q : ℕ → Prop} (h : w820043 F k R P) (f : ∀ c, P c → Q c) : w820043 F k R Q := fun c l => f c (h c l)
theorem w820043.exists {P : ℕ → Prop} (h : w820043 F k R P) : w209639 (v858917 F k) R P := w209639.iff.2 ⟨_, le_rfl, h _ le_rfl⟩
include γ
theorem w399698 (a : ℕ) [u : w901829 F k R a] : w820043 F k R (a ≤ ·) := fun _ => u.v284890.trans
theorem w405995 {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ e [w536022 id n e], w820043 F k R (P e)) : w209639 (v858917 F k) R fun c => ∀ e ≤ n, P e c :=
  w209639.iff.2 ⟨_, le_rfl, fun e l => have := w017113 l; h e _ le_rfl⟩
def v921748 (F : ℕ → ℕ) (k R : ℕ) (f : ℝ → ℝ) : Prop := w820043 F k R fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
section
variable {f g : ℝ → ℝ}
theorem v921748.v376620 (c : ℕ) [u : w901829 F k R c] (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : v921748 F k R f :=
  fun _ l x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) (u.v284890.trans l))
instance : w901829 F k R (v858917 F k R) := .v376620 le_rfl
theorem v921748.v011996 : v921748 F (k + 1) R fun x => x := .v376620 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem v921748.const (a : ℝ) [w901829 F k R a] : v921748 F k R fun _ => a := .v376620 ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem v921748.add (hf : v921748 F k R f) (hg : v921748 F k R g) : v921748 F (k + 1) R fun x => f x + g x := .v376620 (v858917 F k R).succ fun x hx => (abs_add_le _ _).trans (by
  rw [pow_succ]
  nlinarith [hf _ le_rfl x hx, hg _ le_rfl x hx, mul_nonneg hx ((abs_nonneg _).trans (hf _ le_rfl x hx))])
theorem v921748.mul (hf : v921748 F k R f) (hg : v921748 F k R g) : v921748 F (k + 1) R fun x => f x * g x := .v376620 (v858917 F k R + v858917 F k R) fun x hx => by
  rw [abs_mul, pow_add]
  exact mul_le_mul (hf _ le_rfl x hx) (hg _ le_rfl x hx) (abs_nonneg _) (by positivity)
theorem v921748.pow {n : ℕ} [w901829 F k R n] (hf : v921748 F k R f) : v921748 F (k + 1) R fun x => f x ^ n := .v376620 (v858917 F k R * n) fun x hx => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ le_rfl x hx) n
end
omit γ
def w497977 (t : ℕ) (f : ℕ → ℕ) : Prop := w209639 id t fun c : ℕ => ∀ X, 2 ≤ X → f X ≤ X ^ c
section
variable {f g : ℕ → ℕ} {s t : ℕ}
theorem w497977.v376620 (h : ∀ X, 2 ≤ X → f X ≤ X ^ t) : w497977 t f := w209639.iff.2 ⟨t, le_rfl, h⟩
theorem w497977.le (h : w497977 t f) (X : ℕ) (l : 2 ≤ X) : f X ≤ X ^ t :=
  let ⟨_, u, v⟩ := w209639.iff.1 h; (v X l).trans (Nat.pow_le_pow_right (by omega) u)
theorem w497977.const (n : ℕ) : w497977 n fun _ => n := .v376620 fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem w497977.v011996 : w497977 1 fun X => X := .v376620 fun _ _ => (pow_one _).ge
theorem w497977.mul (h : w497977 s f) (h' : w497977 t g) : w497977 (s + t) fun X => f X * g X :=
  .v376620 fun X l => pow_add X s t ▸ Nat.mul_le_mul (h.le X l) (h'.le X l)
theorem w497977.add (h : w497977 s f) (h' : w497977 t g) : w497977 (s + t + 1) fun X => f X + g X := .v376620 fun X l => by
  have a := (h.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right s t))
  have b := (h'.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left t s))
  rw [pow_succ]; nlinarith
theorem w497977.pow (h : w497977 s f) (n : ℕ) : w497977 (s * n) fun X => f X ^ n := .v376620 fun X l => pow_mul X s n ▸ Nat.pow_le_pow_left (h.le X l) n
theorem w497977.mono (h : w497977 s f) (u : ∀ X, 2 ≤ X → g X ≤ f X) : w497977 s g := .v376620 fun X l => (u X l).trans (h.le X l)
end

end w399838.N
