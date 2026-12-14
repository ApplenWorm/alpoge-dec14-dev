import P.M23102
import P.M65852

set_option autoImplicit false
noncomputable section
namespace w399838.H
open w581521 w581521.H w693945 Matrix
open w810138.w527224 (w488775)
open w810138.w527224.G (w006661 w267958 w129098 w418729 w292773)
variable {R R' j k a : ℕ} {P : ℕ → Prop}
theorem w470592 (k x : ℕ) : w299695.w731930 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, w299695.w835149, pow_add]
    have h1 : 2 ^ w299695.w731930 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem w868143 (k R : ℕ) : w299695.E k R ≤ A k R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [w299695.w781078, w160126]
    refine (w470592 _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans
      (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem w220504 (h : ∃ c, c ≤ w299695.E j R ∧ P c) : ∃ c ≤ A j R, P c := h.imp fun _ h => ⟨h.1.trans (w868143 j R), h.2⟩
theorem v596482 (h : ∃ c ≤ R, P c) (e : R ≤ R') : ∃ c ≤ R', P c := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem v185148 {K : ℝ} (h : K ≤ a) (k : ℕ) (B : ℝ) (b : 2 ≤ B) : K * B ^ k ≤ B ^ (a + k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two b a)))
    (by positivity)
theorem w094225.up {D : w063846} (h : w094225 D R) (e : R ≤ R') : w094225 D R' :=
  have c : (R : ℝ) ≤ R' := Nat.cast_le.2 e
  ⟨h.w641148.trans e, ⟨h.sz.1.trans e, fun i j k => (h.sz.2 i j k).trans e⟩, h.w253539.trans c, fun y m => (h.co y m).trans c, v596482 h.us e⟩
theorem w769968 {D : w063846} {C : D.v410370} (h : w293061.w784813 C R) (e : R ≤ R') : w293061.w784813 C R' := fun c₀ =>
  (h c₀).imp fun _ h => ⟨fun p m => ⟨(h.1 p m).1.trans e, fun ν => w658188 ((h.1 p m).2 ν) e⟩, h.2⟩
theorem w290879.up {D : w063846} {C : D.v410370} {ζ : ℂ} (h : w290879 R C ζ) (e : R ≤ R') : w290879 R' C ζ :=
  ⟨h.w833574.up e, h.w882505, ⟨h.w684624.1.trans e, h.w684624.2.1.trans e, w658188 h.w684624.2.2.1 e, w769968 h.w684624.2.2.2 e⟩, v596482 h.w222759 e, v596482 h.w596958 e, fun c₀ =>
    (h.eqn c₀).imp fun _ h => ⟨fun f m t ρ r s => (h.1 f m t ρ r s).trans (by gcongr; exact one_le_two), h.2⟩⟩

section
variable {n c c' : ℕ} {X K : Type} [NormedField K] (w : X → ℝ → Prop) (m : X → ℝ)
def w641763 (c : ℕ) (M : X → w427199 n K) : Prop := ∀ x B, 2 ≤ B → w x B → w488775 (B ^ c * |m x|) (M x)
variable {w m} {M M' : X → w427199 n K}
theorem w641763.v376620 (a c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → w488775 (a * B ^ c * |m x|) (M x)) : w641763 w m (a + c) M :=
  fun x B b p => w006661 (h x B b p) (mul_le_mul_of_nonneg_right (v185148 le_rfl c B b) (abs_nonneg _))
theorem w641763.up (h : w641763 w m c M) (l : c ≤ c') : w641763 w m c' M := fun x B b p => w006661 (h x B b p)
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem w641763.v153197 (h : w641763 w 1 c M) (h' : w641763 w m c' M') : w641763 w m (n + (c + c')) fun x => M x * M' x :=
  .v376620 n _ fun x B b p => w006661 (w267958 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem w641763.r (h : w641763 w m c M) (h' : w641763 w 1 c' M') : w641763 w m (n + (c + c')) fun x => M x * M' x :=
  .v376620 n _ fun x B b p => w006661 (w267958 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem w641763.add (h : w641763 w m c M) (k : w641763 w m c' M') : w641763 w m (2 + (c + c')) fun x => M x + M' x :=
  .v376620 2 _ fun x B b p => w006661 (w129098 (h.up (Nat.le_add_right c c') x B b p) (k.up (Nat.le_add_left c' c) x B b p))
    (le_of_eq (by push_cast; ring))
theorem w641763.v480196 (h : w641763 w m c M) : w641763 w m c fun x => -M x := fun x B b p => w418729 (h x B b p)
theorem w641763.v159054 (h : w641763 w m c M) : w641763 w m c fun x => (M x)ᵀ := fun x B b p => w292773 (h x B b p)
theorem w641763.v121055 (h : w641763 w m c M) (k : w641763 w m c' M') : w641763 w m (2 + (c + c')) fun x => M x - M' x := by
  simpa only [sub_eq_add_neg] using h.add k.v480196
theorem w641763.smul (r : K) (s : ‖r‖ ≤ a) (h : w641763 w m c M) : w641763 w m (a + c) fun x => r • M x := .v376620 a c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul s (h x B b p i j) (norm_nonneg _) a.cast_nonneg).trans_eq (mul_assoc _ _ _).symm)
theorem w641763.const {C : w427199 n K} (h : w488775 a C) : w641763 w 1 (a + 0) fun _ => C := .v376620 a 0 fun _ _ _ _ i j => (h i j).trans_eq (by simp)
theorem w641763.v122109 : w641763 w 1 0 fun _ => (1 : w427199 n K) := fun _ _ _ _ i j => by
  change ‖(1 : w427199 n K) i j‖ ≤ _
  rw [one_apply]; split_ifs <;> simp
theorem w641763.v910903 (h : ∀ x B, w x B → w488775 B (M x)) : w641763 w 1 1 M := fun x B _ p => w006661 (h x B p) (by simp)
theorem w641763.wt (h : ∀ x B, w x B → w488775 (m x) (M x)) : w641763 w m 0 M :=
  fun x B _ p => w006661 (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)
theorem w641763.v179057 {D : w063846} (s : w693945.w117227 D R) {v : X → w295602 D.n K} (a : ℕ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ a * B) :
    w641763 w 1 (D.n * (a * R) + 1) fun x => ad D.L K (v x) := by
  have hC : ∀ i j k, ‖(D.L.c i j k : K)‖ ≤ R := fun i j k => by
    have : ‖(D.L.c i j k : K)‖ ≤ (D.L.c i j k).natAbs := by
      rw [← mul_one (D.L.c i j k : K), ← zsmul_eq_mul]
      refine (norm_zsmul_le _ _).trans (le_of_eq ?_)
      rw [norm_one, mul_one, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    exact this.trans (Nat.cast_le.2 (s.2 i j k))
  refine .v376620 _ 1 fun x B b p i j => ?_
  rw [w581521.ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * B * R) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC l i j) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  push_cast
  ring
end
end w399838.H
