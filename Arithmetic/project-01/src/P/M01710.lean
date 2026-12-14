import P.M66021
import P.M45495
import P.M21649
set_option autoImplicit false

namespace w858682.Z
open w456828 w456828.C Function
attribute [local irreducible] w731930 W T
variable {i c c' : ℕ} {f g : ℕ → ℕ}

theorem w341392 (i n x : ℕ) : (ack i)^[n] x ≤ ack (i + 1) (x + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n ih => rw [iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right i ih
def w488775 (i c : ℕ) (f : ℕ → ℕ) : Prop := ∀ x, f x ≤ (ack i)^[c] x
theorem w488775.comp (h : w488775 i c f) (h' : w488775 i c' g) : w488775 i (c + c') fun x => f (g x) := fun x =>
  ((h _).trans ((ack_mono_right i).iterate c (h' x))).trans_eq (iterate_add_apply _ _ _ _).symm
theorem w301140 (h : 3 ≤ i) (k x : ℕ) : w731930 k x ≤ (ack i)^[k] x := by
  induction k with
  | zero => rw [w731930]; rfl
  | succ k ih =>
    rw [iterate_succ_apply', w835149]
    refine le_trans ?_ ((ack_mono_left _ h).trans (ack_mono_right i ih))
    have := Nat.one_le_two_pow (n := w731930 k x)
    show _ ≤ ack 3 _
    rw [ack_three, pow_add]
    omega
theorem w037137 (h : 3 ≤ i) (k : ℕ) : w488775 i (k + 6) (T k) := fun x => by
  have b : w524132 (w731930 5 x) := le_trans (by simp [w731930]) (w566885 5 x.zero_le)
  rw [T]
  exact ((w566885 k ((Le.add (j := 0) (Le.v570375 (w765902 5 x)) (Le.v458496 le_rfl) b).trans_eq (w506559 _ _ _))).trans_eq (w506559 _ _ _)).trans
    (w301140 h _ _)
theorem w488775.v858917 (h : w488775 i c f) (w514551 : 3 ≤ i) (k : ℕ) (hc : c ≤ 65536 := by omega) : w488775 (i + 1) (1 + (k + 2 + 6)) fun x => f^[T k x] x :=
  fun x => ((w844177 (ack_mono_right i) h _ x).trans ((w341392 _ _ _).trans (ack_mono_right _ (w560616 2 k ((Le.v570375 (w433651 _ _)).add
    ((Le.v458496 hc).mul (Le.v570375 le_rfl))))))).trans (w488775.comp (c := 1) (f := ack (i + 1)) (fun _ => le_rfl) (w037137 (by omega) (k + 2)) x)
theorem w052647 : w488775 4 17 W := fun x => by
  rw [W]
  exact ((w301140 le_rfl _ _).trans ((w341392 _ _ _).trans (ack_mono_right _ (w560616 1 9 (Le.add Le.v952775 (Le.v570375 le_rfl)))))).trans
    (w488775.comp (c := 1) (f := ack 4) (fun _ => le_rfl) (w037137 (by omega) 10) x)
theorem w701392 (k x : ℕ) (h : k ≤ 10 := by omega) : T k x ≤ ack 6 x := by
  have a : x + (k + 6) ≤ ack 5 x := by
    refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 (x + 1)).trans (ack_succ_right_le_ack_succ_left 4 x))
    have := Nat.lt_two_pow_self (n := x)
    rw [ack_three, add_assoc, add_assoc, pow_add]
    omega
  exact ((w037137 le_rfl k x).trans (w341392 _ _ _)).trans (((ack_mono_right 4 a).trans_eq (ack_succ_succ 4 x).symm).trans
    (ack_succ_right_le_ack_succ_left 5 x))

theorem v952775 {N δ d M : ℕ} (two : 2 ≤ δ) (d1 : 0 < d) (hM : M ≤ ((N + 1) * d) ^ d) :
    T 9 ((v950947 w499190)^[M + 2] (M + δ + (d + 1))) + 2 ≤ ack 7 (N + δ + d) := by
  obtain ⟨n, hn⟩ : ∃ n, N + δ + d = n + 3 := Nat.exists_eq_add_of_le' (by omega)
  have b : w488775 5 _ (v950947 w499190) := (w037137 (by omega) 12).comp ((w052647.v858917 (by omega) 110).comp (w037137 (by omega) 40))
  replace hM : M ≤ T 4 (n + 3) := hM.trans (w560616 4 0 ((((Le.v570375 (w718892 0)).add Le.v952775).mul (Le.v570375 (w718892 0))).pow (Le.v570375 (w718892 0))))
  rw [hn, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  exact ((w560616 1 9 ((Le.v570375 le_rfl).add Le.v952775) le_rfl).trans (w701392 _ _)).trans (ack_mono_right _ (((w844177 (ack_mono_right 5) b _ _).trans
    (w341392 _ _ _)).trans (ack_mono_right _ (((w560616 3 4 ((((Le.v570375 hM).add (Le.v570375 (w718892 4))).add (Le.v570375 (w718892 4))).add
      (Le.mul Le.v952775 ((Le.v570375 hM).add Le.v952775))) le_rfl).trans (w701392 _ _)).trans (ack_mono_right _ (by
        have := add_lt_ack (6 + 1) n; omega))))))

open w624930.v035323 w740347.S in
theorem top : w424917 := fun red no N δ two K _ _ f => not_lt.1 fun h => by
  obtain ⟨M, hM, st⟩ := w755884 (k := E291425.w687479) N (Module.finrank ℚ K)
  have b := v952775 two Module.finrank_pos hM
  generalize ack 7 _ = B at b h
  obtain ⟨b', rfl⟩ : ∃ b', B = b' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨S⟩ := st δ (T 9 ((v950947 w499190)^[M + 2] (M + δ + (Module.finrank ℚ K + 1)))) K f.F f.hom f.w458269 rfl w955610.v818239 _
    Height.logHeight_nonneg (fun e L hL => by
      choose P w047994 w260135 using hL
      refine (w624930.v156560 P w047994).imp fun C hC x => ?_
      rw [show L (w740347.v035323.w401430 fun s j => e s (x j)) = _ from funext fun t => (w260135 t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((w639209 _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => w185588 (e s) x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])
    ((lt_of_le_of_lt (Nat.cast_le.2 (by omega)) h).trans_le (Set.encard_le_encard fun x hx => by
      obtain ⟨C, hC⟩ := v745273 two f x.rep
      refine w624930.w943200.mono Height.logHeight_nonneg (l := b') (by omega) ⟨(b' + 1) * C, fun n =>
        (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
      rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
      exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl))
  obtain ⟨_, _, k, D, o⟩ := red w499190 (fun _ _ h => w285617 (w459084 le_rfl h) h) (fun k => w285617 (Nat.zero_le _) le_rfl) M δ _ _ _ two le_rfl
    le_rfl S
  exact no _ _ _ D k o

open w740347.S in
theorem v656763 (h : v721114) : v419420 := fun N δ two K _ _ f => le_trans (Set.encard_le_encard fun x ⟨m, n, c, l, e⟩ => by
  have a := congrArg f.v599583 e
  rw [w071262 f _ (left_ne_zero_of_smul (e.symm.trans_ne (w758429 f x.rep_nonzero n))), w107407 f two, w107407 f two] at a
  rw [Set.mem_setOf_eq, (mul_eq_mul_right_iff.1 a).resolve_left (pow_lt_pow_right₀ (by exact_mod_cast two) l).ne', mul_zero]
  exact zero_le_one) (h N δ two K f)
open w740347.S in
theorem w938749 (h : v721114) : w551207 := fun N δ two K _ _ f x x0 w951349 => not_le.1 fun l => by
  replace h := h N δ two K f
  generalize ack 7 _ = B at h l
  have i : Injective fun j : Fin (B + 1) => Projectivization.mk K _ (w758429 f x0 j) :=
    Injective.of_lt_imp_ne fun a b r e => ((Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm).elim fun c e => w951349 ⟨a, b, c, r, e.symm⟩
  have := (i.encard_range.ge.trans (Set.encard_le_encard (Set.range_subset_iff.2 fun j => ?_))).trans h
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  obtain ⟨c, e⟩ := Projectivization.exists_smul_eq_mk_rep K _ (w758429 f x0 j)
  rw [Set.mem_setOf_eq, ← e, Units.smul_def, w071262 f _ c.ne_zero, w107407 f two, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ (ge_of_tendsto' (conv f two x) fun n =>
    div_nonneg (Height.logHeight_nonneg _) (by positivity))).trans l
  exact_mod_cast Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) j.is_le)

end w858682.Z
