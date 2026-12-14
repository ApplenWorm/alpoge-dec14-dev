import P.M51623
import P.M26213
import P.M79514
import P.M72671
import P.M97658

namespace w439130.v823908
open w351061

theorem w240426 {h h' x y : ℕ} (hh : h ≤ h') (hx : x ≤ y) : w719260 h x ≤ w719260 h' y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hh
  induction i with
  | zero => exact E.w980052.w834081 h hx
  | succ i ih => exact (ih (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le

theorem w683069 (h : ℕ) : Primrec (w719260 h) := by
  induction h with
  | zero => exact .id
  | succ h ih => exact (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) ih

theorem w800575 {d : ℕ} {ε A A' : ℝ} (h : w588642 d ε A) (hA : A ≤ A') : w588642 d ε A' := fun F _ _ hF x h0 h1 =>
  (h F hF x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (zero_le_one.trans (v896959.w421693 F))))

theorem w467717 {h x : ℕ} (n : ℕ) (hh : 3 ≤ h) (hx : 12 * n + 90 ≤ x) : w481361 (1 / (n + 1)) (w719260 h x : ℕ) :=
  fun a b c ha hb hab e => (w398142 n a b c ha hb hab e).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w240426 hh hx)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem w340336 {h c : ℕ} (d t : ℕ) (hh : 2 ≤ h) (hc : 2500 ≤ c) : w588642 d (1 / (t + 1)) (w719260 h (c * 2 ^ d * (t + 2)) : ℕ) :=
  w800575 (w230949 d t) (Nat.cast_le.2 (w240426 hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))))

theorem w621104 : w252386 := fun n => w467717 n le_rfl (by omega)
theorem w588865 : w150466 := fun n => w467717 n le_rfl (by omega)
theorem w414958 : w881539 := fun n => w467717 n (by norm_num) (by omega)
theorem w314316 : w537808 := fun n => w467717 n (by norm_num) (by omega)
theorem w211788 : w553820 :=
  ⟨fun n => w719260 3 (12 * n + 90), ((w683069 3).comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 12) .id) (.const 90))).to_comp, w398142⟩
theorem w212138 : w540338 := fun a b c ha hb hab e hc hl => by
  have h := Real.log_natCast_nonneg c
  exact (w319647 a b c ha hb hab e hc (by linarith)).trans
    (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))

theorem w141981 : w690085 := fun d t => w340336 d t le_rfl (by norm_num)
theorem w555303 : w767893 := fun d t => w340336 d t (by norm_num) (by norm_num)
theorem w332055 : w384358 := fun d t => by
  rw [pow_add, mul_comm (2 ^ d)]
  exact w340336 d t (by norm_num) (by norm_num)
theorem w787167 : w593162 := by
  have pow : Primrec fun d : ℕ => 2 ^ d := w683069 1
  have top (c : ℕ) : Primrec₂ fun d t : ℕ => w719260 2 (c * 2 ^ d * (t + 2)) :=
    (w683069 2).comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c) (pow.comp .fst))
      (Primrec.nat_add.comp .snd (.const 2)))
  exact ⟨_, (top 2500).to_comp, w230949⟩
theorem w214871 : w635674 :=
  let ⟨A, hA, h⟩ := w787167
  ⟨_, fun d => A d 0, hA.comp .id (.const 0), fun d => h d 0⟩
theorem v656763 : v419420 := fun ε hε d => by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  exact ⟨_, fun F _ _ hF x h0 h1 => (w230949 d t F hF x h0 h1).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (w293640 x)) le_rfl)⟩

end w439130.v823908
