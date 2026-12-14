import P.M77963
import P.M23213
import P.M05710
import P.M26085

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace w399838.w276988.w241185
open w581521 w581521.Z Matrix
open w964983 (v376252)
open H (v481252)
variable {F : ℕ → ℕ} {S : w911996} {D : w063846} {C : D.v410370} {R a b c d e k : ℕ} {x y : w295602 D.n ℝ}

def v568754 (a b : ℕ) : Prop := 9 ≤ a ∧ 4 * a + 4 ≤ b ∧ a * (a * a) ≤ b ∧ (a * (1 + a)) ^ a ≤ b ∧ a * a ^ a ≤ b
theorem w760841 (h : 9 ≤ a) : v568754 a (w060607.w857491^[2] a) := by
  have l1 : w060607.w857491 a ≤ w060607.w857491^[2] a := w060607.w962675 _
  have w079641 := w060607.v032406 a
  refine ⟨h, le_trans (le_trans (by nlinarith only) w079641) l1, le_trans ((pow_three a).ge.trans (w060607.v049081 (Nat.le_add_right _ _)
    (Nat.add_le_add_right (le_trans (by decide) h) 2))) l1, w060607.v049081 (x := w060607.w857491 a) (le_trans (le_trans (by nlinarith only) w079641)
      (Nat.le_add_right _ _)) ((w060607.w962675 a).trans (Nat.le_add_right _ _)), le_trans ((pow_succ' a a).ge.trans
        (w060607.v049081 (Nat.le_add_right _ _) (Nat.le_succ _))) l1⟩
theorem v568754.up (h : v568754 a b) (l : b ≤ c) : v568754 a c := ⟨h.1, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.trans l⟩
theorem v512875 (g : w265480 F) (s : w224615 D R) (j : ℕ) : v568754 (F^[j] R) (F^[j + 1] R) :=
  have B := (w099830 g s j).1
  (w760841 (le_trans (by decide) B)).up ((w060607.w461592 B).trans (w283641 g R))
theorem w013419 (g : w265480 F) (w293067 : w399838.w883958 F) (w144888 : w033859 F) : w190024 (w733626 F) := fun D R b s l y m =>
  let ⟨γ, p, q⟩ := (w293067 D R s).1 y m; ⟨γ, p, w144888 D _ b (w099830 g s 1) (w298627 (j := 2) g l) _ q⟩
theorem w046230 (g : w265480 F) (w144888 : w033859 F) (cn : w240050 F) : w810902 (w733626 F) := fun D R b s l y m γ p => by
  obtain ⟨a, q, r⟩ := w144888 D R _ s le_rfl y m
  have := (cn D _ b (w099830 g s 1) (w298627 (j := 2) g l) a q).sys _ (w964983.P.w893910 p (w856118.w786441 r)) γ⁻¹
    (w856118.v905798 (M := 1) (inv_mem (Subgroup.subset_closure ⟨p, fun _ _ => by simp⟩)))
  rw [← w964983.P.w963817, inv_mul_cancel, w964983.P.v834731] at this
  exact this r
theorem w811564 (h : v568754 a b) (up : w670138 a C) : w178131 b C := fun y m Y w279962 e => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  have a1 : (9 : ℝ) ≤ a := by exact_mod_cast h.1
  have := (e.trans q).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at this
  refine ⟨γ, p, ((div_le_iff₀' (by positivity)).1 (show _ / (a : ℝ) ≤ a + Y by linarith)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2.2.1) (by positivity)))⟩
  push_cast
  rw [mul_assoc]
  have : (1 : ℝ) ≤ a * a := by nlinarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
theorem w222759 (g : w265480 F) (up : w335341 F S) : w878357 (w733626 F) S := fun D R _ s l => w811564 ((v512875 g s 1).up (w298627 g l)) (up D R _ s le_rfl)
theorem w604298 (w833697 : R ≤ a) (h1 : v568754 a c) (h2 : v568754 d e) (ad : a ≤ d) (h3 : v568754 e k) (h4 : v568754 k b) (up : w670138 a C) (lo : w294715 a C) (cn : w618328 D c d) :
    w680671 R b C := by
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, d1, -, -, d2⟩ := h2
  obtain ⟨-, e1, e2, -⟩ := h3
  obtain ⟨w450000, w456038, -, -, w475049⟩ := h4
  refine ⟨d.factorial, (d.factorial_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans (d2.trans (by omega)), d.factorial_pos,
    fun m l y hy => ?_⟩
  obtain ⟨γ, p, u, q, r, t⟩ := up y hy
  obtain ⟨α, i, w⟩ := (cn u (w026055 q (by omega))).w219048
  refine ⟨α * w430843 γ, w384949.w834391 ⟨i.1, fun j j' => let ⟨_, z, _, z', w855427⟩ := i.2 j j'; Nat.dvd_factorial (α j j').den_pos (K.w891315.den z z' w855427)⟩
    (w856118.v905798 p), t.trans ?_⟩
  rw [w384949.w442933]
  have w091031 : a * Real.exp k ≤ b := by
    rw [← Real.exp_one_pow]
    exact (mul_le_mul (Nat.cast_le.2 (show a ≤ k by omega)) (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
      (le_trans (by norm_num) (Nat.cast_le.2 w450000))) k) (by positivity) k.cast_nonneg).trans (by exact_mod_cast w475049)
  refine le_trans ?_ (mul_le_mul w091031 (pow_le_pow_left₀ (Real.exp_pos _).le (lo _ (i.1.2.2.2 _ (w856118.w786441 r))) m) (by positivity) b.cast_nonneg)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a.cast_nonneg
  have v1 := mul_le_mul_of_nonneg_left (w _ r) (by positivity : (0 : ℝ) ≤ m * a)
  have v2 : (m : ℝ) * (a * (1 + d)) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul (show m ≤ e by omega) (Nat.mul_le_mul (show a ≤ e by omega) (show 1 + d ≤ e by omega))).trans e2
  have v3 : (m : ℝ) * a * (‖v089970 γ y‖ / c) ≤ ‖v089970 γ y‖ / a := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), mul_right_comm, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul_right _ (l.trans w833697)).trans a3) (norm_nonneg _)
  change _ ≤ k + m * -(a * (1 + ‖v481252 D α (v089970 γ y)‖))
  linarith
theorem v616128 (g : w265480 F) (up : w335341 F S) (lo : w174256 F S) (cn : w240050 F) : w355539 (w733626 F) S := fun D R _ s l =>
  w604298 (J.w844177 g zero_le_one R) (v512875 g s 1) (v512875 g s 3) (J.w844177 g (by omega) R) (v512875 g s 4) ((v512875 g s 5).up (w298627 g l)) (up D R _ s le_rfl)
    (lo D R _ s le_rfl) (cn.at g s 2 3)
variable (cn : w964983.w731612)
include cn
theorem w420102 (m : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 * v376252 D y ^ k ≤ ‖C.θ 3 y‖ ^ 2 :=
  let ⟨_, _, g, _⟩ := (cn D).2.2.2.2; mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1)
theorem w575826 (f : ∀ i, D.w387038 3 k (C.θ 3 · i)) {γ : w473129 D.n} (p : γ ∈ D.w499190 3) (m : y ∈ D.X) :
    ‖C.θ 3 (v089970 γ y)‖ ^ 2 * v376252 D (v089970 γ y) ^ k = ‖C.θ 3 y‖ ^ 2 * v376252 D y ^ k := by
  rw [show C.θ 3 (v089970 γ y) = D.w825404 (w964983.v930430 D γ) y ^ k • C.θ 3 y from funext fun i => (f i).2 γ p y m, ← (w964983.P.w733844 cn (w856118.v905798 p) m).2.2,
    norm_smul, norm_pow]
  ring
theorem w581465 (w833697 : R ≤ a) (h1 : v568754 a c) (h2 : v568754 c d) (h3 : v568754 d b) (up : w670138 a C) (nu : w923070 a C) : w306430 R b C := fun k f y m => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, c2, w915672, -⟩ := h2
  have m' := w964983.P.w893910 (w856118.v905798 p) m
  refine ⟨γ, p, ?_⟩
  rw [← w575826 cn f p m]
  have w586492 : 0 ≤ v376252 D (v089970 γ y) := norm_nonneg _
  have v1 := (w420102 (C := C) (k := k) cn m').trans ((pow_le_pow_left₀ (norm_nonneg _) (nu _ m').1 2).trans ((sq _).trans_le (w018514 le_rfl)))
  generalize v089970 γ y = z at *
  have v2 : (1 + ‖z‖) * (1 + ‖C.θ 3 z‖ ^ 2 * v376252 D z ^ k) ≤ v132842 (2 + (a + a)) z := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (w726036 one_le_two) w338283.le).trans (w018514 le_rfl))
    rw [mul_comm (_ : ℝ) (1 + ‖z‖), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith [w159653 (b := a + a) (y := z)]) (by positivity)
  have a0 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (by omega)
  have c0 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have v3 : 1 + ‖z‖ ≤ a * c * Real.exp (‖z‖ / (a * c)) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  refine (mul_le_mul q ((pow_le_pow_left₀ (by positivity) v2 R).trans ((w047202 (b := c) (le_trans (by nlinarith) a3)).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v3 c.cast_nonneg) c))) (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc (c : ℝ), mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add,
    show -(‖z‖ / a) + c * (‖z‖ / (a * c)) = 0 by field_simp; ring, Real.exp_zero, mul_one]
  exact_mod_cast (Nat.mul_le_mul (show a ≤ d by omega) ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left c (Nat.mul_le_mul_right c
    (show a ≤ c by omega))).trans w915672) c).trans (Nat.pow_le_pow_right (by omega) (show c ≤ d by omega)))).trans h3.2.2.2.2
theorem w010973 (g : w265480 F) (up : w335341 F S) (nu : w245590 F S) : w066017 (w733626 F) S := fun D R _ s l =>
  w581465 cn (J.w844177 g zero_le_one R) (v512875 g s 1) (v512875 g s 2) ((v512875 g s 3).up (w298627 g l)) (up D R _ s le_rfl) (nu D R _ s le_rfl)
omit cn in
theorem w895508 (bs : w240050.w053045 3 k (C.θ 3)) (w488808 : k ≤ a) (h1 : v568754 a c) (h2 : v568754 c d) (h3 : v568754 d e) (w302158 : w387735 D a c) (hk : w908354 c d C)
    (co : w370135 D c) (m : x ∈ w865836 D a) (n : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 ≤ e * (‖C.θ 3 x‖ ^ 2 * v376252 D x ^ k) * v132842 c y ^ 2 := by
  obtain ⟨a1, a2, -⟩ := h1
  obtain ⟨-, c2, -, w915672, -⟩ := h2
  have w586492 : ∀ x, 0 ≤ v376252 D x := fun _ => norm_nonneg _
  have w : 0 ≤ ‖C.θ 3 x‖ ^ 2 * v376252 D x ^ k := mul_nonneg (sq_nonneg _) (pow_nonneg (w586492 x) k)
  rw [← Real.sq_sqrt (mul_nonneg e.cast_nonneg w), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) w338283.le)).2 fun i =>
    w302158 k w488808 _ _ (bs.2.2.1 i) x m (fun α p q => (norm_le_pi_norm _ i).trans (Real.le_sqrt_of_sq_le ?_)) y n) 2
  have v1 := hk α p k (by omega) bs x m.1
  have v2 := (co.1 _ (p.1.2.2.2 x m.1)).2.1
  have v3 : ‖v481252 D α x‖ ≤ c := (norm_le_insert' _ x).trans ((add_le_add m.2 (q.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega))
    a.cast_nonneg))).trans (by exact_mod_cast (show a + 1 ≤ c by omega)))
  have w490815 := one_le_pow₀ (n := k) (v2.trans (mul_le_mul_of_nonneg_right (w931963 v3 w915672) (w586492 _)))
  refine (le_mul_of_one_le_right (sq_nonneg _) w490815).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left v1 (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ w))
  exact_mod_cast (mul_comm _ _).trans_le ((Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (show k ≤ d by omega))).trans h3.2.2.2.2)
theorem w966905 {r : ℕ → ℕ} (h : ∀ j, v568754 (r j) (r (j + 1))) (l : r 10 ≤ b) (nm : w536022 C 3 (r 1)) (hk : ∀ j, w908354 (r j) (r (j + 1)) C)
    (w302158 : w387735 D (r 5) (r 6)) (w144888 : w614098 D (r 1)) (c1 : ∀ j, w618328 D (r j) (r (j + 1))) (co : w370135 D (r 6)) (w253539 : ‖D.y₀‖ ≤ r 5) :
    w923070 b C := fun y m => by
  obtain ⟨k, w456038, bs⟩ := nm.bs
  have o : ∀ j, 4 * r j + 4 ≤ r (j + 1) := fun j => (h j).2.1
  have w802905 : 4 * r 1 + 4 ≤ r 2 := o 1
  have w538570 : 4 * r 2 + 4 ≤ r 3 := o 2
  have w179563 : 4 * r 3 + 4 ≤ r 4 := o 3
  have w413218 : 4 * r 4 + 4 ≤ r 5 := o 4
  have w225275 : 4 * r 5 + 4 ≤ r 6 := o 5
  have w939991 : 4 * r 6 + 4 ≤ r 7 := o 6
  have w520180 : 4 * r 7 + 4 ≤ r 8 := o 7
  have w648305 : 4 * r 8 + 4 ≤ r 9 := o 8
  have w792949 : 4 * r 9 + 4 ≤ r 10 := o 9
  have s : ∀ x ∈ w865836 D (r 5), ∀ y ∈ D.X, _ ≤ (r 8 : ℝ) * _ * _ := fun x p y q => w895508 bs (by omega) (h 5) (h 6) (h 7) w302158 (hk 6) co p q
  have w : ∀ x, 0 ≤ ‖C.θ 3 x‖ ^ 2 * v376252 D x ^ k := fun x => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) k)
  have ind : ∀ j : ℕ, ∀ y ∈ D.X, ‖y‖ ≤ 2 ^ j * r 5 → 1 ≤ r 9 * (r 5 ^ j * (‖C.θ 3 y‖ ^ 2 * v376252 D y ^ k)) := fun j => by
    induction j with
    | zero =>
      intro y m q
      have := s y ⟨m, by simpa using q⟩ _ w964983.P.w350410
      rw [nm.sc, one_pow, mul_right_comm] at this
      rw [pow_zero, one_mul]
      refine this.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w338283.le (w931963 (b := r 8)
        (w253539.trans (Nat.cast_le.2 (show r 5 ≤ r 6 by omega))) ((h 6).2.2.2.1.trans (show r 7 ≤ r 8 by omega))) 2) (Nat.cast_nonneg _)).trans ?_) (w y))
      rw [sq]
      exact_mod_cast (h 8).2.2.1
    | succ j ih =>
      intro y m q
      obtain ⟨γ, p, u, t, v⟩ := w144888 y m
      obtain ⟨α, i, z⟩ := (c1 3 u (w026055 t (by omega))).w219048
      have v1 : ‖v089970 γ y‖ / r 3 ≤ (1 + ‖y‖) / 4 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
        refine (mul_le_mul_of_nonneg_right ((c1 1 u t).sys y m γ (w856118.v905798 p) v) zero_le_four).trans ?_
        rw [mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show r 2 * 4 ≤ r 3 by omega)) (by positivity)
      have v2 : (4 : ℝ) * r 4 + 4 ≤ 2 ^ j * r 5 := le_trans (by exact_mod_cast w413218) (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
      have v3 : ‖v481252 D α (v089970 γ y)‖ ≤ r 4 + _ := z _ v
      have w490815 : (0 : ℝ) ≤ r 4 := Nat.cast_nonneg _
      rw [pow_succ, mul_right_comm] at q
      refine (ih (v481252 D α (v089970 γ y)) (i.1.2.2.2 _ (w856118.w786441 v)) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [pow_succ _ j, mul_assoc, ← w575826 cn bs.2.2.1 p m]
      exact mul_le_mul_of_nonneg_left (hk 4 α i k (by omega) bs _ (w856118.w786441 v)) (pow_nonneg (Nat.cast_nonneg _) j)
  refine ⟨le_trans (le_of_sq_le_sq ((s _ ⟨w964983.P.w350410, w253539⟩ y m).trans ?_) (mul_pos w338283 w338283).le) (w018514 (a := r 8) (a' := r 6) (by omega)), ?_⟩
  · rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) ((w420102 cn w964983.P.w350410).trans_eq (by rw [nm.sc, one_pow]))).trans
      ((w542220 (by omega)).trans (le_self_pow₀ w159653 two_ne_zero))) (sq_nonneg _)
  obtain ⟨j, w630743, w367541⟩ := exists_nat_pow_near (w964983.P.v207317 y) one_lt_two
  have v1 : (r 5 : ℝ) ^ j ≤ v132842 (r 5) y := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (r 5).lt_two_pow_self.le) j).trans
    ((pow_right_comm 2 (r 5) j).trans_le (pow_le_pow_left₀ (by positivity) (w630743.trans (le_mul_of_one_le_left (zero_le_one.trans (w964983.P.v207317 y))
      (Nat.one_le_cast.2 (by omega)))) _))
  have v2 := (ind j y m ((le_add_of_nonneg_left zero_le_one).trans (w367541.le.trans ((pow_succ _ _).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show 2 ≤ r 5 by omega)) (by positivity)))))).trans (mul_le_mul (w542220 (y := y) (by omega))
      (mul_le_mul v1 (w420102 cn m) (w y) w338283.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (w y)) w338283.le)
  refine le_of_sq_le_sq ((one_pow 2).trans_le (v2.trans ?_)) (mul_nonneg w338283.le (norm_nonneg _))
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right ((w018514 (by omega)).trans (le_self_pow₀ w159653 two_ne_zero)) (sq_nonneg _)
theorem v885041 (g : w265480 F) (nm : w451509 F S) (hk : w678707 F S) (w302158 : w176990 F) (w144888 : w190024 F) (c1 : w240050 F) (co : w731612 F) (sz : w226213 F) : w245590 (w733626 F) S :=
  fun D R _ s l => w966905 cn (r := fun j => F^[j] R) (v512875 g s) (w298627 g l) (nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩)
    (fun j => w139441.at hk g s j (j + 1)) (w302158.at g s 5 6) (w144888 D R _ s le_rfl) (fun j => c1.at g s j (j + 1)) (co.at g s 0 6) (sz.at g s 0 5).2.1
end w399838.w276988.w241185
