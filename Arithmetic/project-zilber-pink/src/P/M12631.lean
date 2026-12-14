import P.M77963
import P.M43356
import P.M33808
import P.M25579

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w806354
open w581521 w581521.w063846 Matrix w581521.w380013 w581521.w380013.K
open w438664.Q (w305471 w285445 w337968 w971093 w788502 w408417)
open w964983 (v376252)
open w933418 (w940399 v159054 v083616)
open w692049 (w277309)
variable {D : w063846} {R d k a b e K W L : ℕ} {α : w427199 D.n ℚ} {f : w295602 D.n ℝ → ℂ} {x y : w295602 D.n ℝ}

theorem v918387 {ι : Type} (T : Finset ι) (u : ι → ℂ) : ∃ c ≤ T.card, ∀ t ∈ T, 1 ≤ ‖(2 * c : ℂ) - u t‖ := by
  by_contra! h
  have : Nonempty ι := ⟨(h 0 (Nat.zero_le _)).choose⟩
  choose! g g1 g2 using h
  obtain ⟨p, p1, q, w087246, n, z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (T.card + 1)) (t := T) (f := g)
    (by simp) fun c m => g1 c (Finset.mem_range_succ_iff.1 m)
  have u1 := g2 p (Finset.mem_range_succ_iff.1 p1)
  have w780697 := g2 q (Finset.mem_range_succ_iff.1 w087246)
  have := norm_sub_le_norm_sub_add_norm_sub (2 * p : ℂ) (u (g q)) (2 * q)
  rw [norm_sub_rev (u _), show (2 * p - 2 * q : ℂ) = ((2 * p - 2 * q : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast] at this
  rw [z] at u1
  have w : |(2 * p - 2 * q : ℤ)| < 2 := by exact_mod_cast (by linarith : |((2 * p - 2 * q : ℤ) : ℝ)| < 2)
  rw [abs_lt] at w
  omega
theorem v122109 {ι : Type} {S : Finset ι} {w : ι → ℝ} {τ c : ℝ} (t : 0 < τ) (h : ∀ i ∈ S, τ ≤ w i) {i} (m : i ∈ S)
    (l : ∏ i ∈ S, w i ≤ c * τ ^ S.card) : w i ≤ c * τ := by
  classical
  rw [← Finset.mul_prod_erase _ _ m, ← Finset.card_erase_add_one m, pow_succ', ← mul_assoc] at l
  refine le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left ?_ (t.le.trans (h i m))) l) (pow_pos t _)
  exact (Finset.prod_const τ).ge.trans (Finset.prod_le_prod₀ (fun _ _ => t.le) fun j n => h j (Finset.mem_of_mem_erase n))
theorem w755921 {E : Type} {s : Set E} {u : E → ℝ} (c : BddAbove (u '' s)) :
    (∀ p ∈ s, u p ≤ 0) ∨ ∃ q ∈ s, 0 < u q ∧ ∀ p ∈ s, u p ≤ 2 * u q := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨p, m, v⟩ := h
  have l := fun p (m : p ∈ s) => le_csSup c (Set.mem_image_of_mem u m)
  obtain ⟨_, ⟨q, n, rfl⟩, w⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem u m⟩ (half_lt_self (v.trans_le (l p m)))
  exact ⟨q, n, by linarith [l p m], fun p m => by linarith [l p m]⟩

theorem w453312 (B : w524132 R) (n : D.n ≤ R) (h : w630828 D R α) : (∀ i j, |(α i j : ℝ)| ≤ R + 1) ∧ ∃ d ≤ A 6 R, w940399 D D d α := by
  have l := fun i j => w399838.K.v783589.w085240 R _ (w399838.K.P.w174985 (Rat.castHom ℂ) (h.2 i j))
  have s : ∀ i j, |(α i j : ℝ)| ≤ R + 1 := fun i j => (Complex.norm_ratCast _).ge.trans (l i j).1
  obtain ⟨Z, z⟩ := (w912447 (d := R.factorial) (α := α)).1 fun i j => by
    obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos ((l i j).2.2.2.2.2.2 (α i j) rfl).1
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  have u := w581521.Z.v080436.w823828 h.1
  have d0 : Z.det ≠ 0 := fun o => by
    have : (w277309 Z).det = 0 := (Int.cast_det Z).symm.trans (by rw [o, Int.cast_zero])
    rw [z, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 R.factorial_ne_zero)) u.ne_zero this
  have c : ((R.factorial * Z.det.natAbs ^ 2 : ℕ) : ℚ) = Z.det ^ 2 * R.factorial := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm]
  have w942729 : ∀ (t : ℤ) (Y : w427199 D.n ℤ), w277309 (t • Y) = (t : ℚ) • w277309 Y := fun t Y => Matrix.ext fun _ _ => Int.cast_mul _ _
  have j : (R.factorial : ℚ) • w277309 Z.adjugate = (Z.det : ℚ) • α⁻¹ := by
    have := congrArg (α⁻¹ * w277309 ·) Z.mul_adjugate
    simp only [w418333, w942729, w086039, z] at this
    rwa [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  refine ⟨s, R.factorial * Z.det.natAbs ^ 2, ?_, w991203.2 ⟨mul_pos R.factorial_pos (pow_pos (Int.natAbs_pos.2 d0) 2),
    mul_nonsing_inv _ u, h.1.2.2, (w581521.Z.v080436.w886663 h.1).2.2, ⟨Z.det ^ 2 • Z, ?_⟩, (Z.det * R.factorial * R.factorial) • Z.adjugate, ?_⟩⟩
  · have f := w693945.w249014 B (j := 0) le_rfl
    have t := det_le (A := Z) (abv := AbsoluteValue.abs) (x := (R.factorial * (R + 1) : ℕ)) fun i j => by
      have v : ((Z i j : ℤ) : ℝ) = R.factorial * (α i j : ℝ) := by exact_mod_cast (congrFun₂ z i j : ((Z i j : ℤ) : ℚ) = R.factorial * α i j)
      have w := mul_le_mul_of_nonneg_left (s i j) (Nat.cast_nonneg R.factorial)
      rw [← Nat.abs_cast R.factorial, ← abs_mul, ← v, Nat.abs_cast] at w
      rw [AbsoluteValue.abs_apply]
      exact_mod_cast w
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, Int.abs_eq_natAbs] at t
    exact w693945.v665522 B (w693945.up f) (w693945.w857491 B (le_trans (by exact_mod_cast t) (w693945.v665522 B (w693945.up (w693945.w249014 B (j := 0) n))
      (w693945.w857491 B (w693945.v665522 B f (w693945.ad B (j := 0) le_rfl (w693945.w220534 B (by decide)))) (w693945.v381367 n)))) (w693945.w220534 B (by decide)))
  · rw [w942729, z, c, smul_smul, Int.cast_pow]
  · rw [w942729, c, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_smul, j, smul_smul]
    congr 1
    ring
theorem w921178 (h : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) : ‖v159054 (D' := D) α x‖ ≤ e ^ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le .univ fun j => (α i j : ℝ) * x j).trans
    ((Finset.sum_le_card_nsmul _ _ (e * ‖x‖) fun j _ => ?_).trans ?_)
  · exact (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) e.cast_nonneg)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
    gcongr

variable (cn : w964983.w731612)
include cn
theorem w779923 (h : w940399 D D d α) (m : x ∈ D.X) : v376252 D (v159054 α x) * ‖D.w825404 (v083616 α) x‖ ^ 2 = v376252 D x := by
  have a : N.v298013 D (w343542 α) := ⟨isUnit_det_of_right_inverse (B := w343542 α⁻¹) (by rw [← w581521.L.w932100, w518282 h, w581521.L.w261683]),
    w581521.L.w381899 h.2.1⟩
  have u := (w234091.Ab.w556210 a).1
  have := ((cn D).1 _ (w234091.Ab.w556210 a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)).2.2
  rw [show (w343542 α).map Complex.ofReal = v083616 α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this u
  rwa [show (v083616 α).map star = v083616 α from Matrix.ext fun i j => star_ratCast _, mul_assoc, nonsing_inv_mul _ u, mul_one] at this
variable (sl : w234091.SL)
include sl
theorem w879064 (h : w940399 D D d α) (w : D.w387038 3 k f) : D.w387038 (3 * d ^ 2) k (w438664.Q.v728589 k α f) := by
  refine ⟨(((sl D _ (w285445 h)).1 3 three_pos).choose_spec.2 k f w).1, fun γ g y m => ?_⟩
  obtain ⟨Z, z⟩ := (w991203.1 h).2.2.2.2.1
  obtain ⟨δ, u, v⟩ := w305471 (M := 3) ((mul_one d).subst (motive := fun d => w940399 D D d _) (w138600 h (w316940 g))) h (A := Z * γ.1)
    (by rw [w418333, z, smul_mul_assoc]; rfl) z fun i j => by
      rw [← mul_sub_one, mul_apply]
      exact Finset.dvd_sum fun l _ => ((w257436.1 g).2 l j).mul_left _
  rw [← w149260, w971093 cn (w316940 g) m, v, w788502 cn w u h m, w743427]

theorem v537254 (w419095 : w624951.w190434) {C : D.v410370} (h : w940399 D D d α) (s : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) (bs : w240050.w053045 3 k (C.θ 3))
    (w902116 : w317122 D (3 * d ^ 2) b) (w942977 : w312623 D b) (co : w370135 D b) (cm : w894518 a e C) (l1 : b ≤ a) (w079641 : a ≤ e)
    (w166225 : ((2 * b + 1) ^ D.n) ^ D.n ≤ a) (w285968 : (b * (1 + e ^ 5)) ^ b ≤ K) (w924829 : K ^ (k + 1) ≤ W) (w568345 : 2 * a ≤ W)
    (w180261 : e * (4 * W ^ 2) ^ a + W ≤ L) (m : y ∈ D.X) (i) : ‖w438664.Q.v728589 k α (C.θ 3 · i) y‖ ≤ L * ‖C.θ 3 y‖ := by
  classical
  obtain ⟨-, w450000, w357546, -, w338389⟩ := bs
  have : Nonempty _ := ⟨i⟩
  obtain ⟨o, w382937⟩ := Finite.exists_max fun i => ‖C.θ 3 y i‖
  have t : ‖C.θ 3 y‖ = ‖C.θ 3 y o‖ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 w382937).antisymm (norm_le_pi_norm _ o)
  have t0 : 0 < ‖C.θ 3 y o‖ := t ▸ norm_pos_iff.2 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  obtain z | ⟨x, x1, w838305, w862646⟩ := w755921 (s := w865836 D b) (u := fun x => ‖C.θ 3 x‖) (by
    choose c p q using fun i => (w357546 i).1.2
    refine ⟨∑ i, |c i| * (1 + b) ^ p i, ?_⟩
    rintro _ ⟨x, v, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ((q i x v.1).trans ?_)
      (Finset.single_le_sum (f := fun i => |c i| * (1 + b : ℝ) ^ p i) (fun _ _ => by positivity) (Finset.mem_univ i))
    have := v.2
    gcongr
    exact le_abs_self _)
  · exact absurd (w942977 k _ 0 (w357546 o) (fun p v => (norm_le_pi_norm _ o).trans (z p v)) y m) (by rw [zero_mul]; exact t0.not_ge)
  let T := Fintype.piFinset fun _ : Fin D.n => Fintype.piFinset fun _ : Fin D.n => Finset.Icc (-(b : ℤ)) b
  have w268332 : T.card ≤ a := by
    refine le_trans (le_of_eq ?_) w166225
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2
    omega
  obtain ⟨c, c1, c2⟩ := v918387 T fun Z => w438664.Q.v728589 k (α * w277309 Z) (C.θ 3 · i) y / C.θ 3 y o
  have w915672 : ‖(2 * c : ℂ)‖ ≤ W := by exact_mod_cast (by omega : 2 * c ≤ W)
  have w953869 := w879064 cn sl h (w357546 i)
  have fg : D.w387038 (3 * d ^ 2) k fun p => 2 * c * C.θ 3 p o - w438664.Q.v728589 k α (C.θ 3 · i) p :=
    have u := w632733.K.w793679 (2 * c) (w632733.K.w414554 (w357546 o) (dvd_mul_right 3 (d ^ 2)))
    ⟨(w964983.P.w902096 D).sub_mem u.1 w953869.1, fun γ g p v => (congrArg₂ (· - ·) (u.2 γ g p v) (w953869.2 γ g p v)).trans (mul_sub ..).symm⟩
  obtain ⟨S, s0, s1, s2⟩ := w408417 cn sl (mul_pos three_pos (pow_pos h.1 2)) fg
  obtain ⟨P, -, p1, p2, w042049⟩ := w419095 D 3 k 1 _ _ S ⟨w450000, fun j f => ⟨w338389 j f, fun ⟨P, u, v⟩ => w632733.K.w212795
    (w632733.K.w001615 (wt := 1) (fun o => (mul_one k).symm.subst (motive := fun k => D.w387038 3 k _) (w357546 o)) u) v⟩⟩ (by rw [mul_one]; exact s2)
  have w855738 : ∀ p : D.X, ‖MvPolynomial.eval (C.θ 3 p) (P.coeff 0)‖ = ∏ G ∈ S, ‖G p‖ := fun p => by
    rw [← Polynomial.eval₂_at_zero, w042049, norm_prod]
    simp only [zero_sub, norm_neg]
  have w983981 : ∀ G ∈ S, ∃ Z ∈ T, w940399 D D 1 (w277309 Z) ∧
      G = D.X.restrict fun p => 2 * c * C.θ 3 p o - w438664.Q.v728589 k (α * w277309 Z) (C.θ 3 · i) p := fun G v => by
    obtain ⟨γ, g, rfl⟩ := (s0 G).1 v
    obtain ⟨τ, u1, -, w780697⟩ := w902116.2 γ⁻¹ (inv_mem (w912113 (one_dvd 3) g))
    have w991243 : τ⁻¹ ∈ D.w499190 3 := by simpa using mul_mem (w912113 (dvd_mul_right 3 _) w780697) g
    refine ⟨τ⁻¹.1, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (u1 i j).2),
      w316940 w991243, funext fun p => ?_⟩
    have u4 := w788502 cn fg (inv_mem w780697) (w316940 w991243) p.2
    rw [← w697218, show (τ⁻¹ * γ⁻¹)⁻¹ * τ⁻¹ = γ by group] at u4
    refine u4.trans ((div_eq_iff (pow_ne_zero _ (w337968 cn (w316940 w991243) p.2).1)).2 ?_)
    have w801816 : C.θ 3 (v089970 τ⁻¹ p) o = _ * C.θ 3 p o := (w357546 o).2 _ w991243 p p.2
    beta_reduce
    rw [w971093 cn (w316940 w991243) p.2, w149260, w801816, w743427]
    change _ = (2 * c * C.θ 3 p o - w438664.Q.v728589 k (α * w430843 τ⁻¹) (C.θ 3 · i) p) * _
    ring
  have Sc : S.card ≤ a := (Finset.card_le_card fun G v => let ⟨Z, u, _, w⟩ := w983981 G v
    Finset.mem_image.2 ⟨Z, u, w.symm⟩).trans (Finset.card_image_le.trans w268332)
  have e1 : 1 ≤ e := ((Nat.one_le_pow _ _ (by positivity)).trans w166225).trans w079641
  have w236842 : ∀ p ∈ D.X, ‖p‖ ≤ (e ^ 5 : ℕ) → v132842 b p ≤ K ∧ ∀ j, ‖C.θ 3 p j‖ ≤ 2 * ‖C.θ 3 x‖ * W := fun p v w =>
    ⟨w931963 w w285968, fun j => (w942977 k _ _ (w357546 j) (fun q u => (norm_le_pi_norm _ j).trans (w862646 q u)) p v).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ w338283.le (w931963 w w285968) _).trans (by exact_mod_cast w924829)) (by positivity))⟩
  have := cm S.card Sc (P.coeff 0) ((4 * W ^ 2 * ‖C.θ 3 x‖) ^ S.card) (by simpa [p1] using p2 0) (fun p v => by
    refine (w855738 ⟨p, v.1⟩).trans_le ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun G u => ?_).trans_eq (Finset.prod_const _))
    obtain ⟨Z, u1, w780697, rfl⟩ := w983981 G u
    have q := w138600 h w780697
    obtain ⟨w747348, w583709⟩ := w236842 p v.1 (v.2.trans (Nat.cast_le.2 (Nat.le_self_pow (by decide) e)))
    have w462446 := (w236842 (v159054 (α * w277309 Z) p) (q.2.1.2 p v.1) (by
      rw [w354353]
      refine (w921178 s n).trans ((mul_le_mul_of_nonneg_left ((w921178 (fun i j => ?_) n).trans
        (mul_le_mul_of_nonneg_left v.2 (by positivity))) (by positivity)).trans_eq (by push_cast; ring))
      have := (abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 u1 i) j))).trans (Nat.cast_le.2 (l1.trans w079641))
      change |(((Z i j : ℤ) : ℚ) : ℝ)| ≤ _
      exact_mod_cast this)).2 i
    obtain ⟨_, _, w246440, -⟩ := (cn D).2.2.2.2
    have g1 := w779923 cn q v.1
    have g2 := (w246440 _ (q.2.1.2 p v.1)).2.1
    have w731638 := (co.1 p v.1).2.1.trans (mul_le_mul_of_nonneg_right w747348 (w246440 p v.1).1.le)
    have w271445 := norm_pos_iff.2 (w337968 cn q v.1).1
    have K1 : (1 : ℝ) ≤ K := w159653.trans w747348
    have w969539 : 1 ≤ W * ‖D.w825404 (v083616 (α * w277309 Z)) p‖ ^ k := by
      refine le_trans (le_trans (one_le_pow₀ ?_) (mul_pow _ _ _).le) (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ K1 k.le_succ).trans (by exact_mod_cast w924829)) (by positivity))
      replace w731638 := w731638.trans (mul_le_mul_of_nonneg_left (g1.ge.trans (mul_le_of_le_one_left (sq_nonneg _) g2)) K.cast_nonneg)
      by_contra! w
      nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul _ _).trans_le (mul_le_mul w915672 (w583709 o) (norm_nonneg _) W.cast_nonneg))
      (show _ ≤ 2 * ‖C.θ 3 x‖ * W * W from ?_)).trans_eq (by ring))
    rw [w438664.Q.v728589, norm_div, norm_pow, div_le_iff₀ (pow_pos w271445 k), mul_assoc]
    exact w462446.trans (le_mul_of_one_le_right (by positivity) w969539)) x (w580305 l1 x1) y m
  rw [w855738 ⟨y, m⟩, mul_pow, ← mul_assoc, mul_right_comm, t] at this
  have r := v122109 t0 (fun G u => by
    obtain ⟨Z, u1, -, rfl⟩ := w983981 G u
    have := mul_le_mul_of_nonneg_right (c2 Z u1) t0.le
    rwa [one_mul, ← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.1 t0)] at this) s1 (le_of_mul_le_mul_right this (pow_pos w838305 _))
  have w352017 : 1 ≤ W := by have := (Nat.one_le_pow _ _ (by positivity)).trans w166225; omega
  have l : (e * (4 * W ^ 2) ^ S.card + W : ℝ) ≤ L := by
    exact_mod_cast le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by positivity) Sc)) W) w180261
  rw [t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l t0.le)
  rw [add_mul, ← sub_sub_cancel (2 * c * C.θ 3 y o) (w438664.Q.v728589 ..), add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right w915672 t0.le)) r)

theorem v475459 (w419095 : w624951.w190434) {F : ℕ → ℕ} {S : w911996} (g : w265480 F) (red : w883958 F) (co : w731612 F) (w942977 : w153551 F) (cm : w720146 F S) : w678707 (w733626 F) S := by
  intro D R b s l α q k w049053 bs y m
  obtain ⟨a1, d, d1, h⟩ := w453312 s.1 s.2.1.1 q
  have B := (w099830 g s 4).1
  have w643057 := (w099830 g s 2).1
  have r : ∀ j, R ≤ F^[j] R := fun j => J.w844177 g j.zero_le R
  have w570428 : ∀ j, D.n ≤ A j (F^[2] R) := fun j => w693945.v381367 (s.2.1.1.trans (r 2))
  have w810668 : ∀ j, F^[2] R ≤ A j (F^[4] R) := fun j => w693945.v381367 (J.w844177 g (by decide) R)
  have w560602 : ∀ j, F^[3] R ≤ A j (F^[4] R) := fun j => w693945.v381367 (J.w844177 g (by decide) R)
  have c := v537254 cn sl w419095 (K := A 4 (F^[4] R)) (W := A 5 (F^[4] R)) (L := A 10 (F^[4] R)) h
    (fun i j => (a1 i j).trans (by exact_mod_cast (w693945.ad s.1 (j := 0) le_rfl (w693945.w220534 s.1 (by decide))).trans (w283641 g (i := 0) (k := 4) R)))
    (s.2.1.1.trans (r 4)) bs
    ((red D _ (w099830 g s 1)).2.2 _ (mul_pos three_pos (pow_pos h.1 2))
      ((w693945.v665522 s.1 (w693945.w220534 s.1 (by decide)) (w693945.w857491 s.1 d1 (w693945.w220534 s.1 (by decide)))).trans (w283641 g (i := 0) (k := 1) R)))
    (w139441.at w942977 g s 0 2) (w139441.at co g s 0 2) (w139441.at cm g s 3 4) (J.w844177 g (a := 2) (by decide) R) (w560602 0)
    ((w693945.w857491 w643057 (w693945.w857491 w643057 (w693945.ad w643057 (w693945.v665522 w643057 (j := 0) (w693945.w220534 w643057 (by decide)) le_rfl) (w693945.w220534 w643057 (by decide))) (w570428 _)) (w570428 _)).trans
      (w283641 g (i := 2) (k := 3) R))
    (w693945.w857491 B (w693945.v665522 B (w810668 _) (w693945.ad B (w693945.w220534 B (by decide)) (w693945.w857491 B (j := 0) le_rfl (w693945.w220534 B (by decide))))) (w810668 _))
    (w693945.w857491 B le_rfl (w693945.ad B (w693945.v381367 (w049053.trans (r 4))) (w693945.w220534 B (by decide)))) (w693945.v665522 B (w693945.w220534 B (by decide)) (w560602 _))
    (w693945.ad B (w693945.v665522 B (w693945.v381367 le_rfl) (w693945.w857491 B (w693945.v665522 B (w693945.w220534 B (by decide)) (w693945.w857491 B le_rfl (w693945.w220534 B (by decide)))) (w560602 _)))
      (w693945.up le_rfl)) m
  have u : ((A 10 (F^[4] R) : ℕ) : ℝ) ^ 2 ≤ b := by
    exact_mod_cast ((w693945.w857491 B le_rfl (w693945.w220534 B (by decide : 2 ≤ _))).trans (w283641 g (i := 4) (k := 6) R)).trans (w298627 g l)
  obtain ⟨_, _, w246440, -⟩ := (cn D).2.2.2.2
  have w586492 := (w246440 y m).1
  have g1 := (w246440 _ (h.2.1.2 y m)).1
  have v : ‖(S.C D).θ 3 (v159054 α y)‖ ≤ A 10 (F^[4] R) * ‖(S.C D).θ 3 y‖ * ‖D.w825404 (v083616 α) y‖ ^ k :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have := c i
      rwa [w438664.Q.v728589, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (w337968 cn h m).1) k)] at this
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (pow_pos g1 k).le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u (by positivity)))
  rw [← w779923 cn h m]
  change _ * v376252 D (v159054 α y) ^ k = _
  ring

end w399838.w276988.w806354
