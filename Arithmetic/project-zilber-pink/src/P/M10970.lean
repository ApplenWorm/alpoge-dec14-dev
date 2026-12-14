import P.M94434
import P.M79974
import P.M36573
import P.M17692

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w541884
open Matrix w581521 w581521.L w581521.w063846 Filter
open w463310 (w949970 w272269 w394210 w906350 w414867)
open w810138 (w536605 w163463)
open w060607 renaming w857491 → q

section
variable {n x : ℕ} {M N Y : w427199 n ℤ} (l : n ≤ x)
include l
theorem v409239 (h : ∀ i j, |M i j| ≤ x) : |M.det| ≤ (q (q x) : ℕ) := by
  refine (det_le (abv := AbsoluteValue.abs) h).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast w060607.v904578 ((Nat.factorial_le l).trans (w060607.w414567 x)) (w060607.v049081 (by omega) (by omega))
theorem w222759 (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |(M * N) i j| ≤ (q (q x) : ℕ) :=
  (w463310.v904578 u v i j).trans (Nat.cast_le.2 (w060607.v904578 (l.trans (w060607.w962675 x)) (w060607.v904578 le_rfl le_rfl)))
theorem w130284 : (2 * x + 1) ^ (n * n) ≤ q (q x) := w060607.v049081 (by nlinarith [w060607.v032406 x]) ((w060607.v904578 l l).trans (by omega))
theorem on (i j) : |(1 : w427199 n ℤ) i j| ≤ x := by
  have := i.pos
  rw [one_apply]
  split_ifs <;> simp <;> omega
theorem w333840 (e : Y * N = M) (d : N.det ≠ 0) (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |Y i j| ≤ (q^[4] x : ℕ) := by
  have a : ∀ i j, |N.adjugate i j| ≤ (q (q x) : ℕ) := fun i j => by
    rw [adjugate_apply]
    refine v409239 l fun r s => ?_
    rw [updateRow_apply]
    split_ifs
    · simpa only [one_apply, Pi.single_apply] using on l s i
    · exact v r s
  have := w222759 (l.trans (w060607.w180749 2 x)) (fun i j => (u i j).trans (Nat.cast_le.2 (w060607.w180749 2 x))) a i j
  rw [← e, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans this
end

variable {D : w063846} {γ : w473129 D.n}
theorem w601501 (γ : w473129 D.n) (y) : v089970 γ⁻¹ (v089970 γ y) = y := by rw [← v286093.w963817, inv_mul_cancel, v286093.v834731]
theorem inj (γ : w473129 D.n) : Function.Injective (v089970 γ) := Function.LeftInverse.injective (w601501 γ)
theorem small (sg : w820545) {R : ℕ} {P y} (b : w524132 R) (n : D.n ≤ R) (p : w421579 R P) (a : w323984 D.L D.y₀ γ) (h : D.v035323 P (1 / R) y)
    (k : w987681 R (v089970 γ y)) : w421579 (q^[10] (A 2 R)) γ := by
  obtain ⟨-, P₀, d, s, χ', w'⟩ := k
  obtain ⟨-, χ, w⟩ := w399838.F.w226393.w136935 a h
  have un : ∀ g : w473129 D.n, |g.1.det| = 1 := fun g => Int.isUnit_iff_abs_eq.1 (isUnits_det_units g)
  obtain ⟨U, hU⟩ : ∃ U, U = (γ * P)⁻¹.1 * P₀ := ⟨_, rfl⟩
  have e : (γ * P).1 * U = P₀ := by rw [hU, ← mul_assoc, Units.mul_inv, one_mul]
  have w116464 : |U.det| = |P₀.det| := by rw [hU, det_mul, abs_mul, un, one_mul]
  have r : R ≤ A 1 R := w693945.v381367 le_rfl
  have r2 : R ≤ A 2 R := w693945.v381367 le_rfl
  have c : 1 / (A 1 R : ℝ) ≤ 1 / R := one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) b)) (Nat.cast_le.2 r)
  have u := sg _ (A 1 R) _ U χ χ' (b.trans r) (n.trans r) (abs_ne_zero.1 (w116464 ▸ abs_ne_zero.2 d))
    (w116464 ▸ (v409239 n s).trans (Nat.cast_le.2 (w060607.w461592 (k := 2) b))) (w949970 w c) (by
      have : w163463 P₀ = w656176 ℝ (γ * P) * w163463 U := e ▸ Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [this, transpose_mul] at w'
      simpa only [mul_assoc] using w949970 w' c)
  rw [w693945.w400815] at u
  have w570428 := n.trans r2
  have i := w333840 (Y := γ⁻¹.1) (w570428.trans (w060607.w180749 2 _)) (by rw [← e, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]) d
    (w222759 w570428 (fun i j => (p i j).1.trans (Nat.cast_le.2 r2)) u) fun i j => (s i j).trans (Nat.cast_le.2 (r2.trans (w060607.w180749 2 _)))
  have w074350 := w570428.trans (w060607.w180749 6 _)
  exact fun r s => ⟨w333840 w074350 γ.mul_inv (abs_ne_zero.1 (un _ ▸ one_ne_zero)) (on w074350) i r s, (i r s).trans (Nat.cast_le.2 (w060607.w180749 4 _))⟩

theorem w990904 (a : w323984 D.L D.y₀ γ) {v y} (h : D.w746031 v y) : D.w746031 (w656176 ℂ γ * v * w656176 ℂ γ⁻¹) (v089970 γ y) := by
  have e : D.w046811 (v089970 γ y) = w656176 ℂ γ * D.w046811 y * w656176 ℂ γ⁻¹ :=
    (congrArg (ad D.L ℂ) (funext fun i => by simp [v337716, v089970, mulVec, dotProduct])).trans (w490301 a (v337716 y))
  have m : ∀ x y, w656176 ℂ γ * x * w656176 ℂ γ⁻¹ * (w656176 ℂ γ * y * w656176 ℂ γ⁻¹) = w656176 ℂ γ * (x * y) * w656176 ℂ γ⁻¹ := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc (w656176 ℂ γ⁻¹), (w619373 γ).2, one_mul]
  have o : ∀ x, 1 - w656176 ℂ γ * x * w656176 ℂ γ⁻¹ = w656176 ℂ γ * (1 - x) * w656176 ℂ γ⁻¹ := fun x => by rw [mul_sub, sub_mul, mul_one, (w619373 γ).1]
  have p : D.pm (v089970 γ y) = w656176 ℂ γ * D.pm y * w656176 ℂ γ⁻¹ := by
    rw [w063846.pm, w063846.pm, e, sq, sq, m]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have l : D.v132842 (v089970 γ y) = w656176 ℂ γ * D.v132842 y * w656176 ℂ γ⁻¹ := by
    rw [w063846.v132842, w063846.v132842, e, sq, sq, m]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨by rw [p, o, m, m, h.1, mul_zero, zero_mul], by rw [l, o, m, m, h.2, mul_zero, zero_mul]⟩
theorem w754461 (ho : v568754.w444342) (a : w323984 D.L D.y₀ γ) {y} (h : D.w676963 y) : D.w676963 fun t => v089970 γ (y t) := by
  refine ⟨fun i => ?_, fun t m => a.2.le ⟨_, h.2.1 t m, rfl⟩, h.2.2.imp fun t m => ⟨m.1, (inj γ).ne m.2⟩⟩
  obtain ⟨φ, d, e⟩ := ((ho D).2.1 (fun y => D.co D.y₀ y i) ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 γ a
  exact (d.comp (differentiableOn_pi.2 h.1) fun t m => ⟨_, h.2.1 t m, rfl⟩).congr fun t m => e _ (h.2.1 t m)
theorem v857391 (tb : w810138.w240694) {n r : ℕ} (g g' : w427199 n ℂ) {w : ℂ → w427199 n ℂ} (h : w810138.w750543 (w536605 w)) (k : w810138.w890648 r (w536605 w)) :
    w810138.w750543 (w536605 fun t => g * w t * g') ∧ w810138.w890648 r (w536605 fun t => g * w t * g') := by
  have h' : ∀ i j, DifferentiableOn ℂ (fun t => w t i j) (Metric.ball 0 1) := fun i j => h (i, j)
  have e : ∀ t p, w536605 (fun t => g * w t * g') t p = ∑ j, (∑ i, g p.1 i * w t i j) * g' j p.2 := fun _ _ => rfl
  have u : w810138.w750543 (w536605 fun t => g * w t * g') := fun p => by
    simp only [e]
    exact .fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ => (h' i j).const_mul (g p.1 i)).mul_const (g' j p.2)
  refine ⟨u, (tb _ _ r _ _ h u k).2 fun p => ?_⟩
  obtain ⟨Q, a⟩ : ∃ Q, ∀ t, w536605 (fun t => g * w t * g') t p = MvPolynomial.eval (w536605 w t) Q :=
    ⟨∑ j, (∑ i, MvPolynomial.C (g p.1 i) * MvPolynomial.X (i, j)) * MvPolynomial.C (g' j p.2), fun t => by
      simp only [e, map_sum, _root_.map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rfl⟩
  exact ⟨Polynomial.X - Polynomial.C Q, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C Q).map _).ne_zero⟩,
    fun t _ => by rw [a]; simp⟩
theorem v382633 {N K Z c : ℕ} {T ε : ℝ} (u : N * K ≤ Z) (k : (1 : ℝ) ≤ K) (t : 0 ≤ T) (e : ε ≤ 1) :
    N • (c * (K * T) ^ ε) ≤ (Z * c : ℕ) * T ^ ε := by
  have w := (Real.rpow_le_rpow_of_exponent_le k e).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (zero_le_one.trans k) t, nsmul_eq_mul, Nat.cast_mul, mul_left_comm (c : ℝ), ← mul_assoc, mul_assoc (Z : ℝ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w N.cast_nonneg).trans (by exact_mod_cast u)) (by positivity)

theorem w521494 (lv : w581521.F.w249175) (ho : v568754.w444342) (tb : w810138.w240694) (sg : w820545) : w931662 := by
  intro D M κ _ θ 𝒯 _ _ B R 𝔉 c P b n p h cn δ e W e0 w333408 T S v T1 hS hc
  classical
  have w109143 : ∀ {γ}, γ ∈ D.w499190 M → w323984 D.L D.y₀ γ := fun m => (((lv D M).1 _).1 m).1
  have w990987 : ∀ γ ∈ D.w499190 M, ∀ y ∈ W, v089970 γ y ∈ W := by
    obtain ⟨𝒢, f, rfl⟩ := w333408
    intro γ m y u
    have x : v089970 γ y ∈ D.X := (w109143 m).2.le ⟨_, u.1, rfl⟩
    obtain ⟨s, -, z⟩ := (B.sep y u.1 _ x).2 ⟨γ, m, rfl⟩
    exact ⟨x, fun Q k => let ⟨⟨_, _, j⟩, _⟩ := f Q k; by rw [z, w399838.B.w938593.w481299 j, u.2 Q k, mul_zero]⟩
  obtain ⟨a, w173738, a3, k⟩ : ∃ a, D.n ≤ a ∧ q^[3] a ≤ A 3 R ∧ ∀ y, D.v035323 P (1 / R) y → ∃ γ ∈ D.w499190 M, 𝔉 (v089970 γ y) ∧ w421579 a γ :=
    ⟨_, (w693945.v381367 n).trans (w060607.w180749 10 _), (Function.iterate_add_apply q 3 10 _).ge.trans
      ((w060607.w461592 (b.trans (w693945.v381367 le_rfl)) (by decide)).trans_eq w693945.w400815),
      fun y r => (h y r.1).imp fun γ u => ⟨u.1, u.2.1, small sg b n p (w109143 u.1) r u.2.2⟩⟩
  choose! γ g1 g2 w731638 using k
  obtain ⟨G, w979360, G2⟩ := w414867 D.n a
  have K1 : (1 : ℝ) ≤ (q (q a) : ℕ) := Nat.one_le_cast.2 (w060607.v049081 (a := 1) (b := 0) (Nat.le_add_left 1 _) (Nat.zero_le _))
  have w744651 := zero_le_one.trans T1
  obtain ⟨g, w894435, hg⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := G.filter (· ∈ D.w499190 M)) (f := γ)
    (b := c δ e * ((q (q a) : ℕ) * T) ^ (1 / (e : ℝ)))
    (fun p m => Finset.mem_filter.2 ⟨(G2 _).2 (w731638 p (hS p m).2.1), g1 p (hS p m).2.1⟩) ((v382633 ((w060607.v904578 ((G.card_filter_le _).trans (w979360.trans (w130284 w173738))) le_rfl).trans a3) K1 w744651
      ((div_le_one (Nat.cast_pos.2 e0)).2 (Nat.one_le_cast.2 e0))).trans_lt hc)
  obtain ⟨s, m⟩ := Finset.mem_filter.1 w894435
  rw [G2] at s
  have mp : ∀ u : w427199 D.n ℤ, (g.1 * u * g⁻¹.1).map (Int.cast : ℤ → ℂ) = w656176 ℂ g * u.map Int.cast * w656176 ℂ g⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℂ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℂ)))
  obtain ⟨_, m1, _, w066881, y, w, ar, hw, w253539, w579066, r1, w374330⟩ := cn δ e W e0 w333408 _ ((S.filter (γ · = g)).image (v089970 g))
    (fun z => g.1 * v (v089970 g⁻¹ z) * g⁻¹.1) (one_le_mul_of_one_le_of_one_le K1 T1) (fun z u => by
      obtain ⟨z, u', rfl⟩ := Finset.mem_image.1 u
      obtain ⟨o, o'⟩ := Finset.mem_filter.1 u'
      obtain ⟨h1, h2, h3, h4⟩ := hS z o
      rw [w601501, mp]
      refine ⟨w990987 _ m z h1, o' ▸ g2 z h2, w990904 (w109143 m) h3, fun i j => ?_⟩
      have := w463310.v904578 (w463310.v904578 (fun i j => (s i j).1) (N := v z) (b := ⌊T⌋₊) fun i j => by
        rw [Int.natCast_floor_eq_floor w744651, Int.le_floor]
        exact_mod_cast h4 i j) (fun i j => (s i j).2) i j
      have x : D.n * (D.n * (a * ⌊T⌋₊) * a) ≤ q (q a) * ⌊T⌋₊ :=
        le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (w060607.v904578 (w060607.v904578 w173738 le_rfl) (w060607.v904578 w173738 le_rfl)))
      exact le_trans (by exact_mod_cast this.trans (Nat.cast_le.2 x)) (mul_le_mul_of_nonneg_left (Nat.floor_le w744651) (Nat.cast_nonneg _)))
    (by rwa [Finset.card_image_of_injective _ (inj g)])
  obtain ⟨z, u, rfl⟩ := Finset.mem_image.1 m1
  obtain ⟨z', u', rfl⟩ := Finset.mem_image.1 w066881
  have r := v857391 tb (w656176 ℂ g⁻¹) (w656176 ℂ g⁻¹⁻¹) hw r1
  refine ⟨z, (Finset.mem_filter.1 u).1, z', (Finset.mem_filter.1 u').1, _, _, w754461 ho (w109143 (inv_mem m)) ar, r.1, by rw [w253539, w601501], ?_, r.2,
    fun t o => ⟨w990987 _ (inv_mem m) _ (w374330 t o).1, w990904 (w109143 (inv_mem m)) (w374330 t o).2⟩⟩
  rw [w579066, w601501, mp, ← mul_assoc, ← mul_assoc, (w619373 g).2, one_mul, mul_assoc, (w619373 g⁻¹).1, mul_one]

theorem w811648 (lv : w581521.F.w249175) (idx : v568754.w950072) : w629973 := fun w504903 li ge a0 re w222901 D C M M0 w654583 => by
  obtain ⟨s, ζ, i⟩ := a0 D M _ _ _ M0 w654583 (C.base M M0 w654583).1
  obtain ⟨c, PP, c0, r⟩ := w399838.F.w226393.w526900 lv re idx D M M0
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨_, g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨w747348, -⟩, w583709, w462446, w810668⟩ := (g.and (i.and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, w421579 b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le w462446
  choose E e using fun P => w222901 D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (v023688 (w733626 F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, w560602⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun _ k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (w560602 P m) (sq_nonneg _)), k.2⟩,
      w394210 (w504903 D M _ _ _ M0 w654583 (C.base M M0 w654583).1 s ζ F b f w747348 w583709 P (w810668 P m)) (w906350 a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, w272269 w ((one_div_le p c0).2 w462446)⟩

end w399838.v999912.w541884
