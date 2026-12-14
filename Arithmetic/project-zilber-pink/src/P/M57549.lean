import P.M16444
import P.M44642
import P.M15206
import P.M14512

set_option autoImplicit false
noncomputable section
namespace w399838.w814828
open Matrix Finset w581521 w581521.w380013 w581521.w438664 w581521.w438664.w442963

theorem w988202 {X : ℝ} (h : 2 ≤ X) {a b c : ℕ} (e : a + b ≤ c) : a * X ^ b + 1 ≤ X ^ c :=
  (w857491 h a b).trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem v929462 {X : ℝ} (h : 2 ≤ X) {m c : ℕ} (e : m ≤ c) : m + 1 ≤ X ^ c := by simpa using w988202 h (a := m) (b := 0) e
theorem Q.v651521 {X : ℝ} (h : 2 ≤ X) {m j b c : ℕ} {z} (u : Q m (X ^ b) j z) (e : (2 * m + 3) ^ j + b ≤ c) : w630828 (X ^ c) z :=
  w831427 u (by have := w988202 h e; push_cast at this; linarith)
theorem Q.v376620 {X : ℝ} (h : 2 ≤ X) {m b c : ℕ} {z} (u : w630828 (X ^ b) z) (e : b ≤ c) : Q m (X ^ c) 0 z :=
  w831427 u (by rw [pow_zero, one_mul]; exact pow_le_pow_right₀ (by linarith) e)
theorem w718058 {R : ℕ} {z : ℂ} (h : w123946 R z) : w630828 (R + 1) z := by
  obtain ⟨P, p0, -, c, e⟩ := h
  refine w645027 ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 p0) (fun i => ?_) ((Polynomial.eval_map_algebraMap P z).trans e)
  rw [Polynomial.coeff_map]
  refine ⟨isIntegral_algebraMap, fun σ => ?_⟩
  rw [eq_intCast, map_intCast, Complex.norm_intCast]
  have : |(P.coeff i : ℝ)| ≤ R := by exact_mod_cast c i
  linarith [Real.add_one_le_exp (R : ℝ)]
theorem n746359 {R : ℕ} (b : w524132 R) : R + 1 ≤ 2 ^ R ^ 3 ∧ 2 ^ R ^ 3 ≤ 2 ^ R ^ 7 ∧ 4 * 2 ^ R ^ 7 ≤ A 1 R :=
  ⟨(w039484 b).1, (w039484 b).2.1, (w039484 b).2.2.trans (w399838.N.w641148 R)⟩
theorem w284459 (k R : ℕ) : 2 * A k R ≤ A (k + 1) R := ((w263080 _).trans (w399838.N.w641148 _)).trans_eq (Function.iterate_succ_apply' _ k R).symm
theorem w813388 (R : ℕ) : Monotone (A · R) := monotone_nat_of_le_succ fun k => (Nat.le_mul_of_pos_left _ two_pos).trans (w284459 k R)
theorem w039537 : w275361 := fun σ τ _ _ R x z X b c h hx w022064 i => by
  obtain ⟨P, w603763, e, t, n⟩ := w022064 (i, ())
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, w080042⟩ := n746359 b
  have := w069397 b
  have F := w988356 (v929462 h (le_refl (2 ^ R ^ 3)))
  have U := w790612 (σ := Unit) (k := R + 1) F (w098041 b (by omega) le_rfl)
  let y : σ × Unit ⊕ Unit → Polynomial ℂ := Sum.elim (fun a => .C (x a.1)) fun _ => .X
  have ev : ∀ t, (P.eval₂ Polynomial.C y).eval t = w399838.ev (x, t) P := fun t =>
    (MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) _ _ _).trans (MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ => Polynomial.eval_C)
      (funext (Sum.forall.2 ⟨fun _ => Polynomial.eval_C, fun _ => Polynomial.eval_X⟩)) rfl)
  have k := U.ev (j := 0) (PowerSeries.C (R := ℂ)) (x := Polynomial.coeToPowerSeries.ringHom ∘ y) w603763.1 (w098041 b le_rfl (by
    simpa [v405338.ι] using c)) (fun μ => w513931 F 0 (.v376620 h (w831427 (w718058 (w603763.2 μ)) (v929462 h le_rfl)) (by omega))) (Sum.forall.2
      ⟨fun a => (congrArg (T _ _ _) (Polynomial.coe_C (x a.1))).mpr (w513931 F 0 (.v376620 (b := 1) h ((pow_one X).symm ▸ hx _) (by omega))),
        fun _ => (congrArg (T _ _ _) Polynomial.coe_X).mpr (w513931 F _ F.v122109)⟩)
  rw [← show Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C = PowerSeries.C from RingHom.ext Polynomial.coe_C,
    ← MvPolynomial.eval₂_comp_left] at k
  have n1 := v952775 b le_rfl (show 2 * (0 + 2 * R + 1) ≤ R ^ 3 by omega)
  refine w831427 (v485831 (P := P.eval₂ Polynomial.C y) (n := R + 1) (fun q => n (by rw [← ev, q, Polynomial.eval_zero])) (Nat.lt_succ_of_le
    ((MvPolynomial.aeval_natDegree_le P w603763.1 y (Sum.forall.2 ⟨fun _ => (Polynomial.natDegree_C _).trans_le zero_le_one,
      fun _ => Polynomial.natDegree_X_le⟩)).trans_eq (mul_one R))) (fun l => (congrArg (w630828 _) (Polynomial.coeff_coe _ l.1)).mp
        ((k _ ((Finsupp.degree_single _ _).trans_lt l.2)).v651521 h le_rfl))
    ((ev _).trans e)) (w988202 h ?_)
  omega
theorem w500984 (w715738 : w188430) : w018287 := fun D C s K N g R fd b c w942729 d J ⟨n, υ, _, w044465, _, _, w160708, pr⟩ _ l X x ψ W h _ f hf i ν e => by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, w080042⟩ := n746359 b
  have := w069397 b
  have n1 := v952775 b le_rfl (show 2 * ((J + 2) * (2 * R + 13)) ≤ R ^ 3 by
    have := Nat.mul_le_mul (show J + 2 ≤ 3 * R by omega) (show 2 * R + 13 ≤ 3 * R by omega)
    rw [mul_mul_mul_comm] at this; omega)
  have : A 1 R ≤ A 4 R ∧ A 4 R ≤ A 5 R ∧ 2 * A 5 R ≤ A 7 R := ⟨w813388 R (by omega), w813388 R (by omega), (w284459 5 R).trans (w813388 R (by omega))⟩
  refine (w135895 (J := J) (w988356 (v929462 h (show 2 ^ R ^ 3 ≤ A 5 R by omega))) (fun _ _ => w990563) ⟨by have := w942729.1; omega, fun i a b =>
    s.hH.2.1 ▸ (w942729.2 i a b).trans (by omega)⟩ ((Nat.factorial_le_pow _).trans (w098041 b (w942729.1.trans R.le_succ) (w942729.1.trans R.le_succ)))
    (w098041 b (by omega) (by omega)) (w098041 b le_rfl (by have := w044465.1; rw [Fintype.card_fin] at this; omega)) w942729.1 (by omega) (fun _ => id) pr f
    (fun i => .v376620 h (w039537 _ _ (A 4 R) _ _ X (show 65536 ≤ _ by omega) (by rw [Fintype.card_fin]; omega) h (fun j => (congrArg (w630828 X) (f.pt.1 _)).mp (hf j 0 (by simp)))
      (w715738 D C s K N g R fd b c w942729 n υ w044465 w160708 x) i) (Function.iterate_add_apply _ 1 4 R).ge)
    (fun j ν l => .v376620 (b := 1) h ((pow_one X).symm ▸ hf j ν (by omega)) (by omega)) i ν (by omega)).v651521 h (by omega)
theorem w917740 (s : w681938) (d R : ℕ) (b : w524132 R) (w942729 : v721114 s.s.L R) (X : ℝ) (W : w295602 s.s.N (MvPowerSeries (Fin d) ℂ)) (h : 2 ≤ X)
    (u : ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 X ((W i).coeff ν)) : (∀ i j, w630828 (X ^ A 1 R) (M₁ W i j)) ∧ ∀ i j, w630828 (X ^ A 1 R) (M₂ W i j) := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, w080042⟩ := n746359 b
  have := w069397 b
  have n1 := v952775 (m := R) b (by omega) (show 18 ≤ R ^ 3 by omega)
  exact (small (w988356 (v929462 h (le_refl R))) (fun _ _ => w990563) ⟨w942729.1, s.hH.2.1 ▸ w942729.2⟩ (by omega) fun i ν l =>
    .v376620 (b := 1) h ((pow_one X).symm ▸ u i ν (by omega)) (by omega)).imp (fun k i j => (k i j).v651521 h (by omega)) fun k i j => (k i j).v651521 h (by omega)

end w399838.w814828
