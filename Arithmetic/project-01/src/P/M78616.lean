import P.M10557
import P.M71594
import P.M44587

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : v818345 ν} {κ : ℂ}

omit [DecidableEq ν] in
theorem w649072 (t : ℝ) : ‖ex t‖ = 1 := by simp [w929164]

theorem v818345.w643928.w911380 (h : T.w643928 Ω W κ) (c a : V ν) : v159054 1 c (w385834 Ω) a =
    κ * ex (sym (v422919 2 T.w755921) (T.map c)) * v159054 1 (T.map c + v422919 2 T.w755921) (w385834 W) (T.map a) := by
  rw [v159054, h.2.2, v159054, v159054, map_add, add_assoc, ← T.sym_map, w561525.w728276, w561525.w668331]
  simp only [ofReal_one, one_mul, ofReal_add, w561525.w958366]
  ring

theorem w911604 (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem v818345.w643928.w008413 (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      w324956 Ω c = (κ * ex (sym (v422919 2 T.w755921) (T.map c))) • w324956 W (T.map c + v422919 2 T.w755921) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [w911604 A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.w911380 c 0
    simp only [v159054, map_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, w561525.w287139, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, w722466 w976298.1, w722466 hW.1, this, sym]
  | some j =>
    obtain ⟨P, hP⟩ := w976298.w867373
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := w933000 w976298 c a
    have h2 := (w933000 hW (T.map c + v422919 2 T.w755921) (T.map a)).const_mul
      (κ * ex (sym (v422919 2 T.w755921) (T.map c)))
    simp only [h.w911380 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem v818345.w484661 (T : v818345 ν) :
    ∃ γ : w618230 ν, ∀ Ω W κ, w421579 Ω → w421579 W → T.w643928 Ω W κ → γ.w891620 Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (v422919 n l) = v422919 n l' := fun n l =>
    (T.w127640 l).imp fun l' e => by rw [v422919, v422919, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (v422919 2 T.w755921)),
    fun a => ex (sym (v422919 2 T.w755921) (T.map a)), fun n a a' => ?_, ⟨T.w755921, by simp⟩,
    fun a => w649072 _, fun M l _ => ?_⟩, fun Ω W κ w976298 hW h => ⟨κ, h.1, fun a => ?_, fun A => ?_⟩⟩
  · simp only [v154270, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.w014816 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, v422919, v422919, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, v422919, v422919, w561525.w370283, w561525.w542873, w561525.w319795, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.w755921.1 ⬝ᵥ l'.2 - T.w755921.2 ⬝ᵥ l'.1)]
    generalize T.w755921.1 ⬝ᵥ l'.2 - T.w755921.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, v159054, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.w008413 w976298 hW
    have e : (of fun i j => w324956 Ω (A i) j) = of (fun i j => (κ * ex (sym (v422919 2 T.w755921) (T.map (A i)))) *
        ((of fun i j => w324956 W (T.map (A i) + v422919 2 T.w755921) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [v615937, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, v615937]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem v818345.w643928.w777856 (h : T.w643928 Ω W κ) (c : V ν) : ∃ a, ‖w385834 Ω a‖ = ‖κ‖ * ‖w385834 W c‖ := by
  refine ⟨T.map.symm (c - v422919 2 T.w755921), ?_⟩
  rw [h.2.2, v159054, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    w649072, one_mul]

end w595962
