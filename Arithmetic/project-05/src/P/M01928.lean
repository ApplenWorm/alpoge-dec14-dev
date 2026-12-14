import P.M94179
import P.M00521

section

open w403962.w732699
namespace w595962

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : v818345 ν} {κ : ℂ}

theorem v818345.w643928.w393718 (h : T.w643928 Ω W κ) (c a : w340506 ν) :
    w360844 1 c (w498431 Ω) a =
    κ * w244397 (w040172 (v422919 2 T.w755921) (T.map c)) * w360844 1
      (T.map c + v422919 2 T.w755921) (w498431 W) (T.map a) := by
  rw [w360844, h.2.2, w360844, w360844, map_add, add_assoc, ← T.sym_map,
    w626434, w685715]
  simp only [ofReal_one, one_mul, ofReal_add, w928827]
  ring

theorem w911604 (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j =>
      k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem v818345.w643928.w312505 (h : T.w643928 Ω W κ) (w976298 : w021954 Ω)
    (hW : w021954 W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      w767398 Ω c = (κ * w244397 (w040172 (v422919 2 T.w755921) (T.map c))) • w767398 W
        (T.map c + v422919 2 T.w755921) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [w911604 A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.w393718 c 0
    simp only [w360844, map_zero, zero_add, w040172, Prod.fst_zero, Prod.snd_zero,
      dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, w922061, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, w766430 w976298.1, w766430 hW.1, this,
      w040172]
  | some j =>
    obtain ⟨P, hP⟩ := w976298.w643088
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := w092146 w976298 c a
    have h2 := (w092146 hW (T.map c + v422919 2 T.w755921) (T.map a)).const_mul
      (κ * w244397 (w040172 (v422919 2 T.w755921) (T.map c)))
    simp only [h.w393718 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem v818345.w484661 (T : v818345 ν) :
    ∃ γ : w618230 ν, ∀ Ω W κ, w021954 Ω → w021954 W → T.w643928 Ω W κ →
      γ.w891620 Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (v422919 n l) = v422919 n l' := fun n l =>
    (T.w127640 l).imp fun l' e => by rw [v422919, v422919, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (v422919 2 T.w755921)),
    fun a => w244397 (w040172 (v422919 2 T.w755921) (T.map a)), fun n a a' => ?_, ⟨T.w755921, by
      simp⟩,
    fun a => w726714 _, fun M l _ => ?_⟩, fun Ω W κ w976298 hW h => ⟨κ, h.1, fun a => ?_,
      fun A => ?_⟩⟩
  · simp only [v154270, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.w014816 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, v422919, v422919, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, v422919, v422919, w478646, w844390,
      w699023, w244397, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.w755921.1 ⬝ᵥ l'.2 - T.w755921.2 ⬝ᵥ l'.1)]
    generalize T.w755921.1 ⬝ᵥ l'.2 - T.w755921.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, w360844, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.w312505 w976298 hW
    have e : (of fun i j => w767398 Ω (A i) j) = of (fun i j =>
      (κ * w244397 (w040172 (v422919 2 T.w755921) (T.map (A i)))) *
        ((of fun i j => w767398 W (T.map (A i) + v422919 2 T.w755921) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [v615937, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, v615937]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem v818345.w643928.w777856 (h : T.w643928 Ω W κ) (c : w340506 ν) :
    ∃ a, ‖w498431 Ω a‖ = ‖κ‖ * ‖w498431 W c‖ := by
  refine ⟨T.map.symm (c - v422919 2 T.w755921), ?_⟩
  rw [h.2.2, w360844, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one,
    one_mul,
    w726714, one_mul]

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem v155653.w499241 (s : v155653 Ω W) (h : w021954 Ω) : w021954 W := by
  cases s with
  | translate S hS => exact w368538 h hS
  | rotate U hU => exact w974912 h hU
  | invert i => exact w711506 h i

theorem w860020 (h : w021954 Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm)
    (c : w340506 ν) :
    ∃ a, ‖w498431 (Ω + S.map (↑)) c‖ = ‖w498431 Ω a‖ := by
  obtain ⟨T, hT⟩ := w866868 hS
  obtain ⟨a, ha⟩ := (hT Ω h).w777856 c
  exact ⟨a, by simp [ha]⟩

theorem w666175 (h : w021954 Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det)
    (c : w340506 ν) :
    ∃ a, ‖w498431 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖w498431 Ω a‖ := by
  obtain ⟨T, hT⟩ := w756514 hU
  obtain ⟨a, ha⟩ := (hT Ω h).w777856 c
  exact ⟨a, by simp [ha]⟩

theorem w025713 (h : w021954 Ω) (i : ν) (c : w340506 ν) :
    ∃ a, ‖w498431 (w452761 i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖w498431 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (w432085 h i).w777856 c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using w198538 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc,
    mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem w967167 (T : v818345 ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z,
    w021954 Z → w021954 (f Z))
    (h₂ : ∀ Z, w021954 Z → ∃ Y, w021954 Y ∧ f Y = Z) (h₃ : ∀ Z, w021954 Z →
      ∃ κ, T.w643928 Z (f Z) κ) (h : w021954 Ω) :
    ∃ γ : w618230 ν, γ.v223920 ∧ γ.w891620 Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.w484661
  have k : ∀ Z, w021954 Z → γ.w891620 Z (f Z) :=
    fun Z w512847 => (h₃ Z w512847).elim fun κ => hγ _ _ κ w512847 (h₁ Z w512847)
  refine ⟨γ, ⟨fun Z w512847 => ⟨_, h₁ Z w512847, k Z w512847⟩, fun Z w512847 => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z w512847
  exact ⟨Y, hY, k Y hY⟩

theorem v155653.w484661 (s : v155653 Ω W) (h : w021954 Ω) :
    ∃ γ : w618230 ν, γ.v223920 ∧ γ.w891620 Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := w866868 hS
    have := w967167 T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k =>
      w368538 k hS)
      (fun _ k => w793610 k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := w756514 hU
    have := w967167 T (f := fun Z =>
      (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => w974912 k hU) (fun _ k => w272194 k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact w967167 _ (fun _ k => w711506 k i)
      (fun _ k => w684166 k i) (fun Z k => ⟨_, w432085 k i⟩) h

theorem w923339 (c : Relation.ReflTransGen v155653 Ω W) (h : w021954 Ω) :
    w021954 W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.w499241 ih

theorem w503005 : w038650 := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := w618230.w280352 (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.w484661 (w923339 c h)
    obtain ⟨ε, hε⟩ := γ.w904714 δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z w512847 => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, w512847, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, w512847, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z w512847
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem w814561 : w824741 := fun _ _ h a =>
  ⟨w766430 h.1 a, fun m j => by rw [w800828, add_comm]⟩

theorem w359012 : w775907 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (h.w023966 (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + w680086 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e =>
    hb ?_⟩
  · ext i <;> simp [w680086, v422919, w099752, div_eq_inv_mul]
  · simp [w456002, w360844, smul_smul, e]

end w595962

end
