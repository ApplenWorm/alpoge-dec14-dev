import P.M38244
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w579530
open Matrix w581521.w380013 w581521.w380013.K w581521.w438664.Q Filter Topology
open w692049 (w793557 v558972)
open w933418 (w940399 v159054 v083616)
open W (w134706 v033979 w748115 v441415)
open w612598.Q (w954638 w854173 w035813)
variable {D : w063846} {p N : ℕ} {α : w427199 D.n ℚ}

theorem w872084 (v : w793557 p) {A κ κ' : Type} [Fintype κ] [Fintype κ'] {X : Set A} {B : ℝ} {d : ℂ} {w w' : ℕ} {a : A → κ → ℂ} {b : A → κ' → ℂ}
    (h : ∀ i, v441415 X B w' (fun y => d * a y i ^ w) b) (w579066 : 0 < w) (w247127 : 0 < w') {y} (m : y ∈ X) :
    v.ν d * (⨆ i, v.ν (a y i)) ^ w ≤ (⨆ i, v.ν (b y i)) ^ w' := by
  have n := pow_nonneg (_root_.Real.iSup_nonneg fun i => v.ν.nonneg (b y i)) w'
  cases isEmpty_or_nonempty κ
  · rwa [_root_.Real.iSup_of_isEmpty, zero_pow w579066.ne', mul_zero]
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v.ν (a y i))
  rw [← e, ← map_pow, ← map_mul]
  by_cases z : b y = 0
  · obtain ⟨P, -, -, r, l⟩ := h i
    have := l (.refl ℂ) _ _ (r y m)
    rw [z, norm_zero, zero_pow w247127.ne', mul_zero] at this
    rwa [show d * a y i ^ w = 0 from norm_le_zero_iff.1 this, map_zero]
  · exact w854173 v (w954638 (h i) m) z
theorem w109187 (v : w793557 p) {κ : Type} (s : ℂ) (z : κ → ℂ) : ⨆ i, v.ν ((s • z) i) = v.ν s * ⨆ i, v.ν (z i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, _root_.Real.mul_iSup_of_nonneg (v.ν.nonneg s)]
theorem w910061 (h : w940399 D D N α) : w748115 D D α N ((w825663 D.L ℤ).det.natAbs + 3) ∧ ∀ i j, (α i j).den ∣ N := by
  have d : ∀ i j, (α i j).den ∣ N := fun i j => by
    have := Rat.den_dvd (N * α i j).num N
    rwa [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 (w912447.2 (w991203.1 h).2.2.2.2.1 i j), Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.1.ne'), Int.natCast_dvd_natCast] at this
  exact ⟨⟨⟨N, h.1, le_rfl, d⟩, (w285445 h).1, h.2.1.1, h.2.1.2, by push_cast; omega, fun v _ => Submodule.subset_span
    ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, mulVec_mulVec, w518282 h, one_mulVec]⟩⟩, d⟩
theorem w857491 {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : b * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  have k : ∀ a : ℕ, (a : ℝ) + 1 ≤ t ^ a := fun a => by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
  rw [pow_add, pow_mul]
  refine mul_le_mul (by linarith [k b]) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  nlinarith [k a, a.cast_nonneg (α := ℝ)]
theorem v224228 (v : w793557 p) (σ : ℂ ≃+* ℂ) : ∃ v' : w793557 p, ∀ a, v'.ν a = v.ν (σ a) :=
  ⟨⟨v.ν.comp (f := σ.toRingHom) σ.injective, σ.trans (v.σ.trans σ.symm), fun a b => (congrArg v.ν (map_add σ a b)).trans_le (v.w173738 _ _),
    ⟨v.hp.1, (congrArg v.ν (map_natCast σ p)).trans v.hp.2⟩, fun a => ⟨(congrArg v.ν (σ.apply_symm_apply _)).trans (v.fr _).1, fun h =>
      (congrArg v.ν (show σ (σ.symm (v.σ (σ a)) - a ^ p) = _ by rw [map_sub, map_pow, σ.apply_symm_apply]; rfl)).trans_lt ((v.fr _).2 h)⟩⟩,
    fun _ => rfl⟩

theorem w856249 (aut : w810138.F.w781405) (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) (cn : w964983.w731612) (sl : w234091.SL) (w774495 : w632733.w363655) (w882505 : w612598.w490898) :
    w951386 := fun S w456816 nm' fn cr w962180 D w996693 w051283 => by
  have cs := cr D w996693 w051283
  obtain ⟨c, r, z, w456816⟩ := w456816 D cs D.n
  obtain ⟨_, _, _, _, _, _, _, _, w996675⟩ := cs
  have w747348 := (w910061 (w089934 (D := D) (Nat.succ_pos ((w825663 D.L ℤ).det.natAbs + 2)))).1
  obtain ⟨⟨w₀, em, w846178⟩, -, t⟩ := w456816 D 1 _ 3 w996675.cut.w996675.1 le_rfl w747348 three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨w, w', w579066, w247127, -, t⟩ := t D 1 3 w996675.cut.w996675.1 w747348 three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨ρ, d₀, k', B₀, w873201, d0, w450000, u1, w780697⟩ := w882505 D _ _ w₀ _ _ (v784864 w109143 w059456 w858088 _) em w846178
  replace w846178 := w846178.1
  clear em w456816
  generalize S.C D = C at *
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, w617143, w020316⟩ := w749342 cn fn nm' (w162713 wt)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl)
    exacts [w617143.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral])
  generalize hn : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) = n
  refine ⟨2 * k' * (n + 1) + d₀ + 2 + ((w825663 D.L ℤ).det.natAbs + 3 + 1) * c, fun p _ v j l => ⟨k, w162713 wt, fun β h y m y' m' => ?_⟩⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have w042049 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := w857491 (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) ((w825663 D.L ℤ).det.natAbs + 3) (2 * k' * (n + 1) + d₀ + 2) c
  have hB : (((w825663 D.L ℤ).det.natAbs + 3 : ℕ) + _root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ ((j * p + 2 : ℝ) + ((w825663 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (_root_.Real.log_natCast_nonneg _)) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have w971503 : 1 ≤ ((j * p + 2 : ℝ) + ((w825663 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) one_le_two) (Nat.cast_nonneg _))
  replace d2 := W.w249835.mono d2 hB
  generalize ((j * p + 2 : ℝ) + _) ^ c = B at num d2 w971503
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ IntermediateField.adjoin ℚ {ζ, C.ζ 3}, σ x = x) ∧ _root_.Real.exp (-(n * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := w035813 aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    rw [hn] at this; linarith
  obtain ⟨v', w573381⟩ := v224228 v σ
  obtain ⟨α, a, w504903⟩ := w020316 σ.symm _ β (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inl rfl))).symm)
    (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inr rfl))).symm) h
  obtain ⟨x, q, e⟩ := w504903 y m
  obtain ⟨x', q', e'⟩ := w504903 y' m'
  obtain ⟨J, w513829, t1, t2⟩ := t α (w910061 a).1 (w910061 a).2
  obtain ⟨A, hA⟩ := w236842 (v := v') cn sl w962180 wt a
  have w488112 : ∀ x ∈ D.X, v558972 C v' x ^ w₀ = (v'.ν ρ * ⨆ i, v'.ν (z D 3 x i)) ^ k' := fun x q => by
    have w674330 := w872084 v' u1 w450000 w846178 q
    have w399631 := w872084 v' w780697 w846178 w450000 q
    rw [w743370 v' d0 (by omega), one_mul, w109187] at w674330 w399631
    exact w399631.antisymm w674330
  have o : (v'.ν d ^ k') ^ 2 * w608293 C k α x v' ^ (w₀ * w) ≤ w608293 C k α x' v' ^ (w₀ * w) := w221518 (C := C) (v := v') w774495
    (f := fun y => ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.w825404 (v083616 α) y ^ (k * (w₀ * w)))) ((w632733.K.v549765 D).smul_mem ((w632733.K.v549765 D).mul_mem
      ((w632733.K.v549765 D).pow_mem w513829 _) ((w632733.K.v549765 D).pow_mem (w964983.P.w006277 cn _).1 _)) _) (R := fun y => w608293 C k α y v' ^ (w₀ * w)) (A := A ^ (w₀ * w))
    (e := w₀ * w) (e' := w₀ * w') (pow_pos (v'.ν.pos d1) _) (fun y m => by
      have r := w141697 (C := C) (k := k) (v := v') cn a m
      have w674330 := w872084 v' t1 w579066 w247127 m
      have w399631 := w872084 v' t2 w247127 w579066 m
      rw [w109187] at w674330 w399631
      have n1 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 y i)
      have w570428 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 (W.w039537 α y) i)
      have w074350 := v'.ν.pos w873201
      have w809400 := v'.ν.pos (w337968 cn a m).1
      have w888237 := (w285094 (C := C) v' m).1
      have e1 : v'.ν (ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.w825404 (v083616 α) y ^ (k * (w₀ * w)))) * w608293 C k α y v' ^ (w₀ * w) *
          v558972 C v' y ^ (w₀ * w) = v'.ν ρ ^ (k' * w') * ((v'.ν (J y) * ⨆ i, v'.ν (z D 3 (W.w039537 α y) i)) ^ w) ^ k' := by
        rw [w608293, div_pow, pow_mul (v558972 C v' (v159054 α y)), show v558972 C v' (v159054 α y) ^ w₀ = _ from w488112 (W.w039537 α y) (a.2.1.2 y m)]
        simp only [map_mul, map_div₀, map_pow, mul_pow, ← pow_mul]
        field_simp
        ring
      rw [e1, pow_mul (v558972 C v' y) w₀ w', w488112 y m]
      refine ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, ?_, ?_⟩
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w674330 k') (pow_pos w074350 (k' * w')).le using 1 <;> ring
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w399631 k') (pow_pos w074350 (k' * w')).le using 1; ring) q q'
  have r1 := w022064 (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [w573381, ← e, σ.apply_symm_apply]
  have r2 := w022064 (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [w573381, ← e', σ.apply_symm_apply]
  have w080042 := w141697 (C := C) (k := k) (v := v') cn a q'
  have w641148 : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((w825663 D.L ℤ).det.natAbs + 3 + 1) * c) * (v'.ν d ^ k') ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans w042049) _)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (w573381 d).symm) k') 2) (by positivity)
      (by positivity))
    rw [← pow_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    nlinarith [mul_le_mul_of_nonneg_left w971503 (k'.cast_nonneg (α := ℝ)), mul_nonneg (d₀.cast_nonneg (α := ℝ)) (zero_le_one.trans w971503)]
  have w047994 := one_le_pow₀ (n := (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((w825663 D.L ℤ).det.natAbs + 3 + 1) * c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at w641148 w047994 ⊢
  have fin : w608293 C k α x v' ≤ P * w608293 C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos w846178 w579066).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (w141697 cn a q) _).le w641148).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ w047994 (mul_pos w846178 w579066).ne') o (mul_pos (pow_pos (pow_pos (v'.ν.pos d1) _) _) (pow_pos (w141697 cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans w047994))
  rwa [w608293, w608293, ← mul_div_assoc, div_le_div_iff₀ (v138230 cn h m) (v138230 cn h m'), mul_assoc P] at this

end w581521.w438664.w579530
