module
public import P.M69495
public import P.M01142

@[expose] public section

namespace w387988

open w351061 UpperHalfPlane Matrix CongruenceSubgroup Filter Topology Metric
open scoped MatrixGroups ModularForm
open w023717


private lemma w023717.w449212.congr {R : Subring ℂ} {f g : ℂ → ℂ} (h : w449212 R f)
    (hfg : ∀ x, f x = g x) : w449212 R g := by
  have : f = g := funext hfg
  exact this ▸ h

private noncomputable abbrev w996617 (p : ℕ) [Fact p.Prime] : ℂ :=
  (ZMod.stdAddChar (1 : ZMod p) : ℂ)

private lemma w584905 (p : ℕ) [Fact p.Prime] : w996617 p ∈ w012249 p :=
  Subring.subset_closure (Set.mem_singleton _)

private lemma w634008 (p : ℕ) [Fact p.Prime] : ‖w996617 p‖ = 1 := by
  rw [w996617, ZMod.stdAddChar_apply]
  simp

private lemma w504474 (p : ℕ) [Fact p.Prime] : w996617 p ^ p = 1 := by
  rw [w996617, w399707, ← Complex.exp_nat_mul]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private noncomputable def w122541 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (x : ℂ) : ℂ :=
  if a 0 = 0 then
    ((p : ℂ) ^ 12)⁻¹ * (w244519 (x ^ p) ^ (24 * p) * (w244519 (x ^ (p * p)) ^ 24)⁻¹)
  else w996617 p ^ ((a 1 / a 0).val * (p - 1)) * x ^ (p * p - 1) *
    w244519 (x ^ p) ^ (24 * p) *
      (w244519 (w996617 p ^ (a 1 / a 0).val * x) ^ 24)⁻¹

private lemma w604430 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    w449212 (w012249 p) (fun x => (p : ℂ) ^ 12 * w122541 p a x) := by
  set R := w012249 p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hP := w713543 R hp1
  have hP2 := w713543 R (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)
  have w718960 : ((p : ℂ) ^ 12) ∈ R := Subring.pow_mem _ (natCast_mem R p) _
  by_cases ha : a 0 = 0
  · have hinv := (hP2.1.pow 24).v308409 (fun x hx => pow_ne_zero _ (hP2.2.1 x hx))
      (by simp [hP2.2.2])
    refine ((hP.1.pow (24 * p)).mul hinv).congr fun x => ?_
    simp only [w122541, ite_eq_left ha]
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  · set ζ := w996617 p
    set b := (a 1 / a 0).val
    have hζ : ζ ^ b ∈ R := Subring.pow_mem _ (w584905 p) _
    have hζ1 : ‖ζ ^ b‖ = 1 := by rw [norm_pow, w634008, one_pow]
    have hQ := w243899 hζ hζ1
    have hinv := (hQ.1.pow 24).v308409 (fun x hx => pow_ne_zero _ (hQ.2.1 x hx))
      (show w244519 (ζ ^ b * 0) ^ 24 = 1 by rw [hQ.2.2, one_pow])
    have hc : (p : ℂ) ^ 12 * ζ ^ (b * (p - 1)) ∈ R :=
      Subring.mul_mem _ w718960 (Subring.pow_mem _ (w584905 p) _)
    refine ((((w080554 hc).mul (w115709 R (p * p - 1))).mul
      (hP.1.pow (24 * p))).mul hinv).congr fun x => ?_
    simp only [w122541, ite_eq_right ha]
    ring

private lemma w271516 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : ℕ → ℂ, (∀ x : ℂ, ‖x‖ < 1 → HasSum (fun m => c m * x ^ m) (w122541 p a x)) ∧
      (∀ m, (p : ℂ) ^ 12 * c m ∈ w012249 p) ∧
      c 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0 := by
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := w604430 p a
  refine ⟨fun m => ((p : ℂ) ^ 12)⁻¹ * w593185 (fun x => (p : ℂ) ^ 12 * w122541 p a x) m,
    fun x hx => ?_, fun m => ?_, ?_⟩
  · have := (h.v329916 hx).mul_left ((p : ℂ) ^ 12)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
    simpa only [mul_assoc] using this
  · rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]; exact h.2 m
  · simp only [w593185, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, w122541]
    split_ifs with ha
    · simp [(w713543 ⊥ (by omega : 1 ≤ p)).2.2,
        (w713543 ⊥ (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)).2.2]
    · have : 4 ≤ p * p := by nlinarith
      have : p * p - 1 ≠ 0 := by omega
      simp [zero_pow this]

private lemma w724358 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 (τ : ℂ) = Function.Periodic.qParam p (τ : ℂ) ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma w296784 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 ((w663149 p • τ : ℍ) : ℂ) =
      Function.Periodic.qParam p (τ : ℂ) ^ (p * p) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, w663149]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma w203796 (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℕ) :
    Function.Periodic.qParam 1 ((w570638 p • ((b : ℝ) +ᵥ τ) : ℍ) : ℂ) =
      w996617 p ^ b * Function.Periodic.qParam p (τ : ℂ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, w996617, w399707]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, w570638]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma w935940 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) :
    ModularForm.discriminant τ ^ (p - 1) * w285655 τ a =
      w122541 p a (Function.Periodic.qParam p (τ : ℂ)) := by
  set x := Function.Periodic.qParam p (τ : ℂ) with hx
  have hx0 : x ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hxn : ‖x‖ < 1 := Function.Periodic.norm_qParam_lt_one
    (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hΔ := w556483 τ
  rw [w724358 p τ] at hΔ
  have w400209 := (w713543 ⊥ (by omega : 1 ≤ p)).2.1 x hxn
  unfold w285655 w122541
  split_ifs with ha
  · have w874692 := w556483 (w663149 p • τ)
    rw [w296784 p τ] at w874692
    have w238992 := (w713543 ⊥ (by nlinarith : 1 ≤ p * p)).2.1 x hxn
    rw [hΔ, w874692, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul x p p, pow_mul (w244519 (x ^ p)) 24 p, ← pow_mul x p p]
    have hy : (x ^ p) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx0)
    field_simp
  · set b := (a 1 / a 0).val
    have w484094 := w556483 (w570638 p • ((b : ℝ) +ᵥ τ))
    rw [w203796 p τ b] at w484094
    have hζ1 : ‖w996617 p ^ b‖ = 1 := by rw [norm_pow, w634008, one_pow]
    have w303042 := (w243899 (R := ⊤) (Subring.mem_top _) hζ1).2.1 x hxn
    have w396909 : w996617 p ^ b ≠ 0 := by
      intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
    rw [hΔ, w484094, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul (w244519 (x ^ p)) 24 p]
    have hw : w996617 p ^ b * w996617 p ^ (b * (p - 1)) = 1 := by
      have hb : b + b * (p - 1) = p * b := by zify [hp1]; ring
      rw [← pow_add, hb, pow_mul, w504474, one_pow]
    have hX : x * x ^ (p * p - 1) = (x ^ p) ^ p := by
      rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel (by nlinarith)]
    rw [← hX]
    field_simp
    rw [hw]

private lemma w074456 (M : SL(2, ℤ)) {w z : ℍ}
    (h : (w : ℂ) * ((M 1 0 : ℂ) * z + M 1 1) = (M 0 0 : ℂ) * z + M 0 1) :
    ModularForm.discriminant w = ((M 1 0 : ℂ) * z + M 1 1) ^ 12 * ModularForm.discriminant z := by
  have hd : ((M 1 0 : ℂ) * z + M 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (M : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom] using this
  have hw : w = M • z := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, eq_div_iff (by simpa using hd)]
    simpa using h
  have hinv : (⇑CuspForm.discriminant ∣[(12 : ℤ)] M) = ⇑CuspForm.discriminant :=
    SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨M, rfl⟩
  have hz := congr_fun hinv z
  rw [ModularForm.SL_slash_apply] at hz
  simp only [CuspForm.coe_discriminant] at hz
  rw [hw]
  have hd' : UpperHalfPlane.denom (M : GL (Fin 2) ℝ) z = (M 1 0 : ℂ) * z + M 1 1 := by
    simp [UpperHalfPlane.denom]
  rw [hd', _root_.zpow_neg, zpow_ofNat] at hz
  rw [← hz]
  field_simp

private lemma w800664 {w z : ℍ} (t : ℤ) (h : (w : ℂ) = z + t) :
    ModularForm.discriminant w = ModularForm.discriminant z := by
  have := w074456 (⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ))
    (w := w) (z := z) (by simp [h])
  simpa using this

private lemma w773033 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    ((w663149 p • τ : ℍ) : ℂ) = p * τ := by
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp [w663149, Complex.real_smul]

private lemma w734491 (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℝ) :
    ((w570638 p • (b +ᵥ τ) : ℍ) : ℂ) = (b + τ) / p := by
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd]
  simp [w570638, Complex.real_smul, div_eq_inv_mul]
  ring

private noncomputable def w023032 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) : ℍ → ℂ :=
  fun τ => ModularForm.discriminant τ ^ (p - 1) * w285655 τ a

private lemma w844040 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    w023032 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.T =
      w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1) := by
  have w573381 : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1 =
      ![a 0, a 0 + a 1] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_T]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  funext τ
  rw [ModularForm.SL_slash_apply, w573381]
  have hd : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [hd, _root_.one_zpow, mul_one, UpperHalfPlane.modular_T_smul]
  have h1 : ModularForm.discriminant ((1 : ℝ) +ᵥ τ) = ModularForm.discriminant τ :=
    w800664 1 (by simp [UpperHalfPlane.coe_vadd]; ring)
  by_cases ha : a 0 = 0
  · simp only [w023032, w285655, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_true]
    rw [w800664 (w := w663149 p • ((1 : ℝ) +ᵥ τ)) (z := w663149 p • τ) p
      (by simp only [w773033, UpperHalfPlane.coe_vadd]; push_cast; ring)]
  · simp only [w023032, w285655, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_false]
    set b := (a 1 / a 0).val
    set b' := ((a 0 + a 1) / a 0).val
    have hb : ((b + 1 : ℕ) : ZMod p) = (b' : ZMod p) := by
      simp only [b, b', ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hdvd : (p : ℤ) ∣ ((b + 1 : ℕ) : ℤ) - (b' : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at hb ⊢
      rw [hb, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    rw [w800664 (w := w570638 p • ((b : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ)))
      (z := w570638 p • ((b' : ℝ) +ᵥ τ)) t (by
        simp only [w734491, UpperHalfPlane.coe_vadd]
        have ht' : ((b : ℂ) + 1) - b' = p * t := by exact_mod_cast ht
        field_simp
        push_cast
        linear_combination ht')]

private lemma w590093 {p : ℕ} {τ D X Y : ℂ} (hτ : τ ≠ 0) (hY : Y ≠ 0)
    (hX : X = τ ^ 12 * Y) :
    (τ ^ 12 * D) ^ (p - 1) * (τ ^ 12 * D / X) * τ ^ (-((12 * (p - 1) : ℕ) : ℤ)) =
      D ^ (p - 1) * (D / Y) := by
  subst hX
  rw [_root_.zpow_neg, zpow_natCast, mul_pow, pow_mul]
  field_simp

private lemma w201936 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (ha0 : a ≠ 0) :
    w023032 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.S =
      w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1) := by
  have w573381 : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1 =
      ![a 1, -a 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_S]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  funext τ
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [ModularForm.SL_slash_apply, w573381]
  have hd : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) τ = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  have hs : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have w777573 : ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 *
      ModularForm.discriminant τ := by
    have := w074456 ModularGroup.S (w := ModularGroup.S • τ) (z := τ)
      (by rw [hs]; simp [ModularGroup.coe_S]; field_simp)
    simpa [ModularGroup.coe_S] using this
  rw [hd]
  simp only [w023032, w285655, w777573, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ha : a 0 = 0
  · have w350689 : a 1 ≠ 0 := by
      intro h; apply ha0; ext i; fin_cases i <;> simp [ha, h]
    simp only [ha, w350689, ite_true, ite_false, neg_zero, zero_div, ZMod.val_zero, Nat.cast_zero]
    refine w590093 hτ (ModularForm.discriminant_ne_zero _) ?_
    set z := w570638 p • ((0 : ℝ) +ᵥ τ)
    have hz : (z : ℂ) = τ / p := by rw [w734491]; simp
    have := w074456 ModularGroup.S (w := w663149 p • ModularGroup.S • τ) (z := z)
      (by rw [w773033, hs, hz]; simp [ModularGroup.coe_S]; field_simp)
    simp only [ModularGroup.coe_S] at this
    rw [this]
    simp [hz]
    field_simp
  · simp only [ha, ite_false]
    by_cases w350689 : a 1 = 0
    · simp only [w350689, ite_true, zero_div, ZMod.val_zero, Nat.cast_zero]
      refine w590093 hτ (mul_ne_zero (pow_ne_zero _ hp)
        (ModularForm.discriminant_ne_zero _)) ?_
      have := w074456 ModularGroup.S
        (w := w570638 p • ((0 : ℝ) +ᵥ ModularGroup.S • τ)) (z := w663149 p • τ)
        (by
          rw [w734491, w773033, hs]; simp [ModularGroup.coe_S]
          field_simp)
      simp only [ModularGroup.coe_S] at this
      rw [this]
      rw [w773033]
      simp
      ring
    · simp only [w350689, ite_false]
      set b := (a 1 / a 0).val
      set b' := (-a 0 / a 1).val
      have hb : ((b * b' + 1 : ℕ) : ZMod p) = 0 := by
        simp only [b, b', Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
          Nat.cast_one]
        field_simp
        ring
      obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hb
      have hM : ((b : ℤ) * -(b' : ℤ)) - (-(t : ℤ)) * p = 1 := by
        have : ((b * b' + 1 : ℕ) : ℤ) = p * t := by exact_mod_cast ht
        push_cast at this
        linarith
      let M : SL(2, ℤ) := ⟨!![(b : ℤ), -(t : ℤ); (p : ℤ), -(b' : ℤ)], by
        simp [Matrix.det_fin_two]; linarith⟩
      refine w590093 hτ (ModularForm.discriminant_ne_zero _) ?_
      have hz : ((w570638 p • ((b' : ℝ) +ᵥ τ) : ℍ) : ℂ) = (b' + τ) / p := by
        rw [w734491]; push_cast; ring
      have ht' : (b : ℂ) * b' + 1 = p * t := by exact_mod_cast ht
      have := w074456 M (w := w570638 p • ((b : ℝ) +ᵥ ModularGroup.S • τ))
        (z := w570638 p • ((b' : ℝ) +ᵥ τ))
        (by
          rw [w734491, hs, hz]
          simp [M]
          field_simp
          linear_combination (-(τ : ℂ)) * ht')
      rw [this]
      simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_natCast, hz, Int.cast_neg, mul_eq_mul_right_iff, M]
      left
      field_simp
      ring

private lemma w908087 {p : ℕ} (g h : SL(2, ZMod p)) : (g * h).1 = g.1 * h.1 := rfl

private lemma w915294 {p : ℕ} : (1 : SL(2, ZMod p)).1 = 1 := rfl

private lemma w429883 (p : ℕ) [Fact p.Prime] {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (γ : SL(2, ℤ)) : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 ≠ 0 := by
  intro h
  apply ha
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  have : a = (a ᵥ* g.1) ᵥ* (g⁻¹).1 := by
    rw [Matrix.vecMul_vecMul, ← w908087, mul_inv_cancel, w915294, Matrix.vecMul_one]
  rw [this, h, Matrix.zero_vecMul]

private def w309549 (p : ℕ) [Fact p.Prime] : Subgroup SL(2, ℤ) where
  carrier := {γ | ∀ a : Fin 2 → ZMod p, a ≠ 0 →
    w023032 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
      w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)}
  one_mem' := fun a _ => by simp
  mul_mem' := by
    intro γ δ hγ hδ a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [SlashAction.slash_mul, hγ a ha, hδ _ (w429883 p ha γ), map_mul,
      w908087, Matrix.vecMul_vecMul]
  inv_mem' := by
    intro γ hγ a ha
    simp only [Set.mem_ofPred_eq] at *
    set a' := a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹).1
    have ha' : a' ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 = a := by
      rw [Matrix.vecMul_vecMul, ← w908087, ← map_mul, inv_mul_cancel, map_one, w915294,
        Matrix.vecMul_one]
    have h := hγ a' (w429883 p ha _)
    rw [ha'] at h
    rw [← h, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma w899589 (p : ℕ) [Fact p.Prime] : w309549 p = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · exact fun a ha => w201936 p a ha
  · exact fun a _ => w844040 p a

theorem w235761 : w732023 := by
  intro w998877 p _ w729210
  have w354342 := fun a => w271516 p a
  choose c w863149 w782085 hc0 using w354342
  have w063764 : ∀ (a : Fin 2 → ZMod p) (γ : SL(2, ℤ)), a ≠ 0 →
      w023032 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
        w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) :=
    fun a γ ha => (w899589 p ▸ Subgroup.mem_top γ : γ ∈ w309549 p) a ha
  have w365541 : ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      a ≠ 0 → ⇑g = w023032 p a ∧ qExpansion p g = PowerSeries.mk (c a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    have hsum : ∀ (γ : SL(2, ℤ)) (τ : ℍ), HasSum (fun m =>
        c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) m *
          Function.Periodic.qParam (p : ℕ) τ ^ m)
        (w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) := by
      intro γ τ
      rw [w023032, w935940]
      exact w863149 _ _ (Function.Periodic.norm_qParam_lt_one
        (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos))
    have w267011 : ∀ γ δ : SL(2, ℤ),
        w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) ∣[
          ((12 * (p - 1) : ℕ) : ℤ)] δ =
        w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (γ * δ)).1) := by
      intro γ δ
      rw [w063764 _ _ (w429883 p ha γ), map_mul, w908087, Matrix.vecMul_vecMul]
    have w523915 : ∀ γ ∈ CongruenceSubgroup.Gamma p,
        w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) =
        w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) 1).1) := by
      intro γ hγ
      have h1 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 :=
        CongruenceSubgroup.Gamma_mem'.mp hγ
      rw [h1, map_one]
    obtain ⟨g, hg1, hg2⟩ := w998877 p ((12 * (p - 1) : ℕ) : ℤ)
      (fun γ => w023032 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (fun γ => c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (Fact.out : p.Prime).one_lt.le hsum w267011 w523915
    refine ⟨g, fun _ => ⟨by simpa [w915294] using hg1, ?_⟩⟩
    have := (hg2 1).2
    simpa [w915294] using this
  choose e he using w365541
  refine ⟨e, fun a τ ha => ?_, fun a γ ha => ?_, fun a i ha => ?_, fun a ha => ?_⟩
  · rw [(he a ha).1]; rfl
  · rw [(he a ha).1, (he _ (w429883 p ha γ)).1]
    exact w063764 a γ ha
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact w782085 a i
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact hc0 a

end w387988
