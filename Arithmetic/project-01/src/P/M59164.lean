import P.M18148
import P.M37412

set_option autoImplicit false
noncomputable section
namespace w675311
open MvPolynomial NumberField Module
open w341306 (v489348 v074912)
open w341306.w651187 (v505362)

theorem w371025 : v119115 → w172586 := by
  intro o s N n d a b c₀ ha
  have w841755 := o.w547636
  have sh := o.w988942
  obtain ⟨c₁, h1⟩ := o.w984312 c₀
  obtain ⟨c₆, w911673⟩ := o.w949426.2 s N d
  obtain ⟨c₂, c₃, c₄, w319233, h3⟩ := w102184.v537254 w841755 sh o.w691511 o.w149801 o.w043282 o.w356663 o.w005601 o.w050328 o.w949426 ha b s N n d c₁
  have w816214 : v505362 fun X => (c₆ : ℝ) * X ^ c₆ := (v505362.const c₆).mul (v505362.v011996.pow c₆)
  have w042049 := (v505362.const c₃).mul (w816214.pow c₃)
  obtain ⟨c, hc⟩ := (v505362.const c₂).mul ((w816214.add (((((v505362.const w319233).mul (((v505362.const 1).add w042049).pow (c₁ * (N * N)))).mul
    ((v505362.const c₄).mul (w816214.pow c₄))).mul v505362.v011996).mul w042049)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ M F H hM H1 hF hG ⟨L, _, _, _, g, hL, w209012⟩
  obtain ⟨L', _, _, _, w900837, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hX
  have w079641 : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hX) H1
  have hS : ∀ α, v074912 ((M : ℝ) * |(discr K : ℝ)| * H) ((w547636 g.val (map (algebraMap K L) F)).coeff α) := fun α =>
    ⟨(w209012 α).1.imp fun _ k => ⟨k.1, k.2.1.trans l1, k.2.2⟩, fun ι => ((w209012 α).2 ι).trans l1⟩
  have hF' : w294144 d (map (algebraMap K L') F) := ((w841755 s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.w248965
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : w547636 g'.val (map (algebraMap K L') F) = map (algebraMap L L') (w547636 g.val (map (algebraMap K L) F)) := by
    rw [((w841755 s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, w175679, hT⟩ := (w911673 L' (w547636 g'.val (map (algebraMap K L') F)) _ (((w841755 s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((w841755 s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) w175679) hF hG hT
  refine ⟨γ, fun α => w102184.mono (hγ α) (le_trans ?_ (hc _ hH).2)⟩
  have w214124 := zero_le_one.trans hH
  have w279962 := zero_le_one.trans hX
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at w079641 w214124 ⊢
  generalize (M : ℝ) * |(discr K : ℝ)| = Y at w079641 w279962 ⊢
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w079641 (by positivity)) (by positivity))) _) c₂.cast_nonneg

end w675311
