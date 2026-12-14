import P.M18148
import P.M37412

set_option autoImplicit false
noncomputable section
namespace w675311
open MvPolynomial NumberField Module
open w341306 (v489348 v074912)
open w341306.w651187 (v505362)

theorem w930212 : v119115 → w216952 → w878110 → w172586 → v900284 := by
  intro o w309973 w648733 ms s N n d a b r ha hb
  have w841755 := o.w547636
  obtain ⟨c₁, h1⟩ := w648733 N r
  refine ⟨c₁, fun c₀ => ?_⟩
  obtain ⟨c₂, h2⟩ := ms s N n d a b c₀ ha
  obtain ⟨c₃, h3⟩ := w309973 s N n d a b r hb
  obtain ⟨c₄, h4⟩ := o.w949426.2 s N d
  have w864074 : v505362 fun X => X + (c₂ : ℝ) * X ^ c₂ := v505362.v011996.add ((v505362.const c₂).mul (v505362.v011996.pow c₂))
  have w184345 := (v505362.const c₃).mul (w864074.pow c₃)
  obtain ⟨c, hc⟩ := ((v505362.const c₄).mul ((w864074.add ((v505362.const c₁).mul ((w184345.mul v505362.v011996).pow c₁))).pow c₄)).add (w184345.pow ((s + 1) * d))
  refine ⟨c, ?_⟩
  intro K _ _ hr M F H hM H1 hF hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have w079641 : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 K M F H hM H1 hF hG ge
  have k := (hc _ hH).2
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at w079641 hH hg k ⊢
  have w214124 := zero_le_one.trans hH
  have w590009 : 1 ≤ X + (c₂ : ℝ) * X ^ c₂ := hH.trans (le_add_of_nonneg_right (by positivity))
  have hg' := fun α => w102184.mono (hg α) (le_add_of_nonneg_left w214124)
  beta_reduce at k
  generalize X + (c₂ : ℝ) * X ^ c₂ = Y at w590009 hg' k
  have w279962 := zero_le_one.trans w590009
  obtain ⟨D, w109557, w957154, io⟩ := h3 K M F g Y hr.le w590009 hF hG hg'
  obtain ⟨γ, t, t0, t1, w229493, hγ⟩ := h1 K hr M D g w109557 io
  refine ⟨g * γ, t, t0, t1, w229493, fun α => ?_⟩
  have mu := ((w841755 s N K F).2.2.2.1 d hF.w248965).1 g.val
  have q := (h4 K _ (Y + c₁ * (c₃ * Y ^ c₃ * X) ^ c₁) mu (w590009.trans (le_add_of_nonneg_right (by positivity)))).1 ((D : K) • γ.val)
    (fun α => w102184.mono (hg' α) (le_add_of_nonneg_right (by positivity))) (fun i j => w102184.mono (hγ i j) (le_add_of_nonneg_of_le w279962
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul w957154 w079641 (abs_nonneg _) (by positivity)) _) c₁.cast_nonneg))) α
  rw [((w841755 s N K _).2.2.2.1 d mu).2.1, (w841755 s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  refine ⟨⟨_, pow_pos w109557 _, le_trans ?_ k, q.1⟩, fun ι => le_trans ?_ (((q.2 ι).trans (le_add_of_nonneg_right (by positivity))).trans k)⟩
  · rw [Nat.cast_pow]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ D.cast_nonneg w957154 _)
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos w109557 _))

end w675311
