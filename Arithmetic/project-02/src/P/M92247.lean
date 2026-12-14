import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w849819 : w238719 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs e l n s hO h
  have hC := T.w537204.w482450
  have n1 := (hE _ e.2).1
  have w246440 : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt ((hc e).w570589.2 n1)).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp w246440
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have hV := (hc e).verts
  have w617143 : (C e).m (C e).z = 1 := (hc e).coord ▸ (hc e).mid.1.w995748
  have z0 : (C e).z ≠ 0 := fun h => by simp [h] at w617143
  have w858857 : M.gen X e.1 = (C e).z / X.D (C e).z := by
    rw [w289150.gen, if_pos n1, (hc e).coord, div_eq_inv_mul (M.par e.1) (algebraMap Ω F _), ← map_inv₀,
      ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).mpr (inv_ne_zero c0))]
  obtain ⟨κ, w456038, w475049, w303567⟩ : ∃ κ, (M.v955376 I sp p).gen X (S.v175610 C e l) = M.gen X e.1 * κ ∧ (C e).m κ = 1 ∧
      ((C e).pt l).v121985 ((C e).red κ) = 0 := by
    have r1 : (C e).red 1 = 1 := hV.w668737 ()
    have g1 : ∀ γ ∈ I.v801653.v259673, (M.v955376 I sp p).gen X γ = p γ / X.D (p γ) := fun γ h =>
      congrArg (· / _) (if_pos h)
    have g2 : ∀ γ ∉ I.v801653.v259673, (M.v955376 I sp p).gen X γ = 1 / X.D (p γ) := fun γ h => congrArg (· / _) (if_neg h)
    rw [w858857]
    rcases l with _ | l
    · refine ⟨-1, ?_, by simp, ?_⟩
      · refine (g1 _ ((hs.nodes.2 e _).mpr (.inl rfl))).trans ?_
        rw [hs.inf, X.D.leibniz_inv, smul_eq_mul]
        by_cases h : X.D (C e).z = 0
        · simp [h]
        · field_simp
      · rw [show (C e).red (-1) = -(C e).red 1 from hV.w241795 (i := ()) (by simp), r1, w877358.w007814 _ hC.w633397]
    by_cases h : l = 0
    · refine ⟨1, ?_, by simp, by rw [r1, w877358.v976526 _ hC.w633397]⟩
      refine (g1 _ ((hs.nodes.2 e _).mpr (.inr (by rw [h])))).trans ?_
      rw [hs.fin, h]
      simp
    · refine ⟨(C e).z⁻¹, ?_, by simp [w617143], ?_⟩
      · refine (g2 _ fun h' => by simpa [h] using (hs.nodes.2 e _).mp h').trans ?_
        rw [hs.fin, map_sub, X.D.map_algebraMap, sub_zero]
        field_simp
      · have := (C e).line.fin l 0
        rw [if_neg h, map_zero, sub_zero] at this
        rw [show (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ from hV.w675989 (i := ()) w617143,
          w877358.w926864 _ hC.w633397 ((hV.w978195 (i := ()) w617143.le).mp w617143),
          show (C e).v508934.red () (C e).z = (C e).X.x from (hV.frame ()).2, this, neg_zero]
  have m1 := (hc e).mid.2 _ hO
  have w066881 := (T.w354144 L Ω F t₀ hB X b S M hM e.1 _ _ c0 (hc e).w570589 (hc e).mid).1 _ hO
  have w894543 := ((hV.w511416 (i := ()) m1 ((hV.ext () _).trans_le (b.v179990 _))).mpr w066881).trans
    (hV.w369072 () _)
  have w258653 : (C e).m (κ ^ n) ≤ 1 := by simp [w475049]
  have w450000 : (C e).red κ ≠ 0 := (hV.w978195 (i := ()) w475049.le).mp w475049
  have w743280 : (C e).red (s * (M.gen X e.1 * κ) ^ n) =
      algebraMap L (C e).K (e.1.2.val (v951689 X M n e.1 s)) * (C e).red κ ^ n := by
    rw [mul_pow, ← mul_assoc]
    exact (hV.w574632 () _ _ m1 w258653).trans (congrArg₂ (· * ·) w894543 (hV.w297342 (i := ()) w475049.le n))
  change ((C e).pt l).val ((C e).red (s * (M.v955376 I sp p).gen X (S.v175610 C e l) ^ n)) ≠ 0
  have w012489 : ((C e).pt l).v121985 (algebraMap L (C e).K (e.1.2.val (v951689 X M n e.1 s)) * (C e).red κ ^ n) = 0 := by
    rw [w877358.w107207 _ hC.w633397 hC.w041664 h, w877358.v182947 _ hC.w633397 w450000, w303567, mul_zero]
  rw [w456038, w743280]
  exact (w877358.v385516 _ hC (mul_ne_zero ((map_ne_zero _).mpr h) (pow_ne_zero _ w450000)) (.inr w012489.ge)).mpr w012489

end w439130.w893729.Loc
