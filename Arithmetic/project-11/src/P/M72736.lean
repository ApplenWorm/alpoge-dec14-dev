import P.M87940

noncomputable section
namespace w403962.w180618
open w439130
open NumberField Polynomial _root_.w403962.w897473

theorem w249427 : w244772 w183009 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst w619423 hJt
  rw [← zero_add Q] at w619423
  obtain ⟨w110546, hX1, hXD, w387345⟩ := w297383 a N d F hd G α β lam hD s t hst
  have hc1 := (w807799 (w897473.w528330
      (w897473.w998672 w897473.w579948)
    w897473.w322994) (w897473.w639034
        (w897473.w713290 w897473.w579948) w897473.w450743)
    (w897473.w712640 w897473.w579948) a N d 0 Q).2.2.2.1
  have hcR : (w897473.w528330 (w897473.w998672 w897473.w579948)
      w897473.w322994 a N d : ℝ) *
      w255201 G α β lam < w351061.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans w619423
  rcases w387345 with w740289 | ⟨w452882, α₁, β₁, w359168, m0, z, w736285, w166841, w344235, w811571, w690522, w005232, w672386, w712491, hz,
    hlo, w974735, hm0, w333658, w254759, hxz⟩
  · linarith
  obtain ⟨E₃, w303042, w380326, w516736⟩ := w658254 a N d F hd w452882 α₁ β₁ w359168 _
    (by positivity) w736285 w166841 w254759 w344235 w811571 w690522 w005232
  set c1 := w897473.w528330 (w897473.w998672 w897473.w579948)
      w897473.w322994
  have hΛ : 0 ≤ (c1 a N d : ℝ) * w255201 G α β lam := by positivity
  have w353545 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      w351061.ht t + c1 a N d * w255201 G α β lam := by simpa [w897473.w303618] using hz 0
  have w382720 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      w351061.ht t + c1 a N d * w255201 G α β lam := by simpa [w897473.w303618] using hz 2
  obtain ⟨E, w076856, w205827, w065503, w655835⟩ := w791861 a N d F hd w452882 m0 z E₃ _ _ hΛ
    (by linarith) w303042 w736285 w344235 w672386 w353545 w382720 hm0 w333658 w254759 hxz fun q => (w712491 q).2.2
  obtain ⟨w281186, -, w216735, w894379, w551961, w845335, w258043, w035608, w246520, w592248, w328836⟩ :=
    w280588 c1 (w897473.w639034 (w897473.w713290 w897473.w579948) w897473.w450743)
      (w897473.w712640 w897473.w579948) a N d 0 Q hD.a1 hD.N2 w110546 _ _ _
          (v023688 E) hX1 w619423 hlo w974735
      (by linarith)
  have w632629 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * w351061.ht t :=
    hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
      (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
  generalize ((10 * max a d : ℕ) : ℝ) * w351061.ht t = J at *
  generalize (w351061.ht t + c1 a N d * w255201 G α β lam) / J = τ at *
  refine ⟨J, w452882, m0, z, τ, E, w632629, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans w216735,
    w551961, fun l => ⟨?_, ?_⟩, fun i => ⟨(w712491 i).1, fun m => ?_, (w712491 i).2.2⟩, w246520, w592248, w076856, w328836,
    fun p _ σ w772245 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(w897473.w303618 a l)) * w845335)
  · fin_cases l <;> simp [w897473.w303618] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((w712491 i).2.1 m) (Nat.cast_nonneg Q)).trans w894379
  · obtain ⟨w404911, w791923, w252570, hx', hm', w881007⟩ := w655835 p σ w772245
    exact ⟨_, _, _, w404911, w516736 p σ (fun h => w772245 (h.trans w205827)) hkp, w791923, w252570, hx', hm', w881007⟩

end w403962.w180618
