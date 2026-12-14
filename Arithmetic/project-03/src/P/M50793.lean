import P.M63732
import P.M41902
import P.M48609
import P.M44545

noncomputable section
namespace w439130.v849713
open NumberField Polynomial D

theorem w347381 {c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ} (h1 : w502946 c1) (h3 : w882393 w915672)
    (h4 : w807776 c1 w915672 w383179) (h5 : w784077 w383179) : w244772 (D.w316249 c1 w915672 w383179) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst w619423 hJt
  obtain ⟨w110546, hX1, hXD, w387345⟩ := h1 a N d F hd G α β lam hD s t hst
  have w529567 : ((D.w316249 c1 w915672 w383179 a N d * (0 + Q + 1) : ℕ) : ℝ) * w593161 G α β lam < w351061.ht t := by
    rw [zero_add]
    exact w619423
  have w133564 : c1 a N d ≤ D.w316249 c1 w915672 w383179 a N d * (0 + Q + 1) :=
    le_trans (Nat.le_succ _) (w807799 c1 w915672 w383179 a N d 0 Q).2.2.2.1
  have hcR : (c1 a N d : ℝ) * w593161 G α β lam ≤
      ((D.w316249 c1 w915672 w383179 a N d * (0 + Q + 1) : ℕ) : ℝ) * w593161 G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w133564) (by linarith)
  rcases w387345 with w740289 | ⟨w452882, α₁, β₁, w359168, m0, z, w736285, w166841, w344235, w811571, w690522, w005232, w672386, w712491, hz, hlo, w974735, hm0, w333658,
    w254759, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * w593161 G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ w351061.ht t + c1 a N d * w593161 G α β lam := by linarith
  obtain ⟨E₃, w303042, w380326, w516736⟩ := h3 a N d F hd w452882 α₁ β₁ w359168 _ hΛ w736285 w166841 w254759 w344235 w811571 w690522 w005232
  have w353545 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ w351061.ht t + c1 a N d * w593161 G α β lam := by
    simpa [wt] using hz 0
  have w382720 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ w351061.ht t + c1 a N d * w593161 G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, w076856, w205827, w065503, w655835⟩ := h5 a N d F hd w452882 m0 z E₃ _ _ hΛ hL w303042 w736285 w344235 w672386 w353545 w382720 hm0 w333658 w254759 hxz
    (fun q => (w712491 q).2.2)
  obtain ⟨w281186, -, w216735, w894379, w551961, w845335, w258043, w035608, w246520, w592248, w328836⟩ :=
    h4 a N d 0 Q hD.a1 hD.N2 w110546 (w593161 G α β lam) (w351061.ht t) (v023688 (Algebra.norm ℤ (z 0))) (v023688 E) hX1 w529567 hlo w974735
      (by linarith)
  have hm1 : (1 : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    have := hD.a1
    exact_mod_cast (by omega : 1 ≤ 10 * max a d)
  have w303204 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * w351061.ht t :=
    le_trans hJt (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg J₀) hJt) hm1)
  generalize ((10 * max a d : ℕ) : ℝ) * w351061.ht t = J at *
  generalize (w351061.ht t + c1 a N d * w593161 G α β lam) / J = τ at *
  refine ⟨J, w452882, m0, z, τ, E, w303204, ?_, w551961, ?_, ?_, w246520, w592248, w076856, w328836, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) w216735
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (w351061.ht t + c1 a N d * w593161 G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * w845335
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(w712491 i).1, fun m => ?_, (w712491 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((w712491 i).2.1 m) (Nat.cast_nonneg Q)) w894379
  · intro p _ σ w729626 hkp
    obtain ⟨w404911, w791923, w252570, hx', hm', w881007⟩ := w655835 p σ w729626
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => w729626 (dvd_trans h w205827)
    exact ⟨_, _, _, w404911, w516736 p σ hp3 hkp, w791923, w252570, hx', hm', w881007⟩

theorem w195046 : w196867 := fun hs hq =>
  w347381 (w656753 (w190955 hs) hq)
    (w282402 (w905057 w864435 w190940 hs)
      (w563275 w560150 w881104 w864435 w693549 w202688))
    (w526830 _ _ _) (w158539 w190940 hs)

end w439130.v849713
