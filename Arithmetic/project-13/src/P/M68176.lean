import P.M17792

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w600056

section Over
variable {A₀ : v746865} {F : Type} [Field F] [NumberField F] (B : w585747 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem w560127 (π : Pair F) (t : Matrix κ ι ℤ) : (w837720 (𝓞 F) t).map π.v163401 = w837720 (w637941 π.1) t := by
  ext i j
  simp [w837720]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem w981968 (t : Matrix κ ι ℤ) : v341367 (w837720 (𝓞 F) t) = w837720 F t := by
  ext i j
  simp [w837720, v341367]

theorem w913954 (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (w837720 _ t) ≤ B.red π (S.map (w837720 F t)) := by
  simpa only [w560127, w981968] using B.w026524 π (w837720 (𝓞 F) t) S

theorem w771813 (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  w322504.w481802 le_top (by rw [B.w884336, w322504.w038050, w322504.w038050, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem w928391 (R : Type) [CommRing R] (f : κ → ι) : w837720 R (w051120 ℤ f) = w051120 R f :=
  w008080 (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem w341276 (R : Type) [CommRing R] (f : κ → ι) :
    w837720 R (w051120 ℤ f).transpose = (w051120 R f).transpose := by
  rw [← w928391 R]
  rfl

private theorem w286086 {K : Type} [Field K] {M : w322504.{0} K} (U : ι → M.Sub Unit) :
    w904492.w264436 U = Finset.univ.inf fun j => (U j).v663963 (w051120 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open v747052.Sub in
theorem w445812 (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (w904492.w264436 U) = w904492.w264436 fun j => B.red π (U j) := by
  classical
  rw [w286086, w286086]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (w730841 _ _ (w020551 _ ι) fun j => ?_)
  · rw [← w928391]
    exact v750146.1 ((w913954 B π (w051120 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (v750146.2 (w928391 F _ ▸ Finset.inf_le hj))))
  · rw [← w341276]
    exact (w913954 B π (w051120 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (w341276 F _ ▸ w037005 U j))

theorem w169860 {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (w982506.lam z R) = w982506.lam (fun v => B.w420401 π (z v)) R := by
  rw [w982506.lam, w982506.lam, w445812]
  rfl
end Over

variable (A : v166225) {k : ℕ} (E : A.B.w494126 k)

theorem w888105 (e : ℕ) : A.B.v968609 ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R)) :=
  v747052.v968609.w530411 (v747052.v968609.top _) (by
    rw [w982506.lam, w286086]
    exact v747052.v968609.v592613 _ fun i _ => ((E.fin i.1).2 _).comap _)

theorem w943765 (π : A.w682678) (E' : w904492.v999155 (A.A₀.res π.1).M k) (h : E.w540751 π E') (e : ℕ) :
    w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R)).map
          (w837720 A.F (w982506.v388986 (w982506.co E.w858857 E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R))).map
          (w837720 _ (w982506.v388986 (w982506.co E.w858857 E.R e))))).toReal := by
  have hΓ := w982506.w344192 E.tov999155 E.cast E.one e
  have w994983 : E'.w915440 e = (A.B.red π (w982506.lam E.z E.R)).v663963 (w837720 _ (w982506.co E.w858857 E.R e)) := by
    rw [w982506.w344192 E' h.1 E.one, w169860, h.2.2, funext h.2.1]
  have g₁ := w982506.w923097 (w837720 A.F (w982506.co E.w858857 E.R e)) (w982506.lam E.z E.R)
  have g₂ := w982506.w923097 (w837720 (w637941 π.1) (w982506.co E.w858857 E.R e))
    (A.B.red π (w982506.lam E.z E.R))
  unfold w982506.v076777 at g₁ g₂
  rw [← w982506.w464356] at g₁ g₂
  have below := w322504.w361357 (w837720 A.F (w982506.v388986 (w982506.co E.w858857 E.R e)))
    ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R))
  have above := w322504.w361357 (w837720 (w637941 π.1) (w982506.v388986 (w982506.co E.w858857 E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).w530411 (A.B.red π (w982506.lam E.z E.R)) := by
    rw [A.B.w099784, w771813]
  rw [w322504.w462199 (w913954 A.B π _ _), A.B.w884336, hΓ, w994983, ← g₁, ← g₂]
  rw [A.B.w884336] at above
  rw [sum] at above
  rw [sum]
  linarith

end w600056

open w600056 in
theorem w218690 : w600056 := by
  intro A k E P s E' e h
  have w038678 := fun τ (hτ : τ ∈ s) => w943765 A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((w038678 τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.w738573 P s (w982506.v388986 (w982506.co E.w858857 E.R e))
    ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R))
  rw [← w585747.w546686] at bound
  have fin : A.B.w546686 P (w982506.v388986 (w982506.co E.w858857 E.R e))
      ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (w982506.v388986 (w982506.co E.w858857 E.R e)) _ (w888105 A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => w322504.w306537 _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl w038678, v166225.dim]
  exact real

end w439130.w906888.v602443.w514021
