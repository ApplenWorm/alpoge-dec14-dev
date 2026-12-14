module

public import P.M33975
public import P.M37007
public import P.M46680
public import P.M44612
public import P.M80859
public import P.M52973

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace w243448

variable {l : ℕ}

theorem w219836 (hl : l.Prime) :
    (w249286 l).natDegree = 2 * l := by
  obtain ⟨c, hc, he⟩ := w979035 hl
  obtain ⟨w795580, hcoeff⟩ := w905002
    (P := (w249286 l).map (Int.castRingHom ℂ))
    (fun τ ↦ (w209591 l τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj]
  exact le_antisymm w795580 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff, hc]; norm_num))

theorem w552102 (hl : l.Prime) :
    (w249286 l).leadingCoeff = -1 := by
  obtain ⟨c, hc, he⟩ := w979035 hl
  obtain ⟨-, hcoeff⟩ := w905002
    (P := (w249286 l).map (Int.castRingHom ℂ))
    (fun τ ↦ (w209591 l τ).symm) he
  rw [Polynomial.leadingCoeff, w219836 hl]
  rw [Polynomial.coeff_map, hc] at hcoeff
  exact Int.cast_injective (α := ℂ) (by simpa using hcoeff)

theorem w891301 (hl : l.Prime) :
    (w249286 l).map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2 := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ, c, hc, he⟩ := w344509 hl
  set E : ℤ[X] := w249286 l + (X ^ l - X) ^ 2 with hE
  have hg : ∀ τ : ℍ, (∏ x ∈ w579006 l, (w695924 τ - w695924 (w476284 x τ))) +
      (w695924 τ ^ l - w695924 τ) ^ 2 = (E.map (Int.castRingHom ℂ)).eval (w695924 τ) := by
    intro τ
    rw [← w209591]
    simp [hE]
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (fun τ ↦ (∏ x ∈ w579006 l, (w695924 τ - w695924 (w476284 x τ))) +
        (w695924 τ ^ l - w695924 τ) ^ 2) (γ • τ) =
      (fun τ ↦ (∏ x ∈ w579006 l, (w695924 τ - w695924 (w476284 x τ))) +
        (w695924 τ ^ l - w695924 τ) ^ 2) τ := by
    intro γ τ
    dsimp only
    rw [hg, hg, w280800]
  have hd := ModularForm.w747391.v478784 hl.pos (fun τ ↦ hinv _ τ) he
  obtain ⟨P, -, w903072, hP⟩ := w700155 (Ideal.span {1 - ζ}) one_pos hinv
    (fun n ↦ hc _) hd
  have w647901 : P.map (algebraMap (integralClosure ℤ ℂ) ℂ) = E.map (Int.castRingHom ℂ) :=
    w358098 fun τ ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hP, hg]
  have hdvd : ∀ n, (l : ℤ) ∣ E.coeff n := by
    intro n
    apply w300145 hl hζ
    have h1 := congrArg (fun Q : ℂ[X] ↦ Q.coeff n) w647901
    simp only [Polynomial.coeff_map] at h1
    have h2 : ((E.coeff n : ℤ) : integralClosure ℤ ℂ) = P.coeff n := by
      apply Subtype.ext
      simpa using h1.symm
    rw [h2]
    exact w903072 n
  have w579418 : E.map (Int.castRingHom (ZMod l)) = 0 := by
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd n)
  have hsum : (w249286 l).map (Int.castRingHom (ZMod l)) + (X ^ l - X) ^ 2 = 0 := by
    simpa [hE, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
      using w579418
  exact eq_neg_of_add_eq_zero_left hsum

end w243448
