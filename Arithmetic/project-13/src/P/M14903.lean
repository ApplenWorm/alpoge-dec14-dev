import P.M00037

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.Box
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w937309

theorem w560127 (A : v166225) (π : A.w682678) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (w837720 (𝓞 A.F) t).map π.v163401 = w837720 _ t := by
  ext k i
  simp

theorem w981968 (A : v166225) {ι κ : Type} (t : Matrix κ ι ℤ) : v341367 (w837720 (𝓞 A.F) t) = w837720 A.F t := by
  ext k i
  simp

theorem w913954 (A : v166225) (π : A.w682678) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (w837720 _ t) ≤ A.B.red π (S.map (w837720 A.F t)) := by
  simpa only [w560127, w981968] using A.B.w026524 π (w837720 (𝓞 A.F) t) S

theorem w720447 (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.w199037 ℓ S).map t ≤ A.B.w199037 ℓ (S.map (w837720 A.F t)) := by
  simpa only [A.B.w687794, w981968] using A.B.w432884 ℓ (w837720 (𝓞 A.F) t) S

theorem w655092 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : w837720 R (w051120 ℤ f) = w051120 R f :=
  w008080 (Int.castRingHom R) f

theorem w686781 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    w837720 R (w051120 ℤ f).transpose = (w051120 R f).transpose := by
  rw [← w655092 R]
  rfl

theorem w544483 (R : Type) [CommRing R] (J : Type) :
    w837720 R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem w667073 (A : v166225) (π : A.w682678) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (v747052.Sub.v361912 S) ≤ v747052.Sub.v361912 fun j => A.B.red π (S j) := by
  rw [v747052.Sub.w198665 fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => v747052.Sub.v750146.1 ?_
  have h := w913954 A π (w051120 ℤ fun i : Unit => (i, j)) (v747052.Sub.v361912 S)
  rw [w655092, w655092] at h
  refine h.trans ((A.B.red π).mono (v747052.Sub.v750146.2 ?_))
  rw [v747052.Sub.w198665 S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem w518871 (A : v166225) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.w199037 ℓ (S j) ≤ (A.B.w199037 ℓ (v747052.Sub.v361912 S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (w051120 ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, w051120]
  have inc : (S j).map (w837720 A.F (w051120 ℤ fun i : Unit => (i, j)).transpose) ≤ v747052.Sub.v361912 S := by
    rw [w686781]
    exact v747052.Sub.w911958 S j
  have key := v747052.Sub.v146988 (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((w720447 A ℓ _ (S j)).trans ((A.B.w199037 ℓ).mono inc))
  rwa [v747052.Sub.v708928, one, v747052.Sub.v117787] at key

theorem w005567 (A : v166225) (P : Nat.Primes) (s' : Finset (A.v129527 →+* v608917 P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.w199037 P (s.sup S)) (s.sup fun j => A.B.w199037 P (S j)) := by
  have h := A.B.w738573 P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (v747052.Sub.v361912 fun j : s => S j)
  rw [w544483, v747052.Sub.w896079, Finset.univ_eq_attach, Finset.sup_attach s S, w544483] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.w895721 _ ((v747052.Sub.v146988 _ (w667073 A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [v747052.Sub.w896079, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.w895721 _ (Finset.sup_le fun j hj => w518871 A P (fun j : s => S j) (⟨j, hj⟩ : s))

end w937309

open w937309 in
theorem w090523 (fin : w072249) : w937309 := by
  intro A y z R P s' i w971534 w001209 hy hz
  have step : ∀ {K : Type} [Field K] {M : w322504.{0} K} {y z : M.F}, w904492.w327685 y R → w904492.w327685 z R →
      (y ⊞₂ z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (w438137.2 hy).w823686 one_pos (w438137.2 hz) i
  have hfin := (fin A y z R i w971534 w001209 hy hz).1 P
  rw [w978240, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (w005567 A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => w322504.w306537 _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.v040221 ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.v040221 ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.v040221 ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [v166225.w345391, step hy hz, step (v166225.w267651 _ hy) (v166225.w267651 _ hz)]
  simp only [v166225.w345391]
  refine (w919496.w895721 _ (Finset.sup_mono_fun fun j _ => (A.v040221 ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [w919496.rel, inf_eq_right.2 low, w322504.w230914, w322504.w230914, ← w322504.w462199 low]

end w439130.w906888.v602443.Box
