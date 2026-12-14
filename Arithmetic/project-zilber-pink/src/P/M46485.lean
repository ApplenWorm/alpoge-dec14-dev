import Mathlib
import P.M83901
import P.M28778
import P.M52091
import P.M53682
import P.M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I

open scoped MatrixGroups

namespace w556020

theorem w000150 (g : SL(2, ℤ)) (p q : Fin 3 → ℚ) : push g (p + q) = push g p + push g q := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem w512770 (g : SL(2, ℤ)) (t : ℚ) (p : Fin 3 → ℚ) : push g (t • p) = t • push g p := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem w901763 (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) : w059037 (push g p) (push g r) = push g (w059037 p r) := by
  rw [w183422, w433875, one_smul]

theorem w012287 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (w751357 : ∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) (g h : SL(2, ℤ))
    (e : ℚ) (he : e ≠ 0) (h0 : θ (push g ![e, 0, 0]) = push h (θ ![e, 0, 0]))
    (e' : ℚ) (w681963 : e' ≠ 0) (h2 : θ (push g ![0, 0, e']) = push h (θ ![0, 0, e'])) :
    ∀ p, θ (push g p) = push h (θ p) := by
  have w081924 : ∀ p q, θ (push g p) = push h (θ p) → θ (push g q) = push h (θ q) →
      θ (push g (p + q)) = push h (θ (p + q)) := by
    intro p q hp hq
    rw [w000150, map_add, map_add, w000150, hp, hq]
  have w239453 : ∀ (t : ℚ) p, θ (push g p) = push h (θ p) →
      θ (push g (t • p)) = push h (θ (t • p)) := by
    intro t p hp
    rw [w512770, map_smul, map_smul, w512770, hp]
  have w857172 : ∀ p r, θ (push g p) = push h (θ p) → θ (push g r) = push h (θ r) →
      θ (push g (w059037 p r)) = push h (θ (w059037 p r)) := by
    intro p r hp hr
    rw [← w901763, w751357, hp, hr, w751357, w901763]
  have w465394 : θ (push g ![1, 0, 0]) = push h (θ ![1, 0, 0]) := by
    have := w239453 e⁻¹ _ h0
    have w221971 : e⁻¹ • (![e, 0, 0] : Fin 3 → ℚ) = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [he]
    rwa [w221971] at this
  have E2 : θ (push g ![0, 0, 1]) = push h (θ ![0, 0, 1]) := by
    have := w239453 e'⁻¹ _ h2
    have w221971 : e'⁻¹ • (![0, 0, e'] : Fin 3 → ℚ) = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [w681963]
    rwa [w221971] at this
  have w926895 : θ (push g ![0, 1, 0]) = push h (θ ![0, 1, 0]) := by
    have := w239453 (1 / 2) _ (w857172 _ _ w465394 E2)
    rwa [w233680] at this
  exact w424652 (fun q => θ (push g q) = push h (θ q)) w081924 w239453 w465394 w926895 E2

theorem w015950 {n : ℕ} (α0 : w558414 n) {α α' : ℂ → Fin n → ℂ} (h : w767388 α0 α)
    (he : ∀ u ∈ v017302, α u = α' u) : w767388 α0 α' := by
  intro F hF
  rw [← h F hF]
  constructor
  · intro H u hu
    rw [he u hu]
    exact H u hu
  · intro H u hu
    rw [← he u hu]
    exact H u hu

theorem w976343 (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ v017302) : w091073 (g * h) z = w091073 g (w091073 h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  rw [← hτ, w099071.I.w523531, w099071.I.w523531, w099071.I.w523531, mul_smul]

theorem w483034 {n : ℕ} (γ w674276 : Fin n → SL(2, ℤ)) (P : w558414 n) {u : ℂ} (hu : u ∈ v017302) :
    v089970 γ (w040099 w674276 P u) = w040099 (γ * w674276) P u := by
  funext k
  simp only [v089970, w040099, Pi.mul_apply]
  rw [w976343 _ _ (w099071.P.w171634.w857373 P hu k)]

theorem w945830 (w658379 : w932197) : w689812 := by
  intro n X i hi k hk _ θ w751357 hθ γ hγ
  have w264794 : ∀ (w674276 : Fin n → SL(2, ℤ)) (P : w558414 n), Over P X.C →
      w767388 X.α0 (w040099 w674276 P) →
      θ (push (γ i) (w162896 w674276 P X.S0 ⟨i, hi⟩)) = push (γ k) (θ (w162896 w674276 P X.S0 ⟨i, hi⟩)) := by
    intro w674276 P hP hg
    have hξ := w480324 n X w674276 P hP hg
    have hg' : w767388 X.α0 (w040099 (γ * w674276) P) :=
      w015950 _ (hγ _ hg) (fun u hu => w483034 γ w674276 P hu)
    have w474137 := w480324 n X (γ * w674276) P hP hg'
    have e1 := hθ _ hξ
    have e2 := hθ _ w474137
    rw [← w576018 γ w674276 P X.S0 ⟨k, hk⟩, ← w576018 γ w674276 P X.S0 ⟨i, hi⟩, e1] at e2
    exact e2.symm
  obtain ⟨⟨w674276, w047994, hP1, hg1, e, he, hx1⟩, ⟨w780643, w260135, hP2, hg2, e', w681963, hx2⟩⟩ := w658379 n X i hi
  have h0 := w264794 w674276 w047994 hP1 hg1
  have h2 := w264794 w780643 w260135 hP2 hg2
  rw [hx1] at h0
  rw [hx2] at h2
  exact w012287 θ w751357 (γ i) (γ k) e he.ne' h0 e' w681963.ne' h2

end w556020

theorem w873320 (h : w932197) : w689812 := w556020.w945830 h

end w099071.I
