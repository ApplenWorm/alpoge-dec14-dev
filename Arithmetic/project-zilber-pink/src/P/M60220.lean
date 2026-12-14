import P.M23460
import P.M89270
import P.M97688
import P.M61730
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open v568754 (v795964)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y : w295602 D.n ℝ} {B₀ : w196953 D.L D.y₀}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
end
section
variable (h : w775528 D l r τ B q) (hB : w012146 D.L D.y₀ D.y₀ B₀) {𝒥 : w295602 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : w704041 l τ B₀ p b 𝒥 C)
  (hy : y ∈ w409063 D (w093127 l))
include hB
include P hy
end
theorem w880222 (k : w738794) (w293067 : w399838.w930260.w883958) (nu : w386569) (w398810 : w349292) (w652651 : w017897) (sp : w239772) (w456816 : w325972) (w292208 : w190459) : w569026.w055031 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, w499379 h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 w915672 x hx => ?_⟩
    replace h := w005415 h (Nat.le_add_right B (w825663 D.L ℤ).det.natAbs)
    have w456038 : |(w825663 D.L ℤ).det| ≤ (B + (w825663 D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := w964983.P.v761929 (D := D)
    obtain ⟨C', P⟩ := w839649 h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (w580895 w456816 w292208 n g q).v346426 D l r τ _ n1 s1 w456038 h x hx
    obtain ⟨_, _, _, -, t⟩ := (w341605 w293067 nu w398810 w652651 sp n g q).v346426 D l r τ _ n1 s1 w456038 h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact v048702 h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, w915672⟩ hx⟩
end w581521.w926680.R
