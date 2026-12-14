import P.M39453
import P.M74124

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.Ab.H
export w581521.w643685 (w134706 v413262 w577144 v441415 w943200 w243048 w015360 w433464 w007594 w194740 w809348 v514832 w328365 w457180 w852311 w600750 w449764 w889322 w056619 w212028 w867876 w873392)
open Matrix Complex w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 v413262 w134706)
open w964983 (v930430)
open w810138 (w300491 v460876 w143928)
open NormedSpace (exp)
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem w237539 (h : v413262 β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : v413262 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact w643685.P.mono (w643685.P.pow (a j) k) l⟩
theorem w675059 (h : v413262 β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : v413262 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact w643685.P.mono (a i) l⟩
end
variable {D H : w063846} {l l' : w427199 D.n ℚ} {y z : w295602 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : w473129 D.n}
  {t : w427199 D.n ℚ} {B B' : ℕ}

end w581521.w569026.Ab.H
