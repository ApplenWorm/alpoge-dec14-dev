import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M07951
import P.M73695

open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

theorem v008408 : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), w421579 Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : w529675 (Fin g) (R g), σ (w385834 Ω (v382633 (w837989 b)) / c) = w385834 Ω (v382633 (w837989 b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, w239205.w140551 (fun t : ℚ => ex t) (fun a => w385834 Ω (v382633 a) / c) σ N U ∧
        ∀ l ∈ w123946.w829584 (Fin g), ∃ l' ∈ w123946.w829584 (Fin g), U l = l + 32 • l' :=
  w850056 (w212951.imp fun _ h g r => h.2 g r ℂ)

end w357067.K.w196953

end
