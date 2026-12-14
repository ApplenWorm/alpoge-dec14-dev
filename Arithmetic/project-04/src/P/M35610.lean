import P.M33989
import P.M61875
set_option autoImplicit false

namespace w258468.w982976.W
open w258468.W ChevalleyThm.MvPolynomialC

theorem v023688 (K d : ℕ) (h : d + 1 ≤ K) (i : ℕ) : w488775 6 (4 * i) K (numBound K (fun _ => d + 1) i) ∧ w488775 6 (4 * i) K (degBound K (fun _ => d + 1) i) := by
  induction i with
  | zero =>
    rw [numBound_zero, degBound_zero]
    exact ⟨.v570375, .v570375⟩
  | succ i ih =>
    have a : w488775 6 (4 * i + 1 + 1) K (numBound K (fun _ => d + 1) (i + 1)) := by
      rw [numBound_succ]
      exact (ih.1.mul ih.2).mul (.v570375 h)
    refine ⟨a.mono (by omega), ?_⟩
    rw [degBound_succ]
    exact ((a.pow a).mul (ih.2.mono (by omega))).mono (by omega)

theorem rel : w258468.W.w243048 := by
  refine ⟨fun σ => (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1), fun σ => ?_,
    fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => w258468.w144492.v044035 hN X L ξ a b c h ha hb⟩
  have a : w488775 (6 + 1) 4 σ ((σ + 1) ^ σ + 1 + (σ + 1)) := w488775.add (j := 3) (.v639272 (j := 2) (.pow (j := 1) (.v639272 (j := 0) .v570375) .v570375)) (.v639272 (j := 2) .v570375)
  have b : w488775 (6 + 1) 4 σ (4 * (σ + 1)) := w488775.mul (j := 3) (.v952775 (j := 2)) (.v639272 (j := 2) .v570375)
  have c := w488775.v480059 (v023688 ((σ + 1) ^ σ + 1 + (σ + 1)) (σ + 1) (Nat.add_comm 1 (σ + 1) ▸ Nat.add_le_add_right (Nat.le_add_left 1 _) (σ + 1)) (σ + 1)).2 a b
  exact (w488775.mul (j := 6) (.v639272 (j := 5) .v570375) c).mono
end w258468.w982976.W
