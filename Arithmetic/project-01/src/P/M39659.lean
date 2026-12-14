import P.M61969
import P.M35996

noncomputable section
namespace w439130.v262029.w945044
open w439130.w906888.w487073

namespace w653397

theorem w105285 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g : ℕ) (C : ℝ)
    (hcard : Fintype.card ζ + Fintype.card φ + A ≤ g) (hC : C ≤ g) :
    w565547 ζ φ A C ≤ 100 * (g + 2) ^ 4 := by
  unfold w565547
  rw [Nat.ceil_le]
  have hs : ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ≤ (g : ℝ) + 2 := by
    have : Fintype.card ζ + Fintype.card φ + 2 ≤ g + 2 := by omega
    exact_mod_cast this
  have hA : (A : ℝ) + 2 ≤ (g : ℝ) + 2 := by
    have : A ≤ g := by omega
    exact_mod_cast Nat.add_le_add_right this 2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hm : max C 0 + 1 ≤ (g : ℝ) + 2 := by
    have : max C 0 ≤ g := max_le hC hg
    linarith
  have hs₀ : (0 : ℝ) ≤ ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm₀ : (0 : ℝ) ≤ max C 0 + 1 := by have := le_max_right C 0; linarith
  calc 100 * ((A : ℝ) + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)
      ≤ 100 * ((g : ℝ) + 2) * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) := by gcongr
    _ = ((100 * (g + 2) ^ 4 : ℕ) : ℝ) := by push_cast; ring

theorem w754384 {G : ℕ → ℕ} (hG : w439130.V.w618655.w767388 G) (g : ℕ) : 100 * (g + 2) ^ 4 ≤ G^[4] g := by
  have h₂ : 1000 ≤ G^[2] g := hG.w397981 g
  have hb : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.w188650 g) (by norm_num)
  have hp : (g + 2) ^ 4 ≤ G^[3] g := hG.v049081 hb (by omega)
  have hc : 100 ≤ G^[3] g := hG.up (i := 2) (by omega) (by norm_num)
  exact hG.v904578 hc hp

end w653397

open w653397 in
theorem w593960 : w653397 := by
  intro h den dom w067924 G G' hL ζ φ _ _ A g C hcard hC
  refine ⟨w565547 ζ φ A C, ?_, h den dom w067924 ζ φ A C⟩
  exact hL.le ((w105285 ζ φ A g C hcard hC).trans (w754384 hL.1 g)) (by norm_num)

end w439130.v262029.w945044
