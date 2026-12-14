import P.M61969
import P.M35996

noncomputable section
namespace w439130.v262029.w945044
open w439130.w906888.w487073

namespace w147431

theorem w741359 {G : ℕ → ℕ} (hG : w439130.V.w618655.w767388 G) (g : ℕ) : 16 * (g + 4) ^ 4 ≤ G^[6] g := by
  have hb : g + 4 ≤ G^[4] g := hG.w877084 4 g
  have hp : (g + 4) ^ 4 ≤ G^[5] g := hG.v049081 hb (by omega)
  have hc : 16 ≤ G^[5] g := hG.up (i := 2) ((by norm_num : 16 ≤ 1000).trans (hG.w397981 g)) (by norm_num)
  exact hG.v904578 hc hp

theorem w230112 (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega

theorem v498324 (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

end w147431

open w147431 in
theorem w555286 : w147431 := by
  intro h w564485 G G' hL N n k a a' κ E hn
  refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k,
    hL.le ((w230112 N k a a' κ E _ (by omega)).trans (w741359 hL.1 _)) (by norm_num),
    fun Γ k' hk' => h w564485 N n k a a' κ E hn Γ k' ?_⟩
  exact (v498324 N k a a' κ E Γ _ (by omega)).trans
    ((hL.le (w741359 hL.1 _) (by norm_num)).trans hk')

end w439130.v262029.w945044
