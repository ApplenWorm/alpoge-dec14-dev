module
public import P.M05115
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w192557
open w439130.V w439130.V.w618655
open Fintype (card)

namespace w384897

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨w795580, hsum⟩, w107972⟩ := hx
  exact ⟨H, hH, ⟨w795580.trans hg, hsum.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, w107972⟩

theorem w865084 {G : ℕ → ℕ} (hL : v074912.v602443 G) (E : w198150) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K)
    (hτ : card E.τ ≤ g) (hD : ∀ i, w854558 g E.y (D (E.y i))) (hx : w854558 g E.y x) :
    w854558 (G (G g)) E.y (D x / x) := by
  obtain ⟨w395131, -, -, -, -, -, -, w065240, -⟩ := hL
  have w252782 : w854558 (G g) E.y (D x) := w065240 E g D x ⟨hτ, hτ, hD⟩ hx
  have hinv : w854558 (G g) E.y x⁻¹ := (w395131 E g x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (w395131 E (G g) _ _ w252782 hinv).2.1

end w384897

theorem w993248 : w410188 := by
  intro G hG hL E g s D u hτ hs hD hu
  have hentry : ∀ a i, w854558 (G^[2] g) E.y (Matrix.of (fun a i => D a (u i) / u i) a i) :=
    fun a i => w384897.w865084 hL E g (D a) (u i) hτ (hD a) (hu i)
  have hcard : card (Fin s) ≤ G^[2] g := by
    simpa using hs.trans (hG.w016201 2 g)
  have w557112 : w854558 (G^[3] g) E.y (w693344 D u) := (hL.2.1 E (G^[2] g) (Fin s)).2 _ hcard hentry
  refine ⟨w384897.w968506 (hG.v269580 _).le w557112, ?_⟩
  exact (hL.1 E (G^[3] g) _ _ w557112 w557112).2.2.2.1

end w439130.v262029.w374723.w192557
