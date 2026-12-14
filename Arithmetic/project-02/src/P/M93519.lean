import P.M78966
import P.M90449

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w846465

theorem w960356 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
    {ξ : w672285 W n} {κ : ℝ} (hR : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → w131897 → ZMod (p ^ n)} (w512847 : w369767 (fun ω α => Z α ω)) {w w' : Matrix σ A (v608917 p)}
    (hw : w012146 w) (hw' : w012146 w') (a : σ × Fin n → ℝ≥0) :
    w530770 (ξ Z w' a) (ξ Z w' a) = w225675 (ξ Z w a) ^ 2 := by
  rw [← w206583, hR.gram Z w' a a w512847 hw', hR.gram Z w a a w512847 hw]

theorem w615429 {p : ℕ} [Fact p.Prime] (W : w080701.w630197 p) {k : ℕ}
    {N : Fin k → OnePoint (w080701.w702044 p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M) (hc : c.w106031) (s : OnePoint (w080701.w702044 p)) :
    ∑ v, c.v748064 (N v) (u v) - c.v201174 ≤ w530770 (v568159 p N u s) (c.v892529 s) := by
  classical
  have hle := (w080701.w518792 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [w904492.w628217.w943908, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have w423081 := w904492.w628217.w024730 c (w080701.v090231 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [w080701.w865830] at w423081
  unfold v568159
  rw [w044525]
  linarith

end w846465

open w846465 in
theorem w962571 : w846465 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s w512847 hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s w512847 hw hinj hI hN hs
  have hK : Function.Injective (fun v => w910115 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := w615429 W hK (fun v => ξ Z (w771942 top bot (N v : v608917 p) w) a) c hc.fin (w356867 s)
  rw [hc.fib] at key
  have w795580 := hc.deg
  simp only [w960356 hR w512847 hw (w682013.w530675.w698487 hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w795580
  linarith

end w439130.w906888.w565755.w569116
