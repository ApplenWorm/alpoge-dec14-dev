import Mathlib
import P.M57542
import P.M86568
import P.M87320

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial Height

theorem C.w063494 : v568754.w790561 := by
  intro L ι κ _ _ _ row J c w513829 hR hc w960916
  obtain ⟨c', hc', hk, hh⟩ := w790561 row J w513829 hR ⟨c, hc, w960916⟩
  refine ⟨c', hc', hk, hh.trans ?_⟩
  have h1 := C.w137641.w671172 (Fintype.card κ)
  have h0 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  linarith

theorem C.w741249 : v568754.w998768 := by
  intro L _ _ m M U w131897 Z w186381 w484989 hU w512847 hcard
  obtain ⟨w213904, w169809, h⟩ := w998768 w186381 hU Z (fun z hz => (w512847 z hz).1) (fun z hz => (w512847 z hz).2) hcard
  exact ⟨w213904, w169809, fun z hz w332046 => by simpa using h z hz w332046⟩

theorem C.w350644 : v568754.w930921 := by
  intro L _ m E G B₀ B₁ w949510 B₁' hG h0 h1 w918091 w860464
  obtain ⟨H, hH, w000881⟩ := w930921 hG B₀ B₁ w949510 B₁' h0 h1 w918091 w860464
  refine ⟨H, hH, fun x y hx hy => ?_⟩
  have w713276 : B₁.eval x ^ m * B₁'.eval y ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  show evalEval x y H = 0 ↔ evalEval (B₀.eval x / B₁.eval x) (w949510.eval y / B₁'.eval y) G = 0
  rw [w000881 x y hx hy, mul_eq_zero, or_iff_right w713276]

theorem C.w307369 : v568754.w570065 := by
  intro L _ m w385834 w112154 w046396
  obtain ⟨⟨F, hcard, hF, -, -, hcov, w459568⟩, ⟨S, hS, w268958⟩, -⟩ := w570065 w112154 w046396
  refine ⟨⟨F, hcard, fun z hz => ?_, fun w131897 w186381 => ⟨(hF w131897 w186381).2.1, fun Z w512847 h1 h2 hc =>
    w459568 w131897 w186381 Z (fun z hz => w512847 z (Finset.mem_coe.mp hz)) h1 h2 hc⟩⟩, S, hS,
    fun x hx h0 => hx (w268958 x h0)⟩
  obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ w195482 w385834 from hz))
  exact ⟨f, hf, hzf⟩

end w018216
