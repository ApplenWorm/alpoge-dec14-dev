import P.M61470
import P.M50417
import P.M00395
set_option autoImplicit false

namespace w258468.w819519.C
open w258468.C

theorem w353355 (w988774 : w258468.C.w605964) (w706332 : w803620.w015025) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ]
    [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : w803620.w387038 z D) (μ : ValuationSubring K → ℕ) (a b : ℕ) :
    w608293 D μ a * w608293 D μ b ≤ w608293 D μ (a + b) :=
  have r := fun m => ((w988774 k K f.fg σ z D f).1 μ m).1
  Submodule.mul_le.2 fun _ p _ q => (r _ _).2 (by simpa only [mul_one] using w242624 w706332 f ((r _ _).1 p) ((r _ _).1 q))

theorem v542752 (w988774 : w258468.C.w605964) (w499190 : w803620.w681056) (w706332 : w803620.w015025) (w676138 : w803620.w846000) (w840570 : w803620.w931621) : w258468.C.w329354 := by
  rintro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top f' μ l w379032 ⟨w702372, u, g, tb, n, hg⟩
  have r := (w988774 k K f.fg σ z D f).1 μ
  have h := low fun a m => ((r l).1 _).1 (hg a m)
  obtain ⟨c, c0, hc⟩ := v280951 w706332 f w676138 w840570 tb n h
  obtain ⟨S, hS⟩ := f.fg
  obtain ⟨d, d0, L, hd⟩ := den w706332 f w499190 tb n h (Subtype.val : S → K)
  exact ⟨fun c c' => ⟨v704198 (fun a => (r a).2.1 w379032) c, w204465 (w353355 w988774 w706332 f μ) c c'⟩, w907786 (w353355 w988774 w706332 f μ) (((r 0).1 _).2 w586492)
    (fun a => (r a).2.1 w379032) (v159054 f.tb f'.tb.1) top w702372 tb.1 n c0 d0 hg (((r _).1 _).2 hc) hS fun a m =>
      ((r _).1 _).2 (hd a (m.imp_right fun q => ⟨⟨a, q⟩, rfl⟩))⟩

end w258468.w819519.C
