import P.M43977

set_option autoImplicit false
namespace w803620.w897264
theorem w786445 : w803620.w838790 := by
  intro w375114 w511153 k _ _ _ N δ d
  choose μ hμ using w375114 k N
  obtain ⟨B, hB⟩ := w511153 μ k N δ d
  refine ⟨B, fun t ht K hK X hX => ?_⟩
  obtain ⟨𝒵, a, b, c⟩ := hB t ht K hK X hX
  refine ⟨𝒵, a, b, fun Z w512847 => ?_⟩
  obtain ⟨i, e, l, w144888, n⟩ := c Z w512847
  exact ⟨i, w144888.imp fun T h => ⟨fun A m => (h.1 A m).trans l, h.2⟩, fun e' h => n (hμ e Z w144888 e' h)⟩
end w803620.w897264
