module
public import P.M72557
public import P.M10139
public import P.M22196

@[expose] public section
namespace w439130.v875870

theorem w180213 : w310896 := by
  intro hK w188932 w241891 k _ _ V τ hτ
  obtain ⟨b⟩ := w188932 k V.K V.dim (hK k V)
  obtain ⟨hT, w107538, w197245⟩ := w310896.w739660 b w241891 τ hτ
  exact ⟨fun f => w310896.w929589 hT f, w107538, w197245⟩

end w439130.v875870
