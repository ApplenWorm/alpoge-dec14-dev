import P.M69035
import P.M04007

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.w906888
open w357961.w080701 (w702044 w630197)

theorem w955024 : w652127 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok w469651 D m h s σ k V y a w512847 hM hC w578199 hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (v834982 dep T).Nonempty := ⟨⟨(i, 0), (w578199 i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, w825501 ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (w578199 i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (w578199 i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.w984794, (w512847 dep p W n ζ ξ κ l E hC d.w405995 σ s).2.2.2 ω γ]
    exact G.w764462.w229157 d ⟨⟨(i, 0), (w578199 i).1⟩⟩ hA hN hΔ ω γ

end w439130.w906888.w731238.w893160
