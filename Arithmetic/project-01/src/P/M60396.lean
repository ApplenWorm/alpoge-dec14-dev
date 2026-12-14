import P.M32608
import P.M52166

set_option autoImplicit false
noncomputable section
namespace w803620.w897272
open IntermediateField GT w955610 Submodule Set
open w848704 (w687479)

theorem w079738 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ v825352 φ G ↔ ∃ g ∈ G, (g, b) ∈ w779923 φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, w357954.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (w357954.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem v220345 : w803620.w109474 := by
  intro w676138 w102785 _ w499190 w641148 w236196 model fin step Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s fg tb w269440 w592866 lo hc hs gt
  have := w684624 w687479 Ω
  have := w684624 w687479 (adjoin w687479 (range s))
  have hc' := fun c => w357954.2 (hc c)
  have hs' := fun j => w357954.2 (hs j)
  obtain ⟨b, a, y', hy, b'⟩ := frames w102785 fg tb w269440 w592866 hc' hs'
  obtain ⟨D, f, -⟩ := (w676138 Ω L (fg.top Ω) κ y b).1
  obtain ⟨Δ, f', -⟩ := (w676138 _ S gt.1 κ y' b').1
  obtain ⟨M, x', θ, e, N, w457948⟩ := model _ S gt.1 κ y' Δ f' gt
  choose x hx using fun m => w592866 (x' m)
  refine v761359 w499190 w641148 w236196 fin f (fun m => (x m).1) (N + e * (Fintype.card κ + 1)) ((Fintype.card κ + 1) * e) fun J =>
    ⟨(Fintype.card κ * J + 1) * e, Nat.mul_pos (Nat.succ_pos _) w457948.pos, by nlinarith [Nat.zero_le (Fintype.card κ * e), Nat.zero_le (e * J)], ?_⟩
  obtain ⟨g, li, m⟩ := v896483 (k := w687479) (F := fun w => w296947 D w fun O => ht (fun m => (x m).1) O ^ (N + e * (Fintype.card κ + 1))) (w397363 hc' hs')
    (fun _ _ h => v784864 hc' tb w269440.2.1 hs' a h) b'.1 w457948
    (fun c p => (v929462 (fun m => w357954.2 ⟨(x m).2, hx m⟩) _ c p).imp fun _ q => ⟨w106561.2 fun O _ => w622566.2 (q.1 O), q.2⟩)
    (fun ρ w c h r p => (w079738.1 (step Ω L S τ κ t y i O φ s y' D Δ fg tb w269440 w592866 lo hc hs (fun j => w357954.1 (hy j)) f f' M _ x' ρ _ w c
      (fun r p => w079738.2 ((h r p).imp fun _ q => ⟨w106561.1 q.1, q.2⟩)) r p)).imp fun _ q => ⟨w106561.2 q.1, q.2⟩) J
  exact ⟨g, li, fun α => w106561.1 (m α)⟩
end w803620.w897272
