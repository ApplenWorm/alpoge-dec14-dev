import P.M62577

noncomputable section
namespace w439130.v262029.v819083.w623282
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

namespace w230798

theorem w074547 {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {e : ℕ} {t : ι → F}
    (h : w536890 e (algebraMap F Ω ∘ t)) : w536890 e t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hz

theorem w772193 {γ β ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ ⊕ β → Ω) :
    v734797.w721449 (fun i => rename (Sum.map Sum.inl id) (Y i)) c ↔ v734797.w721449 Y (c ∘ Sum.inl) := by
  unfold v734797.w721449
  simp only [aeval_rename, Sum.elim_comp_map, Function.comp_id]

end w230798

open w230798 in
theorem w783439 : w230798 := by
  intro hT a G G' w424931 w325820 w361248 F γ σ ι κ _ _ _ _ _ _ _ s r g e 𝒮 ρ c ϑ x Y ha w712974 w107972 hreg w721131 hι w099323 hW
  have hG : ∀ b, b + 2 ≤ G b := w439130.v262029.w988133.v645707.w842788.w188650 w424931.1
  have h2 : G (G g) ≤ G (G (G g)) := (Nat.le_add_right _ 2).trans (hG _)
  obtain ⟨κ', _, V', w140350, hV'⟩ := w361248 γ σ s r (G g) 𝒮 ρ e ha w712974
  have w418518 : card (γ ⊕ Bool) ≤ G (G (G g)) := by
    have := w712974.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ κ' (G (G (G g))) (G (G (G g))) V'
    (fun i => rename (Sum.map Sum.inl id) (Y i)) w418518 hι
    (fun i => w450958.w586498 h2 (w140350 i))
    (fun i => w450958.w903527 (w099323 i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, w537471, w734129⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, w741417, hw⟩ := w325820 γ σ Ω s r (G g) 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha w712974 hvalid w537471 (by rw [w734129]; exact hind)
      exact (w772193 Y c').2 (hW Ω (c' ∘ Sum.inl) z q t₀ w741417 hw))
  obtain ⟨y₀, hy₀⟩ := (hV' F (x ∘ Sum.inl) c ϑ).2 ⟨w107972, hreg, by
    show 𝒮.v724479 c (fun i => x (.inl (e i))) ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [w721131]⟩
  suffices h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω],
      w536890 (2 ^ G' g) (x ∘ Sum.inl) ∨ v734797.w721449 Y (algebraMap F Ω ∘ c) from
    h (AlgebraicClosure F)
  intro Ω _ _ _ _
  have w579418 : ∀ i, aeval (Sum.elim (algebraMap F Ω ∘ (x ∘ Sum.inl))
      (algebraMap F Ω ∘ Sum.elim c fun b => cond b ϑ y₀)) (V' i) = 0 := by
    intro i
    rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]
  rcases hT' Ω _ _ w579418 with w647923 | w050337
  · have hF := w074547 w647923
    have hle := w439130.v262029.w988133.v645707.w842788.w943546 w424931 g
    exact Or.inl (w439130.v262029.w988133.v645707.w842788.w211533 hle hF)
  · have hY := (w772193 Y _).1 w050337
    rw [Function.comp_assoc, Sum.elim_comp_inl] at hY
    exact Or.inr hY

end w439130.v262029.v819083.w623282
