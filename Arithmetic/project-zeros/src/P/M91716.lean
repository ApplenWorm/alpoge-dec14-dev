module

public import P.M82948
public import P.M34343
public import P.M00541
public import P.M38741
public import P.M72434
public import P.M14865
public import P.M80685
public import P.M31136

@[expose] public section

namespace w920300

open scoped Classical

open Module

private theorem w849847 {H W : Type} [Group H] [AddCommGroup W]
    [Module ℂ W] [Subsingleton W] (τ : Representation ℂ H W) :
    τ.character = fun _ => 0 := by
  funext h
  have : τ h = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [Representation.character, this, map_zero]

private theorem v107087 (n : ℕ) : ∀ (H : Type) [Group H] [Fintype H], Nat.card H ≤ n →
    w247239 H → ∀ (m : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), finrank ℂ W ≤ m → w965868 τ.character := by
  induction n with
  | zero =>
    intro H _ _ hc
    have := Nat.card_pos (α := H)
    omega
  | succ n ihn =>
    intro H _ _ hc hH m
    induction m with
    | zero =>
      intro W _ _ _ τ hm
      have : Subsingleton W := Module.finrank_zero_iff.mp (show finrank ℂ W = 0 by omega)
      rw [w849847]
      exact w411988
    | succ m w728601 =>
      intro W _ _ _ τ hm
      by_cases hW : Nontrivial W
      swap
      · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
        rw [w849847]
        exact w411988
      by_cases hirr : w301290 τ
      swap
      · obtain ⟨W₁, W₂, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hsum⟩ :=
          w160243 τ hW hirr
        have := (w728601 W₁ τ₁ (by omega)).add (w728601 W₂ τ₂ (by omega))
        convert this using 1
        funext h
        exact hsum h
      by_cases w363334 : Function.Injective τ
      swap
      · obtain ⟨Q, _, _, π, τ', hπ, hQ, rfl⟩ := w110109 τ w363334
        have w398051 : Nat.card Q ≤ n := by
          rw [Nat.card_eq_fintype_card] at hc ⊢
          omega
        have := ihn Q w398051 (hH.v736119 π hπ) (finrank ℂ W) W τ' le_rfl
        exact this.v974263 π hπ
      by_cases hc' : ∀ a b : H, a * b = b * a
      · obtain ⟨ψ, hψ⟩ := w463413 τ hirr hc'
        rw [show τ.character = fun h => (ψ h : ℂ) from funext hψ]
        exact w464180 ψ
      push_neg at hc'
      obtain ⟨A, hA, w539986, hnc⟩ := w558470 hH hc'
      obtain ⟨S, W', _, _, _, τ', hS, hχ⟩ := w298179 τ hirr w363334 A hA w539986 hnc
      have hSn : Nat.card S ≤ n := by
        have h1 : Nat.card S ≤ Nat.card H := Subgroup.card_le_card_group S
        have h2 : Nat.card S ≠ Nat.card H := fun h => hS (Subgroup.card_eq_iff_eq_top S |>.mp h)
        omega
      have := ihn S hSn (hH.v019644 S) (finrank ℂ W') W' τ' le_rfl
      rw [show τ.character = w376962 S τ'.character from funext hχ]
      exact this.w376962 S

theorem w003397 {H : Type} [Group H] [Fintype H] (hH : w247239 H)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) : w965868 τ.character :=
  v107087 _ H le_rfl hH _ W τ le_rfl

end w920300
