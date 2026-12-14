import P.M67880
set_option autoImplicit false

namespace w299695.X
open w810138
variable {g : ℕ} {𝓕 : Set (w300491 g → ℂ)} {Γ : Subgroup (w467740 g)}

theorem w608900 (h : v006856 𝓕 Γ) (W : Set (w300491 g)) : BddAbove (v043199 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by
    rintro _ ⟨c, c1, c2⟩
    refine ⟨c, c1, fun i => ⟨(c2 i).1, ?_⟩⟩
    obtain ⟨T, -, e⟩ := (c2 i).1.1
    rw [e]; exact Set.sep_subset _ _)

theorem w554663 (h : v006856 𝓕 Γ) (W W' : Set (w300491 g)) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (w608900 h W') fun _ ⟨c, c1, c2⟩ => ⟨c, c1, fun i => ⟨(c2 i).1, (c2 i).2.trans s⟩⟩

theorem w487861 (h : v006856 𝓕 Γ) (W W' : Set (w300491 g)) (hW : w989219 𝓕 W) (hW' : w989219 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, c1, c2⟩ : dim 𝓕 W ∈ v043199 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨hW, subset_rfl⟩⟩ (w608900 h W)
  refine le_csSup (w608900 h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact (c2 _).2.trans_ssubset s
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact c1 Fin.castSucc_lt_succ
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hW', subset_rfl⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨(c2 i).1, (c2 i).2.trans s.subset⟩

theorem w136959 {W T : Set (w300491 g)} (hT : w733592 Γ T) (w970608 : W ⊆ T) :
    w316019 𝓕 Γ W ≤ (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  unfold w316019
  have h : sInf {n | ∃ S, w733592 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, w970608, rfl⟩
  omega

theorem w808193
    (hmono : ∀ W W', W ⊆ W' → dim 𝓕 W ≤ dim 𝓕 W')
    (w464930 : ∀ W, w989219 𝓕 W → ∃ S, IsLeast {S | w733592 Γ S ∧ W ⊆ S} S) {W : Set (w300491 g)}
    (hW : w989219 𝓕 W) :
    ∃ T, w733592 Γ T ∧ W ⊆ T ∧ (∀ T', w733592 Γ T' → W ⊆ T' → T ⊆ T') ∧
      w316019 𝓕 Γ W = (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  obtain ⟨T, ⟨hT, w970608⟩, w800715⟩ := w464930 W hW
  refine ⟨T, hT, w970608, fun T' h₁ h₂ => w800715 ⟨h₁, h₂⟩, ?_⟩
  unfold w316019
  have w713276 : ({n | ∃ S, w733592 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, w970608, rfl⟩
  obtain ⟨S, hS, w328628, hSn⟩ := Nat.sInf_mem w713276
  have h₁ : sInf {n | ∃ S, w733592 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, w970608, rfl⟩
  have h₂ : dim 𝓕 T ≤ dim 𝓕 S := hmono _ _ (w800715 ⟨hS, w328628⟩)
  have h₃ : sInf {n | ∃ S, w733592 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} = dim 𝓕 T := by omega
  rw [h₃]

theorem v738330 (h : v006856 𝓕 Γ) {S V : Set (w300491 g)} (hS : w733592 Γ S) (w361248 : V ⊆ S) :
    ∀ W, w018698 𝓕 Γ S V W → ∃ Q, (w061664 𝓕 Γ V Q ∧ w018698 𝓕 Γ S V Q) ∧ W ⊆ Q := by
  have hmono := w554663 h
  have hlt := w487861 h
  rintro W ⟨T, hT, -, w955476, hdim⟩
  have hW : w989219 𝓕 W := w955476.prop.1
  have hWV : W ⊆ V := fun x hx => (w955476.prop.2 hx).1
  have w970608 : W ⊆ T := fun x hx => (w955476.prop.2 hx).2
  have w633439 : w316019 𝓕 Γ W < (dim 𝓕 S : ℤ) - dim 𝓕 V := by
    have := w136959 (𝓕 := 𝓕) hT w970608
    omega
  set D : Set ℕ := {d | ∃ W', w989219 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    w316019 𝓕 Γ W' ≤ w316019 𝓕 Γ W ∧ dim 𝓕 W' = d}
  have w564942 : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have w269598 : BddAbove D := ⟨dim 𝓕 V, by
    rintro _ ⟨W', -, -, w315812, -, rfl⟩
    exact hmono _ _ w315812⟩
  obtain ⟨U, hU, hWU, hUV, w919999, hdU⟩ := Nat.sSup_mem w564942 w269598
  have w808703 : w061664 𝓕 Γ V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' w111655 => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, w111655, hcon.trans w919999, rfl⟩
    have h₁ := le_csSup w269598 hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', w464930, w966415⟩ := w808193 hmono h.2.2.2 hU
  refine ⟨U, ⟨w808703, T', hT', w464930 S hS (hUV.trans w361248),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, w736002⟩ hUY
    by_contra w012778
    have hss : U ⊂ Y := ⟨hUY, w012778⟩
    have h₁ := w808703.2.2 Y hY hss (w736002.trans Set.inter_subset_left)
    have h₂ := w136959 (𝓕 := 𝓕) hT'
      (w736002.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

theorem w144701 {M κ : ℕ} {C : ℕ → ℕ → ℕ}
    (hs : ∀ Γ : Subgroup (w467740 g), (∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ) → v006856 (w382262 Γ) Γ) (h : v475981 g M C κ) :
    w515881 g M C κ := fun Γ hΓ S V hS hV w361248 δ D e K he hK hc => by
  obtain ⟨f1, f2, w207706⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨{Q | w061664 (w382262 Γ) Γ V Q ∧ w018698 (w382262 Γ) Γ S V Q}, f1.subset fun _ a => a.1,
    le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ a => a.1) f1)) f2, fun Q a => ⟨a.2, w207706 Q a.1⟩,
    v738330 (hs Γ hΓ) hS w361248⟩

theorem w627700 (w512847 : w789668) (h : w374723) : w178235 := fun g M h0 h1 =>
  w144701 (fun Γ hΓ => (w512847 g Γ ⟨M, h0, hΓ⟩).1) (h g M h0 h1)

end w299695.X
