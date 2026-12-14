import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w704916
open LieAlgebra LieModule LieAlgebra.IsKilling

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem w866991 (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (γ : Weight ℂ H L) : γ h = -1 ∨ γ h = 0 ∨ γ h = 1 := by
  obtain ⟨x, hx, hx0⟩ := γ.exists_ne_zero
  have e := h3 x
  have w082185 : ⁅(h : L), x⁆ = γ h • x := lie_eq_smul_of_mem_rootSpace (H := H) (α := γ) hx h
  simp only [w082185, lie_smul, smul_smul] at e
  have e1 := sub_eq_zero.mpr e
  rw [← sub_smul] at e1
  have e2 := (smul_eq_zero.mp e1).resolve_right hx0
  have w694113 : γ h * (γ h + 1) * (γ h - 1) = 0 := by linear_combination e2
  rcases mul_eq_zero.mp w694113 with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (by linear_combination h2)
  · exact Or.inr (Or.inr (by linear_combination h1))

theorem w750749 (a b : ℂ) (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (h1 : 3 * a + b = -1 ∨ 3 * a + b = 0 ∨ 3 * a + b = 1)
    (h2 : 3 * a + 2 * b = -1 ∨ 3 * a + 2 * b = 0 ∨ 3 * a + 2 * b = 1) : a = 0 ∧ b = 0 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> (try norm_num at h1) <;> (try norm_num at h2) <;> (try norm_num)

theorem w973648 (α : Weight ℂ H L) (hα : α.IsNonZero) : α ∈ H.root :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩

theorem w476263 (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (hinj : ∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0)
    (α β : Weight ℂ H L) (hα : α.IsNonZero) : chainLength α β ≤ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have w056674 : chainLength α (chainTop α β) = chainLength α β :=
    chainLength_of_eq_zsmul_add α β (chainTop α β) (chainTopCoeff α β : ℤ) (coe_chainTop α β)
  have hγt : chainTopCoeff α (chainTop α β) = 0 := by
    have := chainTopCoeff_of_eq_zsmul_add α β hα (chainTop α β) _ (coe_chainTop α β)
    omega
  have w107972 : (chainTop α β) (coroot α) = (chainLength α β : ℂ) := by
    rw [apply_coroot_eq_cast' α (chainTop α β), hγt, w056674]
    push_cast; ring
  have hγ : (chainTop α β).IsNonZero := by
    intro hz
    have h0 : (chainTop α β) (coroot α) = 0 := congr_fun hz (coroot α)
    rw [h0] at w107972
    have : (chainLength α β : ℂ) = 0 := w107972.symm
    norm_cast at this
    omega
  let w430405 : H.root := ⟨α, w973648 α hα⟩
  let w514469 : H.root := ⟨chainTop α β, w973648 _ hγ⟩
  have e1 := (rootSystem H).algebraMap_pairingIn ℤ w514469 w430405
  rw [rootSystem_pairing_apply, algebraMap_int_eq, eq_intCast] at e1
  have hpi : (rootSystem H).pairingIn ℤ w514469 w430405 = chainLength α β := by
    exact_mod_cast e1.trans w107972
  have hmem := (rootSystem H).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed w514469 w430405
  rw [hpi] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have w977972 : (rootSystem H).pairingIn ℤ w514469 w430405 = 3 := by rw [hpi]; omega
  letI : (rootSystem H).EmbeddedG2 := RootPairing.EmbeddedG2.ofPairingInThree (rootSystem H) w514469 w430405 w977972
  have w573381 : ∀ i : H.root, ((rootSystem H).root i) h = -1 ∨ ((rootSystem H).root i) h = 0 ∨
      ((rootSystem H).root i) h = 1 := fun i => w866991 h h3 i.1
  have w694113 : ((rootSystem H).root (RootPairing.EmbeddedG2.threeShortAddLong (rootSystem H))) h =
      3 * ((rootSystem H).root (RootPairing.EmbeddedG2.short (rootSystem H))) h +
        ((rootSystem H).root (RootPairing.EmbeddedG2.long (rootSystem H))) h := by
    have := congrArg (fun f : Module.Dual ℂ H => f h)
      (RootPairing.EmbeddedG2.threeShortAddLongRoot_eq (rootSystem H))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  have w033666 : ((rootSystem H).root (RootPairing.EmbeddedG2.threeShortAddTwoLong (rootSystem H))) h =
      3 * ((rootSystem H).root (RootPairing.EmbeddedG2.short (rootSystem H))) h +
        2 * ((rootSystem H).root (RootPairing.EmbeddedG2.long (rootSystem H))) h := by
    have := congrArg (fun f : Module.Dual ℂ H => f h)
      (RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq (rootSystem H))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  have h1 := w573381 (RootPairing.EmbeddedG2.threeShortAddLong (rootSystem H))
  have h2 := w573381 (RootPairing.EmbeddedG2.threeShortAddTwoLong (rootSystem H))
  rw [w694113] at h1
  rw [w033666] at h2
  obtain ⟨ha0, w055743⟩ := w750749 _ _ (w573381 _) (w573381 _) h1 h2
  have w477261 : ∀ x ∈ Submodule.span ℤ {RootPairing.EmbeddedG2.longRoot (rootSystem H),
      RootPairing.EmbeddedG2.shortRoot (rootSystem H)}, x h = 0 := by
    intro x hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact w055743
      · exact ha0
    | zero => simp
    | add y w _ _ hy hw => simp [hy, hw]
    | smul n y _ hy => simp [hy]
  have w264725 : ∀ x ∈ RootPairing.EmbeddedG2.allRoots (rootSystem H), x h = 0 := fun x hx =>
    w477261 x (RootPairing.EmbeddedG2.mem_span_of_mem_allRoots (rootSystem H) hx)
  have w066438 : α h = 0 := ha0
  obtain ⟨z, hz, w333658⟩ := α.exists_ne_zero
  apply w333658
  apply hinj
  have key : ∀ (χ : H → ℂ), ∀ y ∈ genWeightSpace L χ, ⁅z, ⁅(h : L), y⁆⁆ = 0 := by
    intro χ y hy
    by_cases hχ : genWeightSpace L χ = ⊥
    · rw [hχ] at hy
      rw [(LieSubmodule.mem_bot y).mp hy]; simp
    let δ : Weight ℂ H L := ⟨χ, hχ⟩
    have w003143 : ⁅(h : L), y⁆ = χ h • y := lie_eq_smul_of_mem_rootSpace (H := H) (α := χ) hy h
    rw [w003143, lie_smul]
    by_cases w797538 : χ h = 0
    · rw [w797538, zero_smul]
    have hδ : δ.IsNonZero := fun hz' => w797538 (congr_fun hz' h)
    suffices w652398 : ⁅z, y⁆ = 0 by rw [w652398, smul_zero]
    have hzy := lie_mem_genWeightSpace_of_mem_genWeightSpace hz hy
    by_cases hε : genWeightSpace L ((α : H → ℂ) + χ) = ⊥
    · rw [hε] at hzy; exact (LieSubmodule.mem_bot _).mp hzy
    exfalso
    let ε : Weight ℂ H L := ⟨(α : H → ℂ) + χ, hε⟩
    have w301124 : ε h ≠ 0 := by
      show (α : H → ℂ) h + χ h ≠ 0
      rw [w066438, zero_add]; exact w797538
    have hε0 : ε.IsNonZero := fun hz' => w301124 (congr_fun hz' h)
    let w512468 : H.root := ⟨δ, w973648 δ hδ⟩
    let w434502 : H.root := ⟨ε, w973648 ε hε0⟩
    have hnot : ∀ i : H.root, (i.1 : H → ℂ) h ≠ 0 →
        (rootSystem H).root i ∉ RootPairing.EmbeddedG2.allRoots (rootSystem H) :=
      fun i hi hm => hi (w264725 _ hm)
    obtain ⟨⟨p1, -⟩, -⟩ := (RootPairing.EmbeddedG2.isOrthogonal_short_and_long (rootSystem H) (hnot w512468 w797538))
    obtain ⟨⟨p2, -⟩, -⟩ := (RootPairing.EmbeddedG2.isOrthogonal_short_and_long (rootSystem H) (hnot w434502 w301124))
    have w087246 : δ (coroot α) = 0 := p1
    have w105579 : ε (coroot α) = 0 := p2
    have w358612 : ε (coroot α) = α (coroot α) + δ (coroot α) := rfl
    rw [w358612, w087246, root_apply_coroot hα] at w105579
    norm_num at w105579
  intro y
  have hy : y ∈ (⊤ : LieSubmodule ℂ H L) := LieSubmodule.mem_top y
  rw [← iSup_genWeightSpace_eq_top ℂ H L] at hy
  induction hy using LieSubmodule.iSup_induction' with
  | mem χ y hy => exact key χ y hy
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, lie_add, h₁, h₂, add_zero]

end

end w581521.w704916
