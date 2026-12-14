module

public import P.M52719
public import P.M29580
public import P.M50705
public import P.M81087
public import P.M15249
public import P.M86696
public import P.M29016
public import P.M62316
public import P.M81545
public import P.M24581
public import P.M19830
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace w920300.w620515

open NumberField

theorem w224306 {G : Type} [Group G] [Fintype G] {H H' : Subgroup G} (h : H ≤ H') :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = w376962 H (fun _ => 1) g - w376962 H' (fun _ => 1) g) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  obtain ⟨W, w674330, w399631, w514551, ρ, hχ, h0⟩ := w807072 (w001676 (G := G)) (w905217 H')
    (w905217 H) (w470657 h) (fun g => w721273 H' g) (fun g => w721273 H g)
    (fun y _ hy => w300955 H' hy)
  refine ⟨W, w674330, w399631, w514551, ρ, fun g => ?_, h0⟩
  rw [hχ g, w279930, w279930]

theorem w237447 {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = (w376962 (H₁ ⊓ H₂) (fun _ => 1) g + w376962 (H₁ ⊔ H₂) (fun _ => 1) g) -
        (w376962 H₁ (fun _ => 1) g + w376962 H₂ (fun _ => 1) g)) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  have hU : w905217 H₁ ⊔ w905217 H₂ ≤ w905217 (H₁ ⊓ H₂) :=
    sup_le (w470657 inf_le_left) (w470657 inf_le_right)
  have hm : ∀ g, ∀ x ∈ w905217 H₁ ⊔ w905217 H₂, w001676 g x ∈ w905217 H₁ ⊔ w905217 H₂ := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (w721273 H₁ g a ha) (w721273 H₂ g b hb)
  obtain ⟨W, w674330, w399631, w514551, ρ, hχ, h0⟩ := w807072 (w001676 (G := G))
    (w905217 H₁ ⊔ w905217 H₂) (w905217 (H₁ ⊓ H₂)) hU hm (fun g => w721273 _ g)
    (fun y _ hy => Submodule.mem_sup_left (w300955 H₁ hy))
  refine ⟨W, w674330, w399631, w514551, ρ, fun g => ?_, h0⟩
  have hs := w863648 (w001676 g) (w905217 H₁) (w905217 H₂) (w721273 H₁ g)
    (w721273 H₂ g)
  rw [w578551, w279930, w279930, w279930] at hs
  rw [hχ g, w279930]
  linear_combination (-1 : ℂ) * hs

section Log

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem w091917 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    w258296 (fun g => φ g - ψ g) s = w258296 φ s - w258296 ψ s := by
  have e : (fun g => φ g - ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℂ) else -1) *
        (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [e, v335278.w178134 Finset.univ (fun b : Bool => if b then (1 : ℂ) else -1)
    (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool, sub_eq_add_neg]

theorem w539098 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    w258296 (fun g => φ g + ψ g) s = w258296 φ s + w258296 ψ s := by
  have e : (fun g => φ g + ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℂ) * (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool]
  rw [e, v335278.w178134 Finset.univ (fun _ : Bool => (1 : ℂ)) (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool]

end Log

theorem w579001 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra K M] [IsGalois K M] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (w258296 (K := ℚ) (L := M) (w376962 (w229611 K M) (fun _ => 1)) s) := by
  rw [← v335278.w298242 (L := M) hs]
  congr 1
  exact (v335278.w677200 (M := M) (fun _ : Gal(M/K) => (1 : ℂ)) hs).symm

theorem w903744 {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois ℚ M] (K : IntermediateField ℚ M₀) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (w258296 (K := ℚ) (L := M) (w376962 (w898837 K M) (fun _ => 1)) s) := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [w579001 (K := K) (M := M) hs, w044374 K]

theorem w621281 (h : w165825) {M : Type} [Field M] [NumberField M]
    [IsGalois ℚ M] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) (h0 : Module.finrank ℂ ρ.invariants = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (w258296 (w682963 ρ) s) = f s := by
  obtain ⟨hex, hP⟩ := h ℚ M W ρ
  choose P w403388 using hex
  obtain ⟨f, hf, w728137⟩ := hP P w403388
  refine ⟨f, hf, fun s hs => ?_⟩
  have h1 := w728137 s hs
  rw [h0, pow_zero, div_one] at h1
  exact (v335278.w434123 ρ P w403388 hs).unique h1

theorem w778041 (h : w165825) : w552363 := by
  intro K L _ _ _ _ _
  obtain ⟨M, _, _, _, _, _, _, _⟩ := w134787.w070653 K L
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := w224306 (w404332 (K := K) (L := L) (M := M))
  obtain ⟨f, hf, hfe⟩ := w621281 h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [w579001 (K := L) (M := M) hs, w579001 (K := K) (M := M) hs, ← hfe s hs,
    ← Complex.exp_add]
  congr 1
  have hc : w682963 ρ = fun g => w376962 (w229611 L M) (fun _ => 1) g -
      w376962 (w229611 K M) (fun _ => 1) g := funext fun g => hχ g
  rw [hc, w091917 _ _ hs]
  ring

theorem w233032 (h : w165825) : w158968 := by
  intro M₀ _ _ K₁ K₂
  obtain ⟨M, _, _, w473920, _, w769206, _, w638290⟩ := w134787.w070653 ℚ M₀
  clear w638290 w769206 w473920
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := w237447 (w898837 K₁ M) (w898837 K₂ M)
  obtain ⟨f, hf, hfe⟩ := w621281 h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [w903744 (M := M) (K₁ ⊔ K₂) hs, w903744 (M := M) (K₁ ⊓ K₂) hs,
    w903744 (M := M) K₁ hs, w903744 (M := M) K₂ hs, w568400, w373810,
    ← hfe s hs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : w682963 ρ = fun g =>
      (w376962 (w898837 K₁ M ⊓ w898837 K₂ M) (fun _ => 1) g +
        w376962 (w898837 K₁ M ⊔ w898837 K₂ M) (fun _ => 1) g) -
      (w376962 (w898837 K₁ M) (fun _ => 1) g + w376962 (w898837 K₂ M) (fun _ => 1) g) :=
    funext fun g => hχ g
  rw [hc, w091917 _ _ hs, w539098 _ _ hs, w539098 _ _ hs]
  ring

end w920300.w620515
