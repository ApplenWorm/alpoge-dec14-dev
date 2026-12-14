import Mathlib
import P.M21610
import P.M63649
import P.M11101
import P.M85095
import P.M96409
import P.M11106

set_option autoImplicit false
noncomputable section
namespace v805736.w199456
open Matrix Complex w810138
variable {g : ℕ}

theorem w963817 (a b : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 (a * b).1 τ = v089970 a.1 (v089970 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  rw [h1, h1, h1, Submonoid.coe_mul, show v886128 (a.1 * b.1) = v886128 a.1 * v886128 b.1 from
    Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1
theorem w893910 (a : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 a.1 τ ∈ w499241 g := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1
theorem v834731 {τ : w300491 g} : v089970 (1 : w467740 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := w465531 g
  rw [h1, OneMemClass.coe_one, show v886128 (1 : v460876 g ℤ) = 1 by simp [v886128]]
  exact (h3 τ).1
theorem w674475 (a : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 a⁻¹.1 (v089970 a.1 τ) = τ := by
  rw [← w963817 _ _ hτ, inv_mul_cancel, v834731]
theorem w009097 (a : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 a.1 (v089970 a⁻¹.1 τ) = τ := by
  rw [← w963817 _ _ hτ, mul_inv_cancel, v834731]
theorem w991208 (a : w467740 g) : ContinuousOn (v089970 a.1) (w499241 g) := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  rw [show v089970 a.1 = w913766 (v886128 a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

def w140045 (W : Set (w300491 g)) (u : w300491 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ W}
def v959090 (W : Set (w300491 g)) : Subgroup (w467740 g) where
  carrier := {γ | ∀ τ ∈ w499241 g, v089970 γ.1 τ ∈ W ↔ τ ∈ W}
  mul_mem' := fun {a b} ha hb τ hτ => by rw [w963817 _ _ hτ, ha _ (w893910 b hτ), hb τ hτ]
  one_mem' := fun τ _ => by rw [v834731]
  inv_mem' := fun {a} ha τ hτ => by rw [← ha _ (w893910 a⁻¹ hτ), w009097 _ hτ]
structure w415338 (M : ℕ) (W : Set (w300491 g)) (Δ : Subgroup (w467740 g)) : Prop where
  le : Δ ≤ w006465 g M
  w374330 : Δ ≤ v959090 W
  fin : (Δ.subgroupOf (v959090 W)).FiniteIndex
structure w543006 (W : Set (w300491 g)) (Δ : Subgroup (w467740 g)) (M b : ℕ) (u : w300491 g → ℂ) : Prop where
  w499379 : w140045 W u
  inv : ∀ τ ∈ W, ∀ τ' ∈ W, ∀ s : ℂ, (∃ δ ∈ Δ, τ' = v089970 δ.1 τ) ∧ w814753 M τ' = s • w814753 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ W, ‖u τ‖ ≤ C * ‖w814753 M τ‖ ^ b

variable {W : Set (w300491 g)} {Δ : Subgroup (w467740 g)} {M : ℕ} {u : w300491 g → ℂ}
theorem w000241 {b : ℕ} (hW : W ⊆ w499241 g) (h : w429824 M b u) : w543006 W Δ M b u :=
  ⟨h.w499379.mono fun _ hx => hW hx, fun τ hτ τ' hτ' s e => h.inv τ (hW hτ) τ' (hW hτ') s e.2,
    h.bdd.imp fun _ hC τ hτ => hC τ (hW hτ)⟩
theorem w947354 {𝒯 : Finset (Finset (w529675 g M))} (hL : w816164 g M 𝒯) (W : Set (w300491 g)) : w415338 M W (w006465 g M ⊓ v959090 W) := by
  have := (w146316 g M 𝒯 hL).2.2.1
  exact ⟨inf_le_left, inf_le_right, by rw [Subgroup.inf_subgroupOf_right]; infer_instance⟩
theorem w365057 {τ₀ : w300491 g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → w300491 g} (hΦ : w289150 W τ₀ m D Φ)
    (hu : w140045 W u) : DifferentiableOn ℂ (fun w => u (Φ w)) D :=
  DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) hu hΦ.w499379 fun w hw => hΦ.w373349.le ⟨w, hw, rfl⟩
theorem w875292 (γ : w467740 g) (σ S : w300491 g) (hu : w140045 W u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ w499241 g)
    (hz' : ∀ᶠ w in nhds z, v089970 γ.1 (σ + w • S) ∈ W) : DifferentiableAt ℂ (fun w : ℂ => u (v089970 γ.1 (σ + w • S))) z := by
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => v089970 γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      w528001.w846131 w465531 γ σ S (u := fun τ => τ i j)
        (show Differentiable ℂ fun τ : Fin g → Fin g → ℂ => τ i j by fun_prop).differentiableOn hz
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => v089970 γ.1 (σ + w • S) i j)
      {w | v089970 γ.1 (σ + w • S) ∈ W} {τ | Matrix.of τ ∈ W} := fun w hw => hw
  exact ((hu _ (hmaps hz'.self_of_nhds)).comp z hh.differentiableWithinAt hmaps).differentiableAt hz'

theorem v037707 {𝔩 : Lie g} {τ₀ : w300491 g} (hN : w496948 𝔩 τ₀) (hΔ : w415338 M (v460018 𝔩 τ₀) Δ) {C : Set (w300491 g)} (hC : C ⊆ w499241 g)
    (hc : IsCompact C) : ∃ K ⊆ v460018 𝔩 τ₀, IsCompact K ∧ ∀ (γ : w467740 g), ∀ τ ∈ v460018 𝔩 τ₀, v089970 γ.1 τ ∈ C → τ ∈ w059429 Δ K := by
  have h1 := (w458990 g 𝔩 τ₀ hN).1 C hC hc
  choose y hy using fun Z : w537560 (v460018 𝔩 τ₀) C => Z.2.1
  have := h1.to_subtype
  have := hΔ.fin
  have h2 : IsCompact (⋃ p : w537560 (v460018 𝔩 τ₀) C × (v959090 (v460018 𝔩 τ₀) ⧸ Δ.subgroupOf (v959090 (v460018 𝔩 τ₀))),
      v089970 (y p.1 * p.2.out.1)⁻¹.1 '' C) :=
    isCompact_iUnion fun p => hc.image_of_continuousOn ((w991208 _).mono hC)
  refine ⟨_, Set.inter_subset_left, h2.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    Set.inter_subset_right, fun γ τ hτ hγ => ?_⟩
  · have h3 := h2.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    obtain ⟨p, x', h4, rfl⟩ := Set.mem_iUnion.1 h3
    exact ⟨(w504161 g _ _ hN).2.2.1 _ (w893910 _ (hC h4)) (closure_mono Set.inter_subset_left hx), h3⟩
  · let Z : w537560 (v460018 𝔩 τ₀) C := ⟨v089970 γ.1 '' v460018 𝔩 τ₀, ⟨γ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hγ⟩
    have e : v089970 γ.1 '' v460018 𝔩 τ₀ = v089970 (y Z).1 '' v460018 𝔩 τ₀ := hy Z
    have k : (y Z)⁻¹ * γ ∈ v959090 (v460018 𝔩 τ₀) := fun σ hσ => by
      rw [w963817 _ _ hσ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w, hw, e1⟩ := e.ge ⟨_, h, rfl⟩
        have e2 := congrArg (v089970 γ⁻¹.1) e1
        rw [w009097 _ (w893910 _ hσ), w674475 _ hw.1, w674475 _ hσ] at e2
        exact e2 ▸ hw
      · obtain ⟨w, hw, e1⟩ := e.le ⟨_, h, rfl⟩
        rwa [← e1, w674475 _ hw.1]
    let q : v959090 (v460018 𝔩 τ₀) ⧸ Δ.subgroupOf (v959090 (v460018 𝔩 τ₀)) := QuotientGroup.mk ⟨_, k⟩
    have d : (y Z * q.out.1)⁻¹ * γ ∈ Δ := by
      rw [_root_.mul_inv_rev, mul_assoc]
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (b := ⟨_, k⟩)).1 (QuotientGroup.out_eq' q))
    exact ⟨_, inv_mem d, _, ⟨(hΔ.w374330 d τ hτ.1).2 hτ, Set.mem_iUnion.2 ⟨(Z, q), _, hγ, (w963817 _ _ hτ.1).symm⟩⟩,
      (w674475 _ hτ.1).symm⟩

end v805736.w199456
