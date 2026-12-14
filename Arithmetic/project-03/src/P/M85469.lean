module
public import P.M53833

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra w687479 F] {s : w267866} {v : Valuation F ℝ≥0} {K K' : Subfield F} {π : w687479}

public theorem w302273.mono (h : w302273 s v K π) (le : K' ≤ K) (hπ : algebraMap w687479 F π ∈ K') : w302273 s v K' π :=
  ⟨hπ, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (le hx)⟩

public theorem w779133 (h : w399005 s v) : v767183 s v := ⟨h.const, fun x => by
  obtain rfl | x₀ := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨K, π, h₁, -, -, -, h₂⟩ := h.level {x}
  obtain ⟨n, e⟩ := h₂ x (h₁ (by simp)) x₀
  exact ⟨π ^ n, by rw [map_zpow₀, e]⟩⟩

public theorem w084349 (h : v767183 s v) : v810589 s v (AlgHom.id w687479 F) (Algebra.ofId w687479 F) := fun n x hx e => by
  simpa [Algebra.smul_def, mul_comm, h.1] using hx e

public theorem w385220 : w056290 := by
  classical
  intro K₀ hC hU F _ _ s v v' S C w573381 hv'
  obtain ⟨L₀, full, un⟩ := hU s
  obtain ⟨K₁, π₁, s₁, l₁⟩ := w573381.level S
  obtain ⟨K₂, π₂, s₂, l₂⟩ := hv'.level S
  obtain ⟨L₁, π, s₃, l₃⟩ := (K₀.w179966 s).1.level (insert π₁ (insert π₂ C))
  have lv := un w687479 s.v L₁ π (fun _ => rfl) l₃
  generalize hL : Subfield.closure ((L₁ : Set w687479) ∪ algebraMap w687479 w687479 '' L₀) = L at lv
  have w797214 : L₀ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inr ⟨c, hc, rfl⟩)
  have le₁ : L₁ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inl hc)
  have key : ∀ {u : Valuation F ℝ≥0} {K : Subfield F} {ρ}, w399005 s u → (S : Set F) ⊆ K → w302273 s u K ρ → ρ ∈ L →
      w302273 s u (Subfield.closure (S ∪ algebraMap w687479 F '' L)) π := fun {u K ρ} hu sub l hρ => by
    have l' := un F u K ρ hu.const l
    have w := w779133 hu
    have e : w578634 u (Algebra.ofId w687479 F) = s.v := Valuation.ext hu.const
    refine (hC F w687479 F (AlgHom.id _ _) (Algebra.ofId _ _) s u w (L ⊓ Subfield.comap (algebraMap w687479 F)
      (Subfield.closure (K ∪ algebraMap w687479 F '' L₀))) _ L ρ π
      (w084349 w) (fun c hc => (full c hc).imp fun d hd => ⟨⟨w797214 hd.1, Subfield.subset_closure (.inr ⟨d, hd.1, rfl⟩)⟩,
        hd.2⟩) ⟨hρ, l'.1⟩ (fun _ h => h.2) (fun _ h => h.1) l' (e ▸ lv)).1.mono (Subfield.closure_mono
        (Set.union_subset_union (fun x hx => ⟨x, Subfield.subset_closure (.inl (sub hx)), rfl⟩) subset_rfl))
      (Subfield.subset_closure (.inr ⟨π, lv.1, rfl⟩))
  exact ⟨L, π, fun c hc => (full c hc).imp fun d hd => ⟨w797214 hd.1, hd.2⟩, lv.1, fun c hc => le₁ (s₃ (by simp [show c ∈ C from hc])),
    key w573381 s₁ l₁ (le₁ (s₃ (by simp))), key hv' s₂ l₂ (le₁ (s₃ (by simp)))⟩

end w439130.w611278.w561494
