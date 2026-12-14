import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M98769
import P.M74996
import P.M98714
import P.M57215
import P.M45348
import P.M08022

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField NumberField.InfinitePlace w413431

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w176658 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    w878995 (w749650 (w552129 K M σ) (w891744 K M S) (w965983 S σ)) (Module.finrank K M) ∧
      w020314 (w749650 (w552129 K M σ) (w891744 K M S) (w965983 S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / w308719 K M p : ℕ) : ℚ) * 2 ^ (w685162 K M).card /
          Module.finrank K M := by
  classical
  have w203449 : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hle := w058525 (K := K) (M := M) S
  set σA := w749650 (w552129 K M σ) (w535017 M) (w758583 σ) with w492202
  set w843171 := w749650 (w552129 K M σ) (w891744 K M S) (w965983 S σ) with w553526
  set w666333 := w901374 (w552129 K M σ) (w891744 K M S) (w535017 M) (w965983 S σ)
    (w758583 σ) with w994122
  let f : Additive (w535017 M) →+ Additive (w891744 K M S) :=
    MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive (w891744 K M S) →+
      Additive (w891744 K M S ⧸ (w535017 M).subgroupOf (w891744 K M S)) :=
    MonoidHom.toAdditive (QuotientGroup.mk' _)
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  have hfg : Function.Exact f g := by
    intro y
    change QuotientGroup.mk' _ (Additive.toMul y) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (Additive.toMul a).2
  have hfσ : ∀ a, f (σA a) = w843171 (f a) := fun a => rfl
  have w496416 : ∀ b, g (w843171 b) = w666333 (g b) := fun b => rfl
  have w453135 : ∀ (k : ℕ) (b : Additive (w891744 K M S)),
      ((Additive.toMul ((⇑w843171)^[k] b) : w891744 K M S) : Mˣ) =
        w552129 K M (σ ^ k) (Additive.toMul b : w891744 K M S) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change w552129 K M σ ((Additive.toMul ((⇑w843171)^[k] b) : w891744 K M S) : Mˣ) = _
      rw [ih]
      rfl
  have hB : w843171 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑w843171)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [w453135, w203449]
    rfl
  have hA : σA ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[Module.finrank K M] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (Module.finrank K M)) a]
    change (w843171 ^ Module.finrank K M) (f a) = f a
    rw [hB]
    rfl
  have hC : w666333 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑w666333)^[Module.finrank K M] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) w496416 (Module.finrank K M)) b]
    change g ((w843171 ^ Module.finrank K M) b) = g b
    rw [hB]
    rfl
  obtain ⟨w004698, w665042⟩ := w217130 σ hσ
  obtain ⟨hCf, w084730⟩ := w632066 σ hσ S hS
  obtain ⟨hBf, w407423⟩ :=
    (w443331 σA w843171 w666333 (Module.finrank K M) f g hf hg hfg hfσ w496416 hA hB hC).1 w004698 hCf
  refine ⟨hBf, w407423.trans ?_⟩
  rw [show w020314 σA (Module.finrank K M) = _ from w665042,
    show w020314 w666333 (Module.finrank K M) = _ from w084730]
  ring

end v502187

end w836705

end w507089

end v648205
