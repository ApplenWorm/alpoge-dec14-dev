import Mathlib
import P.M33870
import P.M62015
import P.M11268
import P.M90195
import P.M84776

namespace v648205
namespace w636409

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma w214808 (σ : Gal(L/K)) (g : Gal(L/w871426 σ)) :
    g.restrictScalars K ∈ Subgroup.zpowers σ := by
  have h : g.restrictScalars K ∈ (w871426 σ).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact g.commutes ⟨y, hy⟩
  have h2 : (w871426 σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  rwa [h2] at h

private lemma w117882 (σ : Gal(L/K)) (g : Gal(L/w871426 σ)) (Q : Ideal (𝓞 L)) :
    g • Q = (g.restrictScalars K) • Q := rfl

private lemma w283689 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/w871426 σ) Q = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [MulAction.mem_stabilizer_iff, w117882]
  have h := w214808 σ g
  rw [← w423428 hI hσ] at h
  exact MulAction.mem_stabilizer_iff.mp h

private lemma w271725 (σ : Gal(L/K)) (Q : Ideal (𝓞 L))
    (hI : Q.inertia Gal(L/K) = ⊥) :
    Q.inertia Gal(L/w871426 σ) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have h : g.restrictScalars K ∈ Q.inertia Gal(L/K) := by
    rw [Ideal.mem_inertia] at hg ⊢
    exact hg
  rw [hI, Subgroup.mem_bot] at h
  ext y
  exact congrArg (fun τ : Gal(L/K) => τ y) h

private lemma w807823 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 (w871426 σ)) = orderOf σ := by
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/w871426 σ))
    (Q.under (𝓞 (w871426 σ))) Q
  rw [w283689 σ Q hI hσ, w271725 σ Q hI, Subgroup.card_top, Subgroup.card_bot,
    one_mul, w346927] at h
  exact h.symm

private lemma w106745 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (Q.under (𝓞 (w871426 σ))).inertiaDeg (𝓞 K) = 1 := by
  have ht := Ideal.inertiaDeg_tower (R := 𝓞 K) (Q.under (𝓞 (w871426 σ))) Q
  rw [w807823 σ Q hI hσ, ← w702568 hI hσ] at ht
  have hpos : 0 < orderOf σ := orderOf_pos σ
  exact (Nat.eq_of_mul_eq_mul_right hpos (ht.symm.trans (one_mul _).symm))

private lemma w315364 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Ideal.absNorm (Q.under (𝓞 (w871426 σ))) = Ideal.absNorm (Q.under (𝓞 K)) := by
  have h := Ideal.absNorm_pow_inertiaDeg ((Q.under (𝓞 (w871426 σ))).under (𝓞 K))
    (Q.under (𝓞 (w871426 σ)))
  rw [w106745 σ Q hI hσ, pow_one, Ideal.under_under] at h
  exact h.symm

theorem w630962 {σ : Gal(L/K)} {x : ℝ} {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q ∈ w613418 σ x) :
    Ideal.absNorm (w271174 (w871426 σ) Q).asIdeal = Ideal.absNorm (Q.asIdeal.under (𝓞 K)) := by
  have := Q.isMaximal
  exact w315364 σ Q.asIdeal hQ.1 hQ.2.1

theorem w989023 (σ : Gal(L/K)) (x : ℝ) :
    Set.MapsTo (w271174 (w871426 σ)) (w613418 σ x)
      {w | w ∈ w698405 (w080822 σ) ∧ (Ideal.absNorm w.asIdeal : ℝ) ≤ x} := by
  intro Q hQ
  have := Q.isMaximal
  have habs := w630962 hQ
  refine ⟨⟨Q.asIdeal, Q.isMaximal, rfl, w271725 σ Q.asIdeal hQ.1, ?_⟩, ?_⟩
  · intro y
    have hc : Nat.card (𝓞 (w871426 σ) ⧸ Q.asIdeal.under (𝓞 (w871426 σ))) =
        Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
      rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        ← Ideal.absNorm_apply]
      exact habs
    have hy : (MulSemiringAction.toAlgHom (𝓞 (w871426 σ)) (𝓞 L) (w080822 σ)) y =
        (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ) y := by
      apply RingOfIntegers.ext
      exact w561063 σ (y : L)
    rw [hy, hc]
    exact hQ.2.1 y
  · rw [habs]
    exact hQ.2.2

theorem w159640 (σ : Gal(L/K)) (x : ℝ) :
    Set.InjOn (w271174 (w871426 σ)) (w613418 σ x) := by
  intro Q₁ hQ₁ Q₂ _ h
  have := Q₁.isMaximal
  have hw : Q₁.asIdeal.under (𝓞 (w871426 σ)) = Q₂.asIdeal.under (𝓞 (w871426 σ)) :=
    congrArg HeightOneSpectrum.asIdeal h
  have : Q₂.asIdeal.LiesOver (Q₁.asIdeal.under (𝓞 (w871426 σ))) := ⟨hw⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Q₁.asIdeal.under (𝓞 (w871426 σ))) Q₁.asIdeal Q₂.asIdeal Gal(L/w871426 σ)
  have hs : g ∈ MulAction.stabilizer Gal(L/w871426 σ) Q₁.asIdeal := by
    rw [w283689 σ Q₁.asIdeal hQ₁.1 hQ₁.2.1]
    exact Subgroup.mem_top g
  rw [MulAction.mem_stabilizer_iff.mp hs] at hg
  exact HeightOneSpectrum.ext hg

end

end w636409
end v648205
