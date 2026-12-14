import Mathlib
import P.M33870
import P.M62015
import P.M42177

namespace v648205
namespace w636409

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def w613418 (σ : Gal(L/K)) (x : ℝ) : Set (HeightOneSpectrum (𝓞 L)) :=
  {Q | Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal ∧
    (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ x}

private lemma w599698 (x : ℝ) :
    {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  have hT : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).preimage
      (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)
  refine hT.subset ?_
  intro v w573381
  exact Nat.le_floor w573381

omit [IsGalois K L] in
private lemma w624117 (v : HeightOneSpectrum (𝓞 K)) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal}.Finite := by
  have := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage
    (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)).subset ?_
  intro Q hQ
  exact ⟨Q.isPrime, ⟨hQ.symm⟩⟩

theorem w595089 (σ : Gal(L/K)) (x : ℝ) : (w613418 σ x).Finite := by
  refine ((w599698 (K := K) x).biUnion fun v _ => w624117 (L := L) v).subset ?_
  intro Q hQ
  simp only [Set.mem_iUnion]
  exact ⟨HeightOneSpectrum.under (𝓞 K) Q, hQ.2.2, rfl⟩

theorem w115785 (σ : Gal(L/K)) (x : ℝ) :
    (w613418 σ x).ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) * w092037 (w698405 σ) x := by
  classical
  have hS := w595089 σ x
  have hT : {v ∈ w698405 σ | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite :=
    (w599698 (K := K) x).subset fun v w573381 => w573381.2
  have key : hS.toFinset.card = ∑ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro Q hQ
    rw [Set.Finite.coe_toFinset] at hQ
    rw [Set.Finite.coe_toFinset]
    exact ⟨⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, hQ.2.2⟩
  have w423081 : ∀ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card * orderOf σ =
        Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    intro v w573381
    rw [Set.Finite.mem_toFinset] at w573381
    rw [← w652832 σ v w573381.1, ← Set.ncard_coe_finset]
    congr 2
    ext Q
    rw [Finset.coe_filter]
    constructor
    · rintro ⟨hQ, rfl⟩
      rw [Set.Finite.mem_toFinset] at hQ
      exact ⟨rfl, hQ.1, hQ.2.1⟩
    · rintro ⟨h0, h1, h2⟩
      have hv' : HeightOneSpectrum.under (𝓞 K) Q = v := HeightOneSpectrum.ext_iff.mpr h0
      subst hv'
      exact ⟨(Set.Finite.mem_toFinset hS).mpr ⟨h1, h2, w573381.2⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card _ hS, key, Finset.sum_mul, Finset.sum_congr rfl w423081,
    Finset.sum_const, smul_eq_mul, w092037, Set.ncard_eq_toFinset_card _ hT, mul_comm]

end

end w636409
end v648205
