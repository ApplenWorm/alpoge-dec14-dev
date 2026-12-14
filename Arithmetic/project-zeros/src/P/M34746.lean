import Mathlib
import P.M33870
import P.M20871
import P.M71685

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w821696 (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (M : IntermediateField K L) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (p : Ideal (𝓞 K)) (hp : Q.under (𝓞 K) = p)
    (hD : MulAction.stabilizer Gal(L/K) Q ≤ M.fixingSubgroup) :
    (p.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ p.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm p := by
  classical
  have hN : M.fixingSubgroup.Normal :=
    ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  have : IsGalois K M := (InfiniteGalois.normal_iff_isGalois M).mp hN
  have : p.IsPrime := hp ▸ Ideal.IsPrime.under _ _
  have : IsGaloisGroup Gal(M/K) (𝓞 K) (𝓞 M) := inferInstance
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := inferInstance
  obtain ⟨w, hw⟩ : ∃ w : Ideal (𝓞 M), w = Q.under (𝓞 M) := ⟨_, rfl⟩
  have : w.IsPrime := hw ▸ Ideal.IsPrime.under _ _
  have : Q.LiesOver w := ⟨hw⟩
  have : w.LiesOver p := ⟨by rw [← hp, hw, Ideal.under_under]⟩
  have : IsGaloisGroup (fixingSubgroup Gal(L/K) (M : Set L)) (𝓞 M) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ (𝓞 M) (𝓞 L) M L
  have hstab : ∀ σ : Gal(M/K), σ • w = w → σ = 1 := by
    intro σ hσ
    obtain ⟨g, rfl⟩ :=
      IsGaloisGroup.restrictHom_surjective Gal(L/K) Gal(M/K) (𝓞 K) (𝓞 M) (𝓞 L) σ
    have h1 : (g • Q).under (𝓞 M) = w := by
      rw [← IsGaloisGroup.restrictHom_smul_under Gal(L/K) Gal(M/K) (𝓞 K) (𝓞 M) (𝓞 L), ← hw]; exact hσ
    have : (g • Q).LiesOver w := ⟨h1.symm⟩
    obtain ⟨h, hh⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w (g • Q) Q
      (fixingSubgroup Gal(L/K) (M : Set L))
    have w922449 : (h : Gal(L/K)) * g ∈ MulAction.stabilizer Gal(L/K) Q := by
      rw [MulAction.mem_stabilizer_iff, mul_smul]; exact hh
    have hh' : (h : Gal(L/K)) ∈ M.fixingSubgroup := h.2
    have hg : g ∈ M.fixingSubgroup := (M.fixingSubgroup.mul_mem_cancel_left hh').mp (hD w922449)
    have w596599 : FaithfulSMul Gal(M/K) (𝓞 M) := IsGaloisGroup.faithful (𝓞 K)
    apply w596599.eq_of_smul_eq_smul
    intro x
    apply FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 L)
    rw [IsGaloisGroup.algebraMap_restrictHom_smul, one_smul]
    apply RingOfIntegers.ext
    exact (mem_fixingSubgroup_iff _).mp hg _ (x : M).2
  have hcard : Nat.card (MulAction.stabilizer Gal(M/K) w) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((hstab _ a.2).trans (hstab _ b.2).symm)⟩, ⟨1⟩⟩
  have hef := Ideal.card_stabilizer_eq (G := Gal(M/K)) p w
  rw [hcard] at hef
  have hf : p.inertiaDegIn (𝓞 M) = 1 := Nat.eq_one_of_mul_eq_one_left hef.symm
  have w771404 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)
  rw [← hef, mul_one, IsGaloisGroup.card_eq_finrank Gal(M/K) K M] at w771404
  refine ⟨w771404, fun v w573381 => ?_⟩
  have : v.IsPrime := w573381.1
  have : v.LiesOver p := w573381.2
  rw [← Ideal.absNorm_pow_inertiaDeg p v, ← Ideal.inertiaDegIn_eq_inertiaDeg p v Gal(M/K), hf,
    pow_one]

end

end w636409
end v648205
