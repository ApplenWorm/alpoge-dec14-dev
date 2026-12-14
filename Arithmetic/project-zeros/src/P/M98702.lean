module

public import P.M82919
public import P.M88355
public import P.M45137
public import P.M81477

@[expose] public section

namespace w920300.v335278.w334899

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w070535 (φ : Gal(M/ℚ) → ℂ) (v : HeightOneSpectrum (𝓞 ℚ))
    (w573381 : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M) (j : ℕ) (hj : 1 ≤ j) :
    ∑ c : Gal(M/ℚ), (w883580.w761053 M c (Ideal.absNorm v.asIdeal) : ℂ) * φ (c ^ j) =
      w008144 (K := ℚ) φ v j := by
  classical
  have hp : (Ideal.absNorm v.asIdeal).Prime := w800343 v
  have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  set p := Ideal.absNorm v.asIdeal with w218842
  set S : Set (Ideal (𝓞 M)) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) with w677583
  have hS : S.Finite := w652623.v700045 hp
  have hex : ∀ Q : Ideal (𝓞 M), ∃ σ : Gal(M/ℚ), Q ∈ S → IsArithFrobAt ℤ σ Q := fun Q => by
    by_cases hQ : Q ∈ S
    · obtain ⟨σ, hσ⟩ := w652623.w612083 hp hQ
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h hQ⟩
  choose fr hfr using hex
  have w000648 : ∀ Q ∈ S, ∀ c : Gal(M/ℚ), IsArithFrobAt ℤ c Q ↔ c = fr Q := by
    intro Q hQ c
    have h1 := w053850.w202933 hp w573381 hQ (hfr Q hQ) 1 c
    rw [pow_one, pow_one] at h1
    rw [← h1]
    simp only [AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply, w652623.w450265 hp hQ]
  have hinj : Function.Injective (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) :=
    fun _ _ h => congrArg Prod.fst h
  have hF : w856676 (L := M) v j = (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) '' S := by
    ext ⟨Q, g⟩
    simp only [w856676, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    rw [hcard]
    constructor
    · rintro ⟨hQp, w715335, hg⟩
      have hQ : Q ∈ S := (w652623.w797578 v Q).1 ⟨hQp, w715335⟩
      exact ⟨Q, hQ, rfl, ((w053850.w202933 hp w573381 hQ (hfr Q hQ) j g).1 hg).symm⟩
    · rintro ⟨Q', hQ', rfl, rfl⟩
      obtain ⟨hQp, w715335⟩ := (w652623.w797578 v Q').2 hQ'
      exact ⟨hQp, w715335, (w053850.w202933 hp w573381 hQ' (hfr Q' hQ') j _).2 rfl⟩
  have w531659 : ∀ c : Gal(M/ℚ), (w883580.w761053 M c p : ℂ) =
      ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) / (hS.toFinset.card : ℂ) := by
    intro c
    have e1 : Nat.card {P : Ideal (𝓞 M) // P ∈ S ∧ IsArithFrobAt ℤ c P} =
        (hS.toFinset.filter (fun Q => fr Q = c)).card := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => ⟨h.1, ((w000648 P h.1 c).1 h.2).symm⟩,
          fun h => ⟨h.1, (w000648 P h.1 c).2 h.2.symm⟩⟩)
    have e2 : Nat.card {P : Ideal (𝓞 M) // P ∈ S} = hS.toFinset.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
    rw [w883580.w761053, ite_eq_left ⟨hp, w573381⟩, e1, e2]
    push_cast
    rfl
  have w423081 : ∑ Q ∈ hS.toFinset, φ (fr Q ^ j) =
      ∑ c : Gal(M/ℚ), ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) * φ (c ^ j) := by
    rw [← Finset.sum_fiberwise hS.toFinset fr (fun Q => φ (fr Q ^ j))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_filter.1 hQ).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [w008144, hF, finsum_mem_image hinj.injOn, Set.ncard_image_of_injective S hinj,
    finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card S hS, w423081, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [w531659 c]
  ring

end w920300.v335278.w334899
