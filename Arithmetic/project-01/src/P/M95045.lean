module
public import P.M17961

@[expose] public section

namespace w439130.w611278.v100749

universe u

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma w026796 (vertex : (ι → ℤ) → ι) :
    w732006 vertex (0 : Finset ι → κ → w529999 ι B) = 0 := by
  funext K l
  ext a
  simp [w732006]

private lemma w247314 {n : ℕ} {μ : κ → ℤ}
    {c : Finset ι → κ → w529999 ι B} (hc : w496534 n c) (hμ : w614657 μ c)
    (htop : n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) (J : Finset ι) (l : κ)
    (a : ι → ℤ) (ha : a ∈ (c J l).coeff.support) : ∃ i, 0 ≤ a i := by
  by_cases w513829 : ∃ i, i ∉ J
  · obtain ⟨i, hi⟩ := w513829
    exact ⟨i, hc.w658189 J l a ha i hi⟩
  push Not at w513829
  have w713276 : c J ≠ 0 := fun h => by simp [h] at ha
  have hn : n = Fintype.card ι := by
    rw [← hc.card_eq J w713276, Finset.eq_univ_iff_forall.2 w513829, Finset.card_univ]
  by_contra hneg
  push Not at hneg
  have hle : ∑ i, a i ≤ ∑ _i : ι, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by linarith [hneg i]
  have := htop hn l
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hle
  linarith [hμ J l a ha]

theorem w708472 : w871935.{u} := by
  intro hcone hcc ι B κ _ _ _ _ n μ c hc hμ hδ htop
  obtain ⟨hb, w412822⟩ := hcc ι B κ (Classical.arbitrary ι) n μ c hc hμ
    (w247314 hc hμ htop)
  refine ⟨_, hb, w412822, ?_⟩
  have h := hcone ι B κ (w795137 (Classical.arbitrary ι)) c
  rwa [hδ, w026796, add_zero] at h

end w439130.w611278.v100749
