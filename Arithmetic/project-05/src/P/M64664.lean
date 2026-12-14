module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w708700

private theorem w973755 {e d k : ℕ} (hk : 2 ≤ k) (he : e ∣ d) : (e : ℤ) ^ 2 ∣ (d : ℤ) ^ k :=
  (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr he) 2).trans (pow_dvd_pow _ hk)

private theorem w598499 (hD : w486372) (f : ℤ[X]) {k Y X m d : ℕ} (hk : 2 ≤ k) (hY : 1 ≤ Y)
    (w290392 : m ≤ X) (hf : f.eval ((m : ℕ) : ℤ) ≠ 0) (w948063 : Y < d) (hd : Squarefree d)
    (hdvd : (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)) :
    w676905 f m ∨ ∃ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), Squarefree e ∧ (e : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ) := by
  by_cases w619423 : ∃ p ∈ d.primeFactors, Nat.sqrt X < p
  · obtain ⟨p, hp, hpX⟩ := w619423
    refine Or.inl ⟨hf, p, Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
    · exact lt_of_le_of_lt w290392 (Nat.sqrt_lt'.mp hpX)
    · exact (w973755 hk (Nat.dvd_of_mem_primeFactors hp)).trans hdvd
  · push Not at w619423
    obtain ⟨e, hed, w356727, w112515⟩ := hD d Y (Nat.sqrt X) hY w948063 w619423
    exact Or.inr ⟨e, Finset.mem_Ioc.mpr ⟨w356727, w112515⟩, hd.squarefree_of_dvd hed, (w973755 hk hed).trans hdvd⟩

end w708700

open w708700 in
theorem w947700 (hD : w486372) : w708700 := by
  classical
  intro f k Y X hk hY
  set T := (Finset.Ioc Y (Y * Nat.sqrt X)).filter Squarefree with hT
  have hsub : {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} ⊆
      {m ∈ Finset.Icc 1 X | w676905 f m} ∪
        T.biUnion fun e => {m ∈ Finset.Icc 1 X | ((e ^ 2 : ℕ) : ℤ) ∣ f.eval ((m : ℕ) : ℤ)} := by
    intro m hm
    obtain ⟨w438260, hf, d, w948063, hd, hdvd⟩ := Finset.mem_filter.mp hm
    rcases w598499 hD f hk hY (Finset.mem_Icc.mp w438260).2 hf w948063 hd hdvd with hb | ⟨e, he, hsq, w157548⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨w438260, hb⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsq⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨w438260, by push_cast; exact w157548⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((Finset.card_biUnion_le).trans ?_)
  rfl

end w439130.w859866
