import Mathlib
import P.M33870
import P.M62015
import P.M71685
import P.M28464
import P.M59208

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [IsGalois K L] in
open scoped Classical in
private lemma w182153 (hab : ∀ a b : Gal(L/K), a * b = b * a) (τ : Gal(L/K))
    (hτ : orderOf τ = 2) :
    ((w203552 K L).filter (fun ψ => ψ τ ≠ 1)).card = Nat.card Gal(L/K) / 2 := by
  have hsum := w720869 hab (Subgroup.zpowers τ) 1
  rw [Nat.card_zpowers, hτ] at hsum
  simp only [Subgroup.one_mem, ite_true] at hsum
  have hiff : ∀ ψ : Gal(L/K) →* ℂˣ, (∀ x ∈ Subgroup.zpowers τ, ψ x = 1) ↔ ψ τ = 1 := by
    intro ψ
    rw [Subgroup.forall_mem_zpowers]
    exact ⟨fun h => by simpa using h 1, fun h m => by rw [map_zpow, h, one_zpow]⟩
  have heq : ((w203552 K L).filter (fun ψ => ψ τ = 1)).card = Nat.card Gal(L/K) / 2 := by
    have h2 : ∑ ψ ∈ w203552 K L, (if ψ τ = 1 then (1 : ℂ) else 0) =
        ((Nat.card Gal(L/K) / 2 : ℕ) : ℂ) := by
      rw [← hsum]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      by_cases h : ψ τ = 1
      · simp [h, hiff]
      · simp [h, hiff]
    rw [Finset.sum_boole] at h2
    exact_mod_cast h2
  have w446516 : (w203552 K L).card = Nat.card Gal(L/K) := w244017 hab
  have hsplit : ((w203552 K L).filter (fun ψ => ψ τ = 1)).card +
      ((w203552 K L).filter (fun ψ => ψ τ ≠ 1)).card = (w203552 K L).card := by
    convert Finset.card_filter_add_card_filter_not (s := w203552 K L)
      (fun ψ : Gal(L/K) →* ℂˣ => ψ τ = 1)
  have w000881 : 2 ∣ Nat.card Gal(L/K) := hτ ▸ orderOf_dvd_natCard τ
  omega

theorem w513599 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∑ ψ ∈ w203552 K L, (w043416 hr ψ).w340140.card + Nat.card Gal(L/K) * nrComplexPlaces K =
      nrComplexPlaces L := by
  classical
  choose φ τ hφ hτ using fun v : {v : InfinitePlace K // v.IsReal} =>
    w471841 (L := L) v
  have hU : ∀ v, τ v = 1 ↔ v.1.IsUnramifiedIn L := by
    intro v
    have hc : (InfinitePlace.mk (φ v)).comap (algebraMap K L) = v.1 := by
      rw [comap_mk, hφ v, mk_embedding]
    rw [← hc, isUnramifiedIn_comap, (hτ v).isUnramified_mk_iff]
  have w725415 : ∀ v, ((w203552 K L).filter (fun ψ => ψ (τ v) ≠ 1)).card =
      if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2 := by
    intro v
    split_ifs with h
    · rw [← hU] at h
      simp [h]
    · rw [← hU] at h
      exact w182153 hab _ (ComplexEmbedding.orderOf_isConj_two_of_ne_one (hτ v) h)
  have h1 : ∀ ψ, (w043416 hr ψ).w340140 = Finset.univ.filter (fun v => ψ (τ v) ≠ 1) := by
    intro ψ
    ext v
    simp [w052583 hr ψ v (φ v) (τ v) (hφ v) (hτ v)]
  have hL : ∑ ψ ∈ w203552 K L, (w043416 hr ψ).w340140.card =
      (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card *
        (Nat.card Gal(L/K) / 2) := by
    calc ∑ ψ ∈ w203552 K L, (w043416 hr ψ).w340140.card
        = ∑ ψ ∈ w203552 K L, ∑ v, (if ψ (τ v) ≠ 1 then 1 else 0) := by
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          rw [h1, Finset.card_filter]
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, ∑ ψ ∈ w203552 K L, (if ψ (τ v) ≠ 1 then 1 else 0) := Finset.sum_comm
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, (if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.card_filter, w725415]
      _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have w688553 : ∀ v : InfinitePlace K, ¬ v.IsUnramifiedIn L → v.IsReal := by
    intro v w573381
    by_contra hc
    rw [not_isReal_iff_isComplex] at hc
    exact w573381 (fun w hw => isUnramified_iff.mpr (Or.inr (by rw [hw]; exact hc)))
  have hB : (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card =
      (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card := by
    rw [Finset.compl_filter]
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      simpa using ha
    · intro a _ b _ h
      exact Subtype.ext h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, w688553 b hb⟩, by simpa using hb, rfl⟩
  have w926895 := card_eq_card_isUnramifiedIn K L
  have w209888 := Finset.card_add_card_compl ({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at w926895 w209888
  have E2 := card_add_two_mul_card_eq_rank L
  rw [← Module.finrank_mul_finrank ℚ K L, ← card_add_two_mul_card_eq_rank K] at E2
  have w581550 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  rw [← w581550] at w926895 E2
  have w000881 : (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = 0 ∨
      2 * (Nat.card Gal(L/K) / 2) = Nat.card Gal(L/K) := by
    rcases Nat.eq_zero_or_pos (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card
      with h | h
    · exact Or.inl h
    · right
      obtain ⟨v, w573381⟩ := Finset.card_pos.mp h
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at w573381
      exact Nat.two_mul_div_two_of_even (even_card_aut_of_not_isUnramifiedIn w573381)
  rw [hL, hB]
  generalize (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = B at w926895 w209888 w000881 ⊢
  generalize ((Finset.univ.filter (fun v : InfinitePlace K => v.IsUnramifiedIn L))).card = U
    at w926895 w209888
  generalize Nat.card Gal(L/K) / 2 = m at w926895 w000881 ⊢
  generalize Nat.card Gal(L/K) = n at w926895 E2 w000881 ⊢
  have w608183 : B * n = 2 * (B * m) := by
    rcases w000881 with h | h
    · simp [h]
    · rw [← h]; ring
  zify at w926895 E2 w209888 w608183 ⊢
  linear_combination w926895 - E2 + (n : ℤ) * w209888 - w608183

end

end w636409
end v648205
