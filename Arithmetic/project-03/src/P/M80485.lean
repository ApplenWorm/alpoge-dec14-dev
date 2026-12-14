module
public import P.M07011
public import P.M05600

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141} {φ : Type} [Finite φ]
include hG

private theorem w130153.w841495.w115046 {κ : Type} {N : ℕ} {t : w130153 κ N S}
    (ht : t.w841495 (w900740 S) (G^[i] b)) {R : Type} [CommRing R] {ν : v100803 R} {ρ : R →+* S}
    (h : ν.v105761 ρ t.v716576) : ∃ t₀ : w130153 κ N R, t₀.w560990 ρ = t ∧ t₀.w841495 ν (G^[i + 5] b) := by
  choose χ hχ hχs using fun c => (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩)).w126647
    hG (ht.eqn c)
  choose τ hτ w925897 using fun γ => (h.mono fun x hx => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩)).w913582
    hG (ht.trace γ)
  refine ⟨⟨χ, τ⟩, ?_, ⟨hχs, w925897⟩⟩
  cases t
  simp only [w130153.w560990, hχ, hτ]

theorem w950109.w841495.w115046 {t : w950109 s φ S} (ht : t.w841495 (w900740 S) (G^[i] b))
    (hs : s.w841495 (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : v100803 R) (ρ : R →+* S), ν.v105761 ρ Z →
        ∃ t₀ : w950109 s φ R, t₀.w560990 ρ = t ∧ t₀.w841495 ν (G^[i + 5] b) := by
  refine ⟨(⋃ f, ⋃ η, (t.table f η).v716576) ∪ ⋃ f, Set.range (t.scale f), ?_, fun R _ ν ρ h => ?_⟩
  · have hη : Nat.card s.w114624 ≤ G^[i + 15] b := hG.up (hs.w895229 hG) (by omega)
    have h1 : (⋃ f, ⋃ η, (t.table f η).v716576).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.w557650 (hG.up hφ (by omega)) fun f =>
        hG.w557650 hη fun η => (ht.table f η).w997008 hG hs
    have h2 : (⋃ f, Set.range (t.scale f)).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.w557650 (hG.up hφ (by omega)) fun f =>
        hG.w789448 (hG.up (w611590 hG hs.model.w236986) (by omega)) _
    exact hG.w535839 (hG.v685523 h1 h2) (by omega)
  · choose sc w890153 w637858 using fun f c =>
      h.v688826 hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, c, rfl⟩))
    choose tb w802162 w181360 using fun f η => w130153.w841495.w115046 hG (ht.table f η)
      (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
    refine ⟨⟨sc, tb⟩, ?_, ⟨w637858, w181360⟩⟩
    cases t
    simp only [w950109.w560990, w890153, w802162]

theorem w189896.w841495.w115046 {t : w189896 s φ S} (ht : t.w841495 (w900740 S) (G^[i] b))
    (hs : s.w841495 (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : v100803 R) (ρ : R →+* S), ν.v105761 ρ Z →
        ∃ t₀ : w189896 s φ R, t₀.w560990 ρ = t ∧ t₀.w841495 ν (G^[i + 5] b) := by
  obtain ⟨w048350, w051239, hb⟩ := w201712.w841495.w115046 hG ht.base hs
  obtain ⟨w065886, hZc, hc⟩ := w950109.w841495.w115046 hG ht.classes hs hφ
  refine ⟨w048350 ∪ w065886 ∪ (⋃ f, Set.range (t.θ f)) ∪ ⋃ f, Set.range (t.M f), ?_, fun R _ ν ρ h => ?_⟩
  · have hd : Nat.card (Fin (w406514 s.σ.g 4)) ≤ G^[i + 31] b := hG.w623132 (hG.up
      (w953198 hG (i := i + 2) (hG.up hs.model.w236986 (by omega)) (hG.v764192 (by norm_num))) (by omega))
    have hφ' : Nat.card φ ≤ G^[i + 31] b := hG.up hφ (by omega)
    have hθ : (⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 32] b : ℕ) :=
      hG.w557650 hφ' fun f => hG.w789448 hd _
    have hM : (⋃ f, Set.range (t.M f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.w535839 (hG.w557650 hφ' fun f => hG.w789448 hd _) (by omega)
    have hbc : (w048350 ∪ w065886 ∪ ⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.v685523 (hG.w535839 (hG.v685523 w051239 hZc) (by omega)) hθ
    exact hG.w535839 (hG.v685523 hbc hM) (by omega)
  · obtain ⟨b₀, hb₀, w916086⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl hx)))
    obtain ⟨c₀, hc₀, w739904⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr hx)))
    choose θ hθ hθs using fun f a =>
      h.v688826 hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩)))
    choose M hM hMs using fun f a =>
      h.v688826 hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩))
    refine ⟨⟨b₀, c₀, θ, M⟩, ?_, ⟨w916086, w739904, hθs, hMs⟩⟩
    cases t
    simp only [w189896.w560990, hb₀, hc₀, hθ, hM]

end w439130.w250134
