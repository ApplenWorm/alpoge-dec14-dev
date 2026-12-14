module
public import P.M80485

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141} {ψ φ : Type} [Finite ψ] [Finite φ]
include hG

theorem w001041.w841495.w115046 {t : w001041 S} (ht : t.w841495 (w900740 S) (G^[i] b)) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 20] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : v100803 R) (ρ : R →+* S), ν.v105761 ρ Z →
        ∃ t₀ : w001041 R, t₀.w560990 ρ = t ∧ t₀.w841495 ν (G^[i + 5] b) := by
  refine ⟨w344380 t.num ∪ w344380 t.den ∪ w344380 t.w826713 ∪ w344380 t.w294514 ∪
    w270035 t.n ∪ w270035 t.w517729 ∪ w270035 t.a ∪ w344380 t.χ ∪ {t.lcInv}, ?_, fun R _ ν ρ h => ?_⟩
  · have hu {j : ℕ} {Z W : Set S} (w512847 : Z.encard ≤ (G^[j] b : ℕ)) (hW : W.encard ≤ (G^[i + 5] b : ℕ))
        (hj : i + 5 ≤ j) : (Z ∪ W).encard ≤ (G^[j + 1] b : ℕ) :=
      hG.v685523 w512847 (hG.w535839 hW hj)
    have h₂ {q : S[X][Y]} (hq : (w900740 S).w284285.size q ≤ G^[i] b) :
        (w344380 q).encard ≤ (G^[i + 5] b : ℕ) := (w900740 S).w064766 hG hq
    have h₁ {q : S[X]} (hq : (w900740 S).v185148.size q ≤ G^[i] b) :
        (w270035 q).encard ≤ (G^[i + 5] b : ℕ) := hG.w535839 ((w900740 S).w994108 hG hq) (by omega)
    have hl : ({t.lcInv} : Set S).encard ≤ (G^[i + 5] b : ℕ) :=
      hG.w535839 (hG.w633539 (i := i) t.lcInv) (by omega)
    exact hG.w535839 (hu (hu (hu (hu (hu (hu (hu (hu (h₂ ht.num) (h₂ ht.den) le_rfl) (h₂ ht.w826713)
      (by omega)) (h₂ ht.w294514) (by omega)) (h₁ ht.poly) (by omega)) (h₁ ht.w517729) (by omega))
      (h₁ ht.inverse) (by omega)) (h₂ ht.eqn) (by omega)) hl (by omega)) (by omega)
  · obtain ⟨num, hnum, w700263⟩ := (h.mono fun x hx => by simp [hx]).w126647 hG ht.num
    obtain ⟨den, hden, w912463⟩ := (h.mono fun x hx => by simp [hx]).w126647 hG ht.den
    obtain ⟨pc, hpc, w677007⟩ := (h.mono fun x hx => by simp [hx]).w126647 hG ht.w826713
    obtain ⟨w127315, hwc, w603157⟩ := (h.mono fun x hx => by simp [hx]).w126647 hG ht.w294514
    obtain ⟨n, hn, hns⟩ := (h.mono fun x hx => by simp [hx]).w913582 hG ht.poly
    obtain ⟨w, hw, hws⟩ := (h.mono fun x hx => by simp [hx]).w913582 hG ht.w517729
    obtain ⟨a, ha, w994966⟩ := (h.mono fun x hx => by simp [hx]).w913582 hG ht.inverse
    obtain ⟨χ, hχ, hχs⟩ := (h.mono fun x hx => by simp [hx]).w126647 hG ht.eqn
    obtain ⟨l, hl, hls⟩ := h.v688826 hG (i := i) (z := t.lcInv) (by simp)
    refine ⟨⟨num, den, pc, w127315, n, w, t.w144115, a, χ, l⟩, ?_,
      ⟨w700263, w912463, w677007, w603157, hns, hws, hG.up ht.w144115 (by omega), w994966, hχs, hls⟩⟩
    cases t
    simp only [w001041.w560990, hnum, hden, hpc, hwc, hn, hw, ha, hχ, hl]

theorem w577912.w841495.w115046 {t : w577912 s ψ φ S} (ht : t.w841495 (w900740 S) (G^[i] b))
    (hs : s.w841495 (G^[i] b)) (hψ : Nat.card ψ ≤ G^[i] b) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : v100803 R) (ρ : R →+* S), ν.v105761 ρ Z →
        ∃ t₀ : w577912 s ψ φ R, t₀.w560990 ρ = t ∧ t₀.w841495 ν (G^[i + 5] b) := by
  obtain ⟨w048350, w051239, hb⟩ := w201712.w841495.w115046 hG ht.base hs
  obtain ⟨w065886, hZc, hc⟩ := w950109.w841495.w115046 hG ht.classes hs hφ
  choose w924622 w323015 hP using fun f => w001041.w841495.w115046 hG (ht.pair f)
  refine ⟨w048350 ∪ w065886 ∪ (⋃ f, w924622 f) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.part x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.w633405 x.1 x.2.1 x.2.2), ?_, fun R _ ν ρ h => ?_⟩
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.w623132 hs.branch.values
    have hx : Nat.card (φ × Fin s.β.r × Fin s.β.r) ≤ G^[i + 32] b :=
      hG.up (hG.w375862 (hG.up hφ (by omega)) (hG.w375862 hr hr)) (by omega)
    have hU : (⋃ f, w924622 f).encard ≤ (G^[i + 31] b : ℕ) :=
      hG.w535839 (hG.w557650 (hG.up hψ (by omega)) w323015) (by omega)
    have h₁ := hG.v685523 (hG.v685523 w051239 hZc) hU
    have h₂ := hG.v685523 h₁ (hG.w789448 hx fun x => t.part x.1 x.2.1 x.2.2)
    exact hG.w535839 (hG.v685523 h₂
      (hG.w789448 (hG.up hx (by omega)) fun x => t.w633405 x.1 x.2.1 x.2.2)) (by omega)
  · obtain ⟨b₀, hb₀, w916086⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
    obtain ⟨c₀, hc₀, w739904⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
    choose P₀ hP₀ w494353 using fun f =>
      hP f R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨f, hx⟩))))
    choose u hu hus using fun f k l =>
      h.v688826 hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ ⟨(f, k, l), rfl⟩))
    choose v w573381 hvs using fun f k l => h.v688826 hG (i := i) (Set.mem_union_right _ ⟨(f, k, l), rfl⟩)
    refine ⟨⟨b₀, c₀, P₀, u, v⟩, ?_, ⟨w916086, w739904, w494353, hus, hvs⟩⟩
    cases t
    simp only [w577912.w560990, hb₀, hc₀, hP₀, hu, w573381]

end w439130.w250134
