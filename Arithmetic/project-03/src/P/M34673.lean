module
public import P.M24525
public import P.M54223

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {s : w119141} {b : ℕ}

theorem w559672.v728609 (hG : w767388 G) (hs : s.w841495 b) (Λ : Set (w559672 s)) : Nat.card Λ ≤ w126701 G b := by
  have hs₀ : s.w841495 (G^[0] b) := hs
  have hD : Nat.card (Fin (w406514 s.σ.g 4)) ≤ G^[6] b :=
    hG.w623132 (w953198 hG (i := 2) (hG.v558824 2 hs.model.w236986) (hG.v764192 (i := 0) (by norm_num)))
  have hL : Nat.card s.w114624 ≤ G^[4] b := hs₀.w895229 hG
  have hE : Nat.card (w852238 s.σ.g → Fin s.w252263) ≤ G^[12] b := hs₀.w537088 hG
  have hN : Nat.card (Fin (s.w387067 + 1)) ≤ G^[21] b := hG.w623132 (hG.v749740 (hs₀.w976896 hG))
  have w876472 : Nat.card (Fin (w406514 s.σ.g 4) → s.w114624) ≤ G^[7] b :=
    hG.w118296 hD (hG.up hL (by norm_num))
  have w663551 : Nat.card (Fin (w406514 s.σ.g 4) → w852238 s.σ.g → Fin s.w252263) ≤ G^[13] b :=
    hG.w118296 (hG.up hD (by norm_num)) hE
  have w399352 : Nat.card (Fin (w406514 s.σ.g 4) → Fin (w406514 s.σ.g 4) → w852238 s.σ.g → Fin s.w252263) ≤
      G^[14] b :=
    hG.w118296 (hG.up hD (by norm_num)) w663551
  have w582620 : Nat.card (Fin (w406514 s.σ.g 4) → Fin (s.w387067 + 1)) ≤ G^[22] b :=
    hG.w118296 (hG.up hD (by norm_num)) hN
  have hB : ∀ {j : ℕ}, Nat.card Bool ≤ G^[j + 1] b := hG.w986400
  have w121286 := hG.w375862 (hB (j := 26)) <| hG.w375862 (hB (j := 25)) <|
    hG.w375862 (hG.up (hG.w124477 hL) (j := 25) (by norm_num)) <|
    hG.w375862 (hG.up w876472 (j := 24) (by norm_num)) <| hG.w375862 (hG.up w663551 (j := 23) (by norm_num)) <|
    hG.w375862 (hG.up w399352 (j := 22) (by norm_num)) w582620
  have hinj : Function.Injective
      (fun t : w559672 s => (t.infinite, t.good, t.lines, t.line, t.w986759, t.w818079, t.index)) := fun t t' h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    exact w559672.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact hG.w033403 (n := 28) (by norm_num) (hG.v032767 (· ∈ Λ) (hG.v996725 hinj w121286))

theorem w559672.w743188 (hG : w767388 G) (hs : s.w841495 b) (Λ : Set (w559672 s)) {A : ℕ} (hA : A ≤ b)
    (pivot : Fin (w406514 s.σ.g 4)) : (w559672.v022429 Λ A pivot).w841495 (w126701 G b) := by
  have hs₀ : s.w841495 (G^[0] b) := hs
  exact ⟨hG.w033403 (n := 0) (by norm_num) hA, fun f l =>
    hG.w033403 (n := 20) (by norm_num) ((Fin.is_le (f.1.index l)).trans (hs₀.w976896 hG))⟩

variable {R : ℕ}

theorem w124351.w179780 (hG : w767388 G) (hs : s.w841495 b) (τ : w124351 s R) : Nat.card τ.2.1 ≤ w126701 G b :=
  hG.w033403 (n := 1) (by norm_num)
    (hG.v032767 (· ∈ τ.2.1) (hG.w375862 (i := 0) hs.model.w961102 hs.model.w961102))

theorem w124351.w554542 (hG : w767388 G) (hs : s.w841495 b) (hR : R ≤ b) (τ : w124351 s R) :
    Nat.card τ.2.2 ≤ w126701 G b := by
  have hs₀ : s.w841495 (G^[0] b) := hs
  have hr : Nat.card (Fin s.β.r) ≤ G^[0] b := hG.w623132 hs.branch.values
  have hR₁ : Nat.card (Fin (R + 1)) ≤ G^[1] b := hG.w623132 (hG.v749740 (i := 0) hR)
  have w377618 : Nat.card (Fin s.β.r → Fin (R + 1)) ≤ G^[2] b := hG.w118296 (hG.up hr (by norm_num)) hR₁
  have w922254 : Nat.card (Fin s.β.r → Fin s.β.r → Fin (R + 1)) ≤ G^[3] b :=
    hG.w118296 (hG.up hr (by norm_num)) w377618
  have w733732 : Nat.card (w841372 s.β.r R) ≤ G^[6] b :=
    hG.w375862 (hG.w986400 (i := 4)) <|
      hG.w375862 (hG.w124477 (hs₀.w849248 hG)) (hG.w375862 w922254 w922254)
  exact hG.w033403 (n := 6) (by norm_num) (hG.v032767 (· ∈ τ.2.2) w733732)

theorem w124351.w743188 (hG : w767388 G) (hs : s.w841495 b) (hR : R ≤ b) (τ : w124351 s R) {A : ℕ} (hA : A ≤ b)
    {root : Fin s.β.r} (hτ : τ.w021741 root) : (τ.v022429 A root hτ).w841495 (w126701 G b) := by
  have hs₀ : s.w841495 (G^[0] b) := hs
  have w674138 : ∀ x : Fin (R + 1), (x : ℕ) ≤ w126701 G b := fun x =>
    hG.w033403 (n := 0) (by norm_num) ((Fin.is_le x).trans hR)
  exact ⟨hG.w033403 (n := 0) (by norm_num) hA, hG.w033403 (n := 5) (by norm_num) (hs₀.w807328 hG),
    fun f k l => w674138 (f.1.2.2.1 k l), fun f k l => w674138 (f.1.2.2.2 k l)⟩

end w439130.w250134
