import Statements.HeightConjecture
import P.M02850

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace w031474
open CategoryTheory AlgebraicGeometry

abbrev toA {F : Type} [Field F] (A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.w439130.w611278.w864268 F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev w095575 {F : Type} [Field F] (A : _root_.w439130.w611278.w864268 F) : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev toM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g) :
    _root_.w439130.w611278.w219925 L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev ofM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : _root_.w439130.w611278.w219925 L K g) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g :=
  ⟨m.ring, m.w045900, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev toN {L : Type} [Field L] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) : _root_.w439130.w611278.w681870.w611878 (toA A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev w127709 {L : Type} [Field L] {A : _root_.w439130.w611278.w864268 L} {R : Type} [CommRing R] [Algebra R L]
    (N : _root_.w439130.w611278.w681870.w611878 A R) : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel (w095575 A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.w004176, N.w630204, N.isPullback⟩

abbrev toF {K : Type} [Field K] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety K}
    (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.w439130.w611278.w219925 K (toA A).v777681 (toA A).dim := (toM m :)

abbrev w527711 {K : Type} [Field K] {A : _root_.w439130.w611278.w864268 K}
    (m : _root_.w439130.w611278.w219925 K A.v777681 A.dim) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K (w095575 A).functionField (w095575 A).dim := (ofM m :)

theorem inverse {F : Type} [Field F] : (∀ A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F, w095575 (toA A) = A) ∧
    ∀ A : _root_.w439130.w611278.w864268 F, toA (w095575 A) = A := ⟨fun _ => rfl, fun _ => rfl⟩

theorem w685450 :
    @HeightConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.w439130.w611278.w765773 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.w439130.w611278.w864268.w432164 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.w439130.w611278.w681870.w620455 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.w439130.w611278.w681870.w605109 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.w439130.w611278.w681870.w170831 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.w439130.w611278.w681870.v133500 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.splitTorus = @_root_.w439130.w611278.w732448.w593393 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsTorus = @_root_.w439130.w611278.w732448.w267092 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w144029 {k : Type} [Field k] (G : _root_.w439130.w611278.w732448.w873680 k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsSemiabelian G ↔ _root_.w439130.w611278.w732448.w635878 G := by
  constructor
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, toA B, i, p, h⟩
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, w095575 B, i, p, h⟩

theorem comp {k : Type} [Field k] (G : _root_.w439130.w611278.w732448.w873680 k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianComponent G ↔ _root_.w439130.w611278.w732448.w240320 G := by
  constructor
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (w144029 G₀).1 h₂⟩
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (w144029 G₀).2 h₂⟩

theorem w064336 {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety k}
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) (h : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction N) :
    _root_.w439130.w611278.w732448.w478529 (toN N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).1 (h₂ κ e he)⟩

theorem w551023 {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : _root_.w439130.w611278.w864268 k}
    (N : _root_.w439130.w611278.w681870.w611878 A R) (h : _root_.w439130.w611278.w732448.w478529 N) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction (w127709 N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).2 (h₂ κ e he)⟩

theorem height (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith C ↔ _root_.w439130.w611278.w732448.w545183 C := by
  constructor
  · intro h n K _ A S hS m hm
    exact h n K (w095575 A) S hS (w527711 m) hm
  · intro h n K _ A S hS m hm
    exact h n K (toA A) S hS (toF m) hm

theorem w134558 (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith C ↔ _root_.w439130.w611278.Dual.w865001 C := by
  constructor
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (w095575 A) S hS (w527711 m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (w095575 A') alg hc (w127709 N) hN
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (toA A) S hS (toF m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (toA A') alg hc (toN N) hN

theorem degree : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ↔ _root_.w439130.w611278.w732448.w170821 := by
  constructor
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (w095575 A) (w527711 m) b (w095575 A') alg hm hc (w127709 G) (w127709 N) (w551023 G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg w127709 x)) H
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (toA A) (toF m) b (toA A') alg hm hc (toN G) (toN N) (w064336 G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg toN x)) H

theorem slope : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ↔ _root_.w439130.w611278.w732448.w219145 := by
  constructor
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨toA A, S, toF m, H⟩
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨w095575 A, S, w527711 m, H⟩

theorem w647942 : HeightConjecture.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies ↔ _root_.w439130.w611278.Dual.w074788 := by
  constructor
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (w095575 A)
    exact ⟨hS, toF m, hm, fun m' => H (w527711 m')⟩
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (toA A)
    exact ⟨hS, w527711 m, hm, fun m' => H (toF m')⟩

theorem iff : HeightConjecture.Statement ↔
    (_root_.w439130.w611278.w732448.w545183 (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.w439130.w611278.Dual.w865001 (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.w439130.w611278.w732448.w170821 ∧ _root_.w439130.w611278.w732448.w219145 ∧
    _root_.w439130.w611278.Dual.w074788) :=
  and_congr (height _) (and_congr (w134558 _) (and_congr degree (and_congr slope w647942)))

end w031474
end
