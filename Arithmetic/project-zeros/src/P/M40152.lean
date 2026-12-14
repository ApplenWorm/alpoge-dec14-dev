module
public import P.M67439
import P.M74183

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w083008
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)


namespace v922250

theorem w216449 (q : ℕ) (x y : 𝓞 L) : w909024 b q (x - y) = w909024 b q x - w909024 b q y := by
  simpa [w011221 b] using (w074411 b q).map_sub x y

theorem w916472 (q : ℕ) (x y : 𝓞 L) :
    w909024 b q x = w909024 b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← w830384 b, w216449, sub_eq_zero]

theorem w478157 (q : ℕ) [NeZero q] (r : w778835 D q) (ρ : 𝓞 L) :
    w136914 b r + ρ - w136914 b (r + w909024 b q ρ) ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← w830384 b, w216449, w575385 b, w147857 b, w147857 b, sub_self]

def v068534 (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : w778835 D q) : 𝓞 L :=
  (Ideal.mem_span_singleton'.1 (w478157 (b := b) q r ρ)).choose

theorem w910020 (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : w778835 D q) :
    v068534 b q ρ r * (q : 𝓞 L) = w136914 b r + ρ - w136914 b (r + w909024 b q ρ) :=
  (Ideal.mem_span_singleton'.1 (w478157 (b := b) q r ρ)).choose_spec

def w716751 (ρ ζ : 𝓞 L) : w778835 D G.w005243 × w778835 D G.B₀ ≃ w778835 D G.w005243 × w778835 D G.B₀ :=
  Equiv.prodShear (Equiv.addRight (w909024 b G.w005243 ρ))
    fun r => Equiv.addRight (w909024 b G.B₀ (ζ + (G.R' : 𝓞 L) * G.v641011 * v068534 b G.w005243 ρ r))

theorem w412627 (ρ ζ l : 𝓞 L) (p : w778835 D G.w005243 × w778835 D G.B₀) :
    w909024 b (G.M 0) (l + G.v641011 * w136914 b (w716751 G ρ ζ p).1 + (G.S : 𝓞 L) * w136914 b (w716751 G ρ ζ p).2) =
      w909024 b (G.M 0) (l + G.v641011 * w136914 b p.1 + (G.S : 𝓞 L) * w136914 b p.2) +
        w909024 b (G.M 0) (ρ * G.v641011 + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp only [w716751, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := v068534 b G.w005243 ρ r
  set w := ζ + (G.R' : 𝓞 L) * G.v641011 * κ
  have h1 := w910020 (b := b) G.w005243 ρ r
  have h2 : w136914 b (z + w909024 b G.B₀ w) - (w136914 b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← w916472 (b := b), w147857 b, w575385 b _ (w136914 b z) w, w147857 b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.w005243 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp only [w865716.w005243, w865716.S]; push_cast; ring
  have hM : ((G.M 0 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.B₀ : 𝓞 L) := by
    simp only [w865716.M, w865716.S, Nat.sub_zero]; push_cast; ring
  rw [hQ] at h1
  rw [← w575385 b, w916472 (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  rw [hM]
  linear_combination (G.S : 𝓞 L) * hμ - G.v641011 * h1

end v922250

open v922250 in
theorem w664851 {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.v641011, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → w778835 D (G.M 0))) :
    v780494 (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') =
      v780494 (fun ω => (fun j : Fin G.N => top G j ω + w909024 b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ w046632 using fun j => Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → w778835 D (G.w990750 k))).prodCongr
    ((Equiv.refl (w778835 D G.B₀)).prodCongr ((Equiv.refl (w778835 D G.w005243)).prodCongr
      (Equiv.piCongrRight fun j : Fin G.N => w716751 G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → w778835 D (G.w990750 k)) × w778835 D G.B₀ × w778835 D G.w005243 ×
      (Fin G.N → w778835 D G.w005243 × w778835 D G.B₀) → Fin G.N → w778835 D (G.M 0) := fun y j =>
    w909024 b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * w136914 b (y.1 k)) +
      G.v641011 * w136914 b (y.2.2.2 j).1 + (G.S : 𝓞 L) * w136914 b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N => top G j ω) = F (Y ω) := by
    intro ω; funext j
    simp only [top, lam, F, Y, Finset.sum_range]
  have w623109 : ∀ y, F (Φ y) = fun j => F y j + w909024 b (G.M 0) (t j) := by
    intro y; funext j
    rw [← w046632 j]
    exact w412627 G _ _ _ _
  have hU : w369767 Y := G.w405995
  have hU' : w369767 fun ω => Φ (Y ω) := w063112.w523873 hU Φ
  have e1 := v724198.w445639 hU (fun y => F y ∈ S')
  have e2 := v724198.w445639 hU' (fun y => F y ∈ S')
  have l1 : v780494 (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') = v780494 (fun ω => F (Y ω) ∈ S') := by
    congr 1; funext ω; rw [hF]
  have w079641 : v780494 (fun ω => (fun j : Fin G.N => top G j ω + w909024 b (G.M 0) (t j)) ∈ S') =
      v780494 (fun ω => F (Φ (Y ω)) ∈ S') := by
    have hF' : ∀ ω (j : Fin G.N), top G j ω = F (Y ω) j := fun ω j => congrFun (hF ω) j
    congr 1; funext ω; rw [w623109]; simp only [hF']
  exact l1.trans (e1.trans (e2.symm.trans w079641.symm))

end w883580.Field.w083008
