module
public import P.M51880

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w903466 v767560

def Ext.v072991 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (τ : L ≃ₐ[ℚ] L) :
    Module.Basis h.D ℤ (𝓞 L) :=
  h.ω.map (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ).toLinearEquiv

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (w809109 : ℝ) (m0 : ℕ)

def w626569 : Prop := ∀ (x : w142571 v642603) (δ θ : ℝ) (hδ : 0 < δ) (a : ℝ≥0), x.v818032 →
  h.w152852 (((h.W.F x).v189190 δ θ hδ).v311397 a) ∧
    h.v319926 (((h.W.F x).v189190 δ θ hδ).v311397 a) ≤ w809109 * (w225675 (h.W.F x) + δ)

def w085846 : Prop := ∀ {k : ℕ} (E : h.w555175 k), ∃ w336717 : v921748 L → ℝ, (∀ p, 0 ≤ w336717 p) ∧
  (∀ s : Finset (v921748 L), ∑ p ∈ s, w336717 p * h.w866283 p ≤
    2 * E.w492462 * (∑ v, h.v319926 (E.z v) + w809109 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462))) ∧
  ∀ (p : v921748 L) (E' : w904492.v999155 (h.A.res p.1.P).M k), E.w540751 p E' →
    (∀ (q : L × L) (q' : w637941 p.1.P × w637941 p.1.P), q ≠ 0 → q' ≠ 0 →
      w225675 ((E'.h (h.A.res p.1.P).mass).v892529 q') ^ 2 = w225675 ((E.h h.W.mass).v892529 q) ^ 2 + 2 * w336717 p) ∧
    ∀ q : 𝓞 L × 𝓞 L, E'.w932892 (p.1.ι q.1, p.1.ι q.2) →
      dist (h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))) (E'.v892529 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤ 4 * E.w492462 * w336717 p

def w905586 : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (𝔞 : Ideal (𝓞 L)), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
  ∀ j, (|(h.v072991 τ).repr y j| : ℝ) ≤ w809109 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)

def w952809 : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L),
  (∀ j, (|(h.v072991 τ).repr a j| : ℝ) ≤ w809109 * NumberField.house (a : L)) ∧
    NumberField.house (a : L) ≤ w809109 * ∑ j, (|(h.v072991 τ).repr a j| : ℝ)

def w846418 : Prop := ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, ∃ 𝔪 : Ideal (𝓞 L),
  Ideal.span {π} = 𝔞 * 𝔪 ∧ Ideal.span {((m0 : ℕ) : 𝓞 L)} ≤ 𝔪 ∧ ∀ φ : L →+* ℂ,
    ‖φ π‖ ≤ w809109 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ∧
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ w809109 * ‖φ π‖

end v166225

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w046855 (p : v921748 L) (y z : h.W.M.F) (R : ℝ) : ℝ :=
  (w225675 (h.w420401 p y ⊞₂ h.w420401 p z).w219048 ^ 2 -
    w530770 (h.w420401 p (y ⊞₂ z)).w219048 (h.w420401 p y ⊞₂ h.w420401 p z).w219048) / (4 * R)

def w292158 (w809109 : ℝ) : Prop :=
  ∀ (y z : h.W.M.F) (δ R : ℝ), 0 < δ → δ ≤ R → h.w152852 y → h.w152852 z → w510657 y δ R → w510657 z δ R →
    ∀ (ν : h.v001272) (s : Finset (v921748 L)), (∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) →
      h.w664959 ν (y ⊞₂ z) + ∑ p ∈ s, h.w866283 p * h.w046855 p y z R ≤
        h.w664959 ν y + h.w664959 ν z + w809109 * R * Real.log (2 * R / δ)

def w891839 (w809109 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.w555175 k),
    (∀ s : 𝓞 L, E.w932892 ((s : L), 1) → h.w152852 (E.v892529 ((s : L), 1)) ∧
      h.v319926 (E.v892529 ((s : L), 1)) ≤ ∑ v, h.v319926 (E.z v) +
        w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H + NumberField.house (s : L)) * (E.w492462 + 1))) ∧
    ∀ p : ℤ × ℤ, IsCoprime p.1 p.2 → E.w932892 ((p.1 : L), (p.2 : L)) →
      h.w152852 (E.v892529 ((p.1 : L), (p.2 : L))) ∧
      h.v319926 (E.v892529 ((p.1 : L), (p.2 : L))) ≤ ∑ v, h.v319926 (E.z v) +
        w809109 * (E.w492462 : ℝ) ^ 2 * (Real.log (2 * E.H * (E.w492462 + 1)) + ht p)

structure w081161 {k : ℕ} (E : h.w555175 k) (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, h.W.v968609 (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

def w045862 (w809109 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.w555175 k), 1 ≤ k → E.w932892 (0, 1) → ∀ (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit),
    h.w081161 E s W → ∀ m : ℕ, (∀ v, w904492.w327685 (E.z v) (m * s v)) →
      h.v319926 (E.v892529 (0, 1)) ≤ ∑ v, h.v319926 (E.z v) + w809109 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
        w809109 * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ))

def w389864 (w809109 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.w555175 k) {R Q : ℕ}, 1 ≤ k → 1 ≤ R → 1 ≤ Q → (∀ v, E.R v = R) → E.H = k →
    (∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) →
    h.v319926 (E.v892529 ((Q : L), 1)) ≤ ∑ v, h.v319926 (E.z v) +
      Real.log Q * (∑ v, w530770 (E.z v) (E.v565840.v892529 (-((v : ℕ) : L), 1)) - w225675 (E.v892529 ((Q : L), 1)) ^ 2) +
      w809109 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * Fintype.card h.D * (k : ℝ) ^ 2 * R)

def w113777 (w809109 : ℝ) {k : ℕ} (E : h.w555175 k) (Hp : ℕ) : ℝ :=
  w809109 * ((E.w492462 : ℝ) + 1) ^ 2 * (∑ v, h.v319926 (E.z v) +
    ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) + ((E.w492462 : ℝ) + 1) * Real.log Hp)

def w036807 (w809109 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    h.w152852 (E.v565840.v892529 ((p.1 : L), (p.2 : L))) ∧
    h.v319926 (E.v565840.v892529 ((p.1 : L), (p.2 : L))) ≤ h.w113777 w809109 E Hp ∧
    ∃ err : v921748 L → ℝ, (∀ q, 0 ≤ err q) ∧ (∀ s : Finset (v921748 L), ∑ q ∈ s, err q * h.w866283 q ≤ h.w113777 w809109 E Hp) ∧
      ∀ (q : v921748 L) (E' : w904492.v999155 (h.A.res q.1.P).M k), E.w540751 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        dist (h.w420401 q (E.v565840.v892529 ((p.1 : L), (p.2 : L)))) (E'.v565840.v892529 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
          4 * E.w492462 * err q

end v166225


namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w606687 (ν : h.v001272) : ℝ := ∑ p ∈ ν.supp, h.w866283 p * dist (ν.n p) v887503.o

def w779896 (w809109 : ℝ) : Prop :=
  ∀ (y : h.W.M.F) (R B δ : ℝ) (I I₀ : Finset v642603), h.IsRat y R B → w080701.w964890 I y → 1 ≤ R → 0 < δ →
    δ ≤ 1 → ∃ (y' : h.W.M.F) (J : Finset v642603), Disjoint J I₀ ∧ w080701.w964890 (I ∪ J) y' ∧
      h.IsRat y' (w809109 * R) (B + w809109 * R * Real.log (2 * R / δ)) ∧
      dist y' y ≤ w809109 * w225675 (w080701.w962033 y) + δ ∧ w225675 (w080701.w962033 y') ≤ δ ∧
      ∀ ν : h.v001272, h.w664959 ν y' ≤ h.w664959 ν y + w809109 * R * Real.log (2 * R / δ) + dist y' y * h.w606687 ν

def w308067 (w809109 : ℝ) : Prop :=
  ∀ (S₀ : h.W.M.F) (R B κ δ : ℝ) (J I' : Finset v642603), h.w152852 S₀ → w510657 S₀ δ R → w080701.w964890 J S₀ →
    h.v319926 S₀ ≤ B → Disjoint I' J → 1 ≤ R → 0 ≤ B → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ κ / (B + 3) →
    ∃ w421579 : h.W.M.F, h.w152852 w421579 ∧ w510657 w421579 δ (R + 1) ∧ (∃ J' : Finset v642603, w080701.w964890 J' w421579 ∧ Disjoint J' I') ∧
      dist w421579 S₀ ≤ κ ∧ h.v319926 w421579 ≤ B + 1 ∧
      ∀ x : h.W.M.F, h.w152852 x → w510657 x δ R → w080701.w964890 I' x → w225675 (w080701.w962033 x) ≤ κ / (B + 3) →
        h.v319926 w421579 - w809109 - w809109 * R * Real.log (2 * R / δ) ^ 2 ≤ h.v319926 (w421579 ⊞₂ x)

end v166225

structure v602443 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (w809109 : ℝ) (m0 : ℕ) :
    Prop where
  hundred : 100 ≤ w809109
  w242273 : (Fintype.card h.D : ℝ) ≤ w809109
  w768198 : 0 < m0
  w243462 : (m0 : ℝ) ≤ w809109
  w780036 : h.w626569 w809109
  box : h.w292158 w809109
  w598983 : h.w891839 w809109
  w752587 : h.w045862 w809109
  w254038 : h.w389864 w809109
  node : h.w036807 w809109
  w265918 : h.w779896 w809109
  w321302 : h.w308067 w809109
  goodReduction : h.w085846 w809109
  cover : h.w905586 w809109
  house : h.w952809 w809109
  short : h.w846418 w809109 m0

end w883580.Field
