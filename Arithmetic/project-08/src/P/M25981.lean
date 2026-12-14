module
public import P.M88393
public import P.M06503
public import P.M25581

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.v113175.v080436]
open w903466
variable {A : v746865} (d : v622112 A) (n C₀ : ℕ)
def _root_.w439130.v113175.w647204 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ (𝒮 : w889322 A n C₀ s) (V : w131897 → ℤ), w323743 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ w076961 𝒮 (s.w485201 a) (s.w485201 a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.w439130.v113175.v033979 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ 𝒮 : w889322 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ w953472 (s.w485201 a) fun p => ∃ yo, w681938 (𝒮 p).T j (s.w485201 a * s.lam) yo ∧
    w949109 (𝒮 p).T s j (s.w485201 a * s.lam) (s.v115716 n C₀ (ex n j)) yo ∧
    dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo (v724479 (s.v115716 n C₀ (ex n j + 1)) l))) ≤ s.w485201 a * s.lam
def _root_.w439130.v113175.v599322 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ 𝒮 : w889322 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ w953472 (s.w485201 a) fun p => ∃ yh, w698470 (𝒮 p).T j (s.w485201 a * s.lam) yh ∧
    ∀ E, w648824 s E (w136914 (v724479 (s.v115716 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yh E)) ≤ s.w485201 a * s.lam
def _root_.w439130.v113175.v817492 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ 𝒮 : w889322 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    w076961 𝒮 (s.w485201 a) (s.w485201 a * s.lam) y (fun p => (𝒮 p).T.q j) (w136914 (v724479 (s.v115716 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.w439130.v113175.w018435 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ (𝒮 : w889322 A n C₀ s) (z : ℝ), 10 * s.w637976 n C₀ ≤ z →
  z ≤ C₁ * s.J → w978549 d 𝒮 (fun p => (𝒮 p).T.G j) z (s.w485201 a) (s.v739766 * j * z + s.lam ^ c)
end w357961.w080701
