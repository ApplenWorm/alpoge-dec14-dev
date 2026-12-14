module
public import P.M88393
public import P.M50171
public import P.M50577
public import P.M25581

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} (d : v622112 A) (n C₀ : ℕ)
def _root_.w439130.w181769.w647204 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (V : w131897 → ℤ), w323743 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((w439130.w181769.v594492 s) + 1) (s.lam ^ c) ∧ w439130.w181769.w076961 𝒮 ((w439130.w181769.w485201 s) a) ((w439130.w181769.w485201 s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
structure _root_.w439130.w181769.v010282 {s : Sc} (𝒮 : w439130.w181769.w889322 A n C₀ s) {j : ℕ} (B : w852595 s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G ((w439130.w181769.v594492 s) + 1) D
  lift : w439130.w181769.w076961 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (w136914 B.Y)
  off : ∃ I, w964890 I G ∧ v558972 (s.v115716 n C₀ (ex n j + 1)) B.w688841 ∉ I
structure _root_.w439130.w181769.v750023 {s : Sc} (𝒮 : w439130.w181769.w889322 A n C₀ s) {j : ℕ} (B : w852595 s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  w194650 : dist y (w831599 B.X y) ≤ s.w109547 2
  shadow : w953472 ε fun p => ∃ yo, w681938 (𝒮 p).T j (ε * s.lam) yo ∧ w032032 (yo B.X) R ∧
    dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo B.X)) ≤ ε * s.lam
def _root_.w439130.w181769.w492574 {s : Sc} {j : ℕ} (B : w852595 s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  w953472 ς fun p : w353565 C₀ s.J => dist (B.g p.1 • (A.w420401 p.1 y ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • A.w420401 p.1 G))
    (A.w420401 p.1 y ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • A.w420401 p.1 G) ≤ e
variable (n C₀)
def _root_.w439130.w181769.v033979 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ 𝒮 : w439130.w181769.w889322 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ w953472 ((w439130.w181769.w485201 s) a) fun p => ∃ yo, w681938 (𝒮 p).T j ((w439130.w181769.w485201 s) a * s.lam) yo ∧
    w949109 (𝒮 p).T s j ((w439130.w181769.w485201 s) a * s.lam) (s.v115716 n C₀ (ex n j)) yo ∧
    dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo (v724479 (s.v115716 n C₀ (ex n j + 1)) l))) ≤ (w439130.w181769.w485201 s) a * s.lam
def _root_.w439130.w181769.v599322 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ 𝒮 : w439130.w181769.w889322 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ w953472 ((w439130.w181769.w485201 s) a) fun p => ∃ yh, w698470 (𝒮 p).T j ((w439130.w181769.w485201 s) a * s.lam) yh ∧
    ∀ E, w648824 s E (w136914 (v724479 (s.v115716 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yh E)) ≤ (w439130.w181769.w485201 s) a * s.lam
def _root_.w439130.w181769.v817492 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ 𝒮 : w439130.w181769.w889322 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    w439130.w181769.w076961 𝒮 ((w439130.w181769.w485201 s) a) ((w439130.w181769.w485201 s) a * s.lam) y (fun p => (𝒮 p).T.q j) (w136914 (v724479 (s.v115716 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def _root_.w439130.w181769.w978549 {s : Sc} (𝒮 : w439130.w181769.w889322 A n C₀ s) (x : ∀ p : w353565 C₀ s.J, (w131897 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, v322820 s.J z L → ∃ y, IsRat d y ((w439130.w181769.v594492 s) + 1) D ∧ w439130.w181769.w076961 𝒮 ε ε y x L
def _root_.w439130.w181769.v739766 (s : Sc) : ℝ := (1 + 3 / √(w439130.w181769.v594492 s)) * lo (w439130.w181769.v066965 s) s.lam * v489123 (w439130.w181769.v066965 s)
variable (n C₀)
def _root_.w439130.w181769.w018435 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (z : ℝ), 10 * s.w637976 n C₀ ≤ z →
  z ≤ C₁ * s.J → w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) z ((w439130.w181769.w485201 s) a) ((w439130.w181769.v739766 s) * j * z + s.lam ^ c)
end w357961.w080701
