import P.M13328
import P.M98400
import P.M88122
import P.M10674
import P.M26108
import P.M89334
import P.M81879
import P.M66921

noncomputable section

namespace w403962.w982958

open w357961 w357961.w075803 w903466

def w968059 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ),
      w122264 S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → w122264 S Z w y e' p' m'

theorem w260491 : w968059 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP w982678 E hE => (h P hP w982678 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

def w221632 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ), w122264 S Z w y e p m →
      w122264 S Z (fun P E => (w P E).w219048) y.w219048 e p m

theorem w986075 : w221632 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  rw [w080701.Lift.w767305]
  exact (w560912.w473092 (show w357961.v296260 ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP w982678 E hE)

def w315028 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → w226370) (π :
          ℝ),
      w122264 S Z w y e p m → w587580 Z Z' π → w122264 S Z' w y e (p - π) m

theorem w370254 : w315028 := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => h P hP w982678 E ?_⟩
  simpa using w847934 _ Z' Z E (p - π) π hE (w938751 Z Z' π hoff)

def w349271 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
      w122264 S Z w y e p m → dist y' y ≤ e' → w122264 S Z w y' (e + e') p m

theorem w064122 : w349271 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  have w418967 : dist (A.w420401 P y') (A.w420401 P y) ≤ dist y' y := by
    simpa using (v746865.w586893 P).dist_le_mul y' y
  linarith [dist_triangle (A.w420401 P y') (A.w420401 P y) (w P E), h P hP w982678 E hE]

def w918930 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) (w' : w636742 A n σ) (e' :
          ℝ),
      w122264 S Z w y e p m →
    (∀ P ∈ S.w473136, ∀ E, w369767 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        w122264 S Z w' y (e + e') p m

theorem w885721 : w918930 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  linarith [dist_triangle (A.w420401 P y) (w P E) (w' P E), h P hP w982678 E hE, hw P hP E hE.1]

def w193579 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ), w122264 S Z w y e p m →
      w644071 S w → (∀ α, Loc (Z α)) →
    S.w992336 m fun P => ∀ (g : w354531) E, w239044 ((P : ℕ) ^ n) (w982874 g Z) E p →
        dist (A.w420401 P (g • y)) (w P E) ≤ e

theorem w473374 : w193579 := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 g E hE => ?_⟩
  have w512847 : w982874 g⁻¹ (w982874 g Z) = Z := funext
      fun α => w080701.w046331.w455801 g (Z α)
  have w745764 : w239044 ((P : ℕ) ^ n) Z (fun α => w205776 g⁻¹ (E α)) p := by
    simpa [w512847] using w806348 _ (w982874 g Z) E p hE (fun α => (hL α).w205776 g) g⁻¹
  have w004449 : (fun α => w205776 g (w205776 g⁻¹ (E α))) = E := funext fun α => by
    simpa using w080701.w046331.w455801 g⁻¹ (E α)
  have key := hw P hP (fun α => w205776 g⁻¹ (E α)) g w745764.1
  rw [w004449] at key
  have w418967 : A.w420401 P (g • y) = g • A.w420401 P y := v746865.w925127 P g y
  rw [← key, w418967, _root_.dist_smul]
  exact h P hP w982678 _ w745764

def w457088 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) (g : w354531), w122264 S Z w y e
          p m →
      w644071 S w → (∀ α, Loc (Z α)) → w122264 S (w982874 g Z) w (g • y) e p m

theorem w053468 : w457088 := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := w473374 S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP w982678 E hE => h P hP w982678 g E hE⟩

def w809541 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → w226370) (Y : τ → w226370) (v :
          w636742 A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    w122264 S Y v y e p m →
    S.w992336 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    w122264 S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

theorem w019903 : w809541 := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine w845546 S _ _ _ _ (w159718 S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (w173900 _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)

def w215218 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (w568150 : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.w473136, LipschitzWith 1 (w568150 P)) → (∀ P ∈ S.w473136, ∀ x, A.w420401 P (f x) = w568150 P (A.w420401 P
        x)) →
    w122264 S Z w y e p m → w122264 S Z (fun P E => w568150 P (w P E)) (f y) e p m

theorem w033717 : w215218 := by
  intro A d n S σ _ _ Z w y e p m f w568150 hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP w982678 E hE)

def w607732 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) (w' : w636742 A n σ) (y' :
          A.M.F)
      (e' m' : ℝ),
    w122264 S Z w y e p m → w122264 S Z w' y' e' p m' → S.w623600 y → S.w623600 y' →
    w122264 S Z
        (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.w675907) p (m + m' + S.w068945)

theorem w375096 : w607732 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine w845546 S _ _ _ _ (w159718 S _ _ _ _ (w159718 S _ _ _ _ h h')
    (w635890 S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, w933315 (A.w420401 P y) (A.w420401 P y') (w P E) (w' P E),
    dist_triangle (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') (w P E ⊞₂ w' P E)]

def w419936 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) (w' : w636742 A n σ) (y' :
          A.M.F)
      (e' m' m'' : ℝ),
    w122264 S Z w y e p m → w122264 S Z w' y' e' p m' → S.w623600 y → S.w623600 y' → w505523 S Z p m'' →
    m + m' + m'' + S.w068945 < S.w473136.card →
    ∃ P ∈ S.w473136, ∃ E, w369767
        (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.w675907

theorem w549057 : w419936 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' w512847 hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := w612237 S _ _
    (w159718 S _ _ _ _ (w159718 S _ _ _ _ (w159718 S _ _ _ _ h h') w512847)
      (w635890 S y y' hy hy')) hlt
  have w418967 : dist (A.w420401 P y) (A.w420401 P y') ≤ dist y y' := by
    simpa using (v746865.w586893 P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.w420401 P y) (A.w420401 P y') (w' P E),
    dist_triangle4 (A.w420401 P y) (w P E) (w' P E) (A.w420401 P y'), dist_comm (w P E) (A.w420401 P y),
    dist_comm (w' P E) (A.w420401 P y')]

end w403962.w982958
