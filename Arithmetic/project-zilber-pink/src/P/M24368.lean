import P.M05871

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H
open MvPolynomial W V K
open w703024 (w048350)
open w810138.F (w340002)

structure w384519 (D : w063846) {r : ℕ} (w : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (G : w295602 D.n ℝ → ℂ) (Q : ℕ) (B : ℝ) (A : Fin (v426578 D + 1) → Fin r → ℂ)
    (q : Fin (v426578 D) → MvPolynomial (Fin (v426578 D)) w048350) (d : ℂ) : Prop where
  d0 : d ≠ 0 ∧ w134706 B d ∧ (Q : ℝ) ≤ B
  lin : w049370 z A ∧ (∀ j i, A j i ∈ w340002) ∧ ∀ j, v441415 D.X B 1 (w975141 z A · j) z
  w080424 : v441415 D.X B (w * (v426578 D + 1) + 1) (fun y => d * G y) (w975141 z A)
  w881442 : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0
  w553964 : ∀ y, w245186 D.X (fun x (o : Option _) => o.elim (G x) (z x)) y → G y ≠ 0 ∧ w975141 z A y 0 ≠ 0 ∧ (∀ j, w337609 (w975834 (w975141 z A y)) (q j) ≠ 0) ∧
    ∀ i, w816339 Q (w975834 (w975141 z A y)) (z y i / w975141 z A y 0) ∧ w435135 q (w975834 (w975141 z A y)) B w (d * (z y i * w975141 z A y 0 ^ (w * (v426578 D + 1)) / G y))
def w206699 : Prop := w625077 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → w156585 D M w z β lam ((Δ + 2) ^ c) B →
  ∃ Q A q d, w384519 D w z (fun y => lam * v778588 D β (w975141 z A) y ^ w) Q ((Δ + B + 2) ^ c) A q d
structure w062698 (D D' : w063846) (β : Fin (v426578 D) → w295602 D.n ℂ) (β' : Fin (v426578 D') → w295602 D'.n ℂ) (π : w295602 D'.n ℝ → w295602 D.n ℝ) (J : w295602 D'.n ℝ → ℂ)
    (L : ℕ) : Prop where
  on : Set.MapsTo π D'.X D.X ∧ Set.SurjOn π D'.X D.X
  w499379 : (∀ y ∈ D'.X, J y ≠ 0) ∧ D'.w750543 J ∧ ∀ f, D.w750543 f → D'.w750543 fun x => f (π x)
  wr : ∃ h : v426578 D' = v426578 D, ∀ s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ, (∀ j, D.w750543 (s · j)) → ∀ y ∈ D'.X,
    v778588 D' β' (fun x j => s (π x) (j.cast (congrArg (· + 1) h))) y = J y * v778588 D β s (π y)
  w357546 : ∀ M k f, D.w387038 M k f → D'.w387038 (M * L) k fun y => J y ^ k * f (π y)
def w660818 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : w063846) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam w952561
  (B : ℝ) (L ν : ℕ), D.n ≤ n → D'.n ≤ n → M ≤ Δ → M' ≤ Δ → 0 ≤ B → 0 < L → 0 < ν →
  v200799 D M w z Δ → v200799 D' M' w' z' Δ → w156585 D M w z β lam ((Δ + 2) ^ c) B → w156585 D' M' w' z' β' w952561 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ w134706 ((Δ + B + Real.log (L * ν) + 2) ^ c) d ∧ ∀ π J, w062698 D D' β β' π J L → w129986 D'.X (fun y => z (π y)) z' ν → ∀ i,
    v441415 D'.X ((Δ + B + Real.log (L * ν) + 2) ^ c) w (fun y => d * (w952561 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z'
def w466297 : Prop := w363655 → w412175 → w660818 → w957857

end w581521.w632733.H
