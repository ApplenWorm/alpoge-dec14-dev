module
public import P.M52356
public import P.M78596

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Real w351061 Height
open w387988.w113691 w387988.w897473 w387988.w295499 w387988.w233111 w439130.V.w618655

def w299426 (B : ℕ) : ℕ := B + 10200

def w335829 (B : ℕ) : ℕ := 136 * (2 * w299426 B ^ 2 + 10)

def w054618 (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  w666636 (w299426 B ^ 2) (R (w299426 B ^ 2) (w335829 B))
      (C (w299426 B ^ 2) (w335829 B) + 10) +
    2 * (2 * w299426 B) *
      (B + w806049 (2 * w299426 B) (U (4 * (4 * (2 * w299426 B) + 1) ^ 3))) + 1

def w946203 (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  B + 2 + w054618 R C U (B + 2) + 1

def w738265 (M t : ℕ) : ℕ := (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2)

def w324887 (G : ℕ → ℕ) : ℕ :=
  w946203 (fun M t => G (w738265 M t) + M) (fun M t => G (w738265 M t) + 1)
    (fun c => G (c + 2)) (G 7)

def w166727 {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) :
    (Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M) → K :=
  Sum.elim (Sum.elim e e') (Sum.elim (fun p => e p.1 - e p.2) fun p => e' p.1 - e' p.2)

def w699512 {K : Type} [Field K] {M : ℕ} (e : Fin M → K) (x : K) : Unit ⊕ Fin M → K :=
  Sum.elim (fun _ => x) fun a => x - e a

def w314576 : Prop :=
  ∀ (G : ℕ → ℕ) (g M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K),
    w607234 G → 2 * M ^ 2 + 3 * M + 2 ≤ g → finrank ℚ K ≤ g → (G g + M : ℕ) < T.encard →
      ∃ x ∈ T, (∀ a, x ≠ e a) ∧ w092658 (w166727 e e') (w699512 e x) (fun _ _ => 1)
        (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (w166727 e e' j) +
          ∑ l, logHeight₁ (w699512 e x l)) + (log |(discr K : ℝ)| / (g + 1) + G g))

def w845207 : Prop :=
  ∀ (M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (x : K) (E : ℝ), 0 < M →
    w757361 e → w757361 e' → (∀ a, x ≠ e a) →
      w092658 (w166727 e e') (w699512 e x) (fun _ _ => 1) E →
        finrank ℚ K * w481695 e e' x ≤ E

def w259447 : Prop :=
  ∀ (G : ℕ → ℕ) (M t : ℕ), 0 < M → w607234 G →
    w891021 M 2 t (G (w738265 M t) + M) (G (w738265 M t) + 1)

def w975217 : Prop := w314576 → w845207 → w259447

def w746298 : Prop :=
  w135718 → w500844 → ∀ G : ℕ → ℕ, w174758 G → w254601 (G 7)

end w387988.w623502
