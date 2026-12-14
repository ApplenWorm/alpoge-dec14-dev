module

public import P.M08298
public import P.M18644
import P.M91936
import P.M68071
import P.M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

variable {w : w883580.w178017}

def v070966 {m : ℕ} : v617641 → (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ
  | none, Z => Z ∘ Fin.rev
  | some v, Z => w786356 v Z

def w694338 {Φ : Type} {m : ℕ} (v : v617641) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) :
    Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => v070966 v (fun l => x (p.1, l)) p.2

section w662055

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def w184575 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) : w.A.M.F :=
  w381257 (Finset.range m) fun i => w851296 w.A.tow058570 fun o => w694338 v i (T (X o))

theorem w948118 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) : Eqv (w184575 (w := w) v T) := by
  intro g X hX
  simp only [w184575]
  rw [w093033]
  exact w660159 fun i _ => w700113 g (hX.1.comp fun x => w694338 v i (T x))

theorem w608074 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) (hX : w369767 X) :
    (w184575 (w := w) v T X).v463997 = 0 := by
  simp only [w184575]
  rw [w883580.w586851]
  exact Finset.sum_eq_zero fun i _ =>
    (w.A.tow058570.w292090 (w437213 (hX.1.comp fun x => w694338 v i (T x)))).1

theorem w552953 {Δ τ : Type} {Z : w131897 → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, v050344 Z (u i)) : v050344 Z (w381257 s u) := by
  intro g hg
  rw [w093033]
  exact w660159 fun i hi => hu i hi g hg

theorem w076037 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) (hX : w369767 X) :
    v050344 X (w184575 (w := w) v T X) := by
  simp only [w184575]
  exact w552953 _ fun i _ => (w866599 (hX.1.comp fun x => w694338 v i (T x))).mono
    fun ω ω' h => congrArg (fun x => w694338 v i (T x)) h

def v211162 (m : ℕ) (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) : w889322 w Γ where
  Y := w184575 v T
  eqv := w948118 v T
  mean := w608074 v T
  fix := w076037 v T

end w662055

section w652188

variable {Γ : Type} [Fintype Γ]

def w071925 : Fin 3 → v617641 := ![none, some (-2), some (-1)]

def w364621 : v617641 → ℝ≥0
  | none => 4
  | some _ => 3

theorem w999859 : Function.Injective (![0, 1, 2] : Fin 3 → ℤ) := by
  unfold Function.Injective
  decide

def w966174 (ϖ : ℝ≥0) (R : ℕ) (z : v617641 → w889322 w Γ) : w889322 w Γ :=
  w889322.smul 3 (v477383.w482450 w999859 (1, 0) ϖ R fun i => w889322.smul (w364621 (w071925 i)) (z (w071925 i)))

end w652188

end w920300.Filter
