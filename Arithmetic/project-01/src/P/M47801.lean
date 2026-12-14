import P.M55637
import P.M38878

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w183838 w562748 v931748 w049056 w067364 w737806 w811319)

def w913864 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n)), F ∈ w067364 p (w080701.w702044 p) n k τ N →
  ∀ (x : w056039 ι Unit s → v608917 p) (c : w080701.w702044 p),
    ev (w080701.w702044 p) _ (fun l => WittVector.teichmuller p (c ^ w562748 n k τ l) * x l) F = c ^ N * ev (w080701.w702044 p) _ x F

def w082398 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (F : v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n)) (x : w056039 ι Unit s → v608917 p), (x w568198).coeff 0 = 1 →
    ev (w080701.w702044 p) _ x (v931748 p (w080701.w702044 p) n k hn τ E F) = ev (w080701.w702044 p) _ x F

def w915049 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : v129527 (w080701.w702044 p) (fun _ : ι => n)) (x : w056039 ι Unit s → v608917 p) (v : v608917 p), 0 < n →
    (x w568198).coeff 0 = 1 → v * x w568198 = 1 →
    ev (w080701.w702044 p) _ x (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P) =
      ev (w080701.w702044 p) _ (fun l => v ^ w927159 n k τ l * x (Sum.inl l)) P

def w158493 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : v129527 (w080701.w702044 p) (fun _ : ι => n)),
  w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P ∈ w271546 p _ (w080701.w702044 p) (w183838 n k τ) E →
  ∀ (m : v608917 p) (z' : w056039 ι Unit s → v608917 p), m * z' w568198 = 1 →
    ev (w080701.w702044 p) _ z' (v931748 p (w080701.w702044 p) n k hn τ E (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P)) = 0 →
    ev (w080701.w702044 p) _ (fun l => m ^ w927159 n k τ l * z' (Sum.inl l)) P = 0

def w838271 : Prop := w737806 → w811319 → w913864 → w082398 → w915049 → w158493

end w439130.w906888.w735106
