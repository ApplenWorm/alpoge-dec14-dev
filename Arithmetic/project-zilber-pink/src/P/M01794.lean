module
public import P.M51577
public import P.M52324
public import P.M99648
public import P.M70872
public import P.M47195

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace w230065

def w721853 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem w110003 {σ τ τ' : Type} {ω : v052466} {S : ℝ} {n q Q Q₁ : ℕ} (x : τ) (y : τ')
    (h₁ : w323743 ω S n fun _ : τ => q) (h₂ : w323743 ω S n fun _ : τ' => Q₁) (hq : q ≤ Q) (hQ : Q ≤ Q₁) (w307765 : 0 < Q) :
    w323743 ω S n fun _ : σ => Q := by
  intro _
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast w307765) (by exact_mod_cast hQ)) (h₂ y).1, fun P hP => ?_⟩
  exact le_trans ((h₁ x).2 P hP) (by exact_mod_cast hq)

theorem w463491 {σ : Type} [Fintype σ] [DecidableEq σ] {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.v753664 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem w892130 {σ : Type} [Fintype σ] [DecidableEq σ] {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ} {B e : ℝ} (h : w.w463243 ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.w463243 ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem w912861 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : w178017}
    {ω : v052466} {S : ℝ} {n : ℕ} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S n a) (w824370 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.v753664 ω S n a p B e) : w.v753664 ω S n a' q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : w369767 fun o (α : σ) => X (eq α) o := by
    have := w063112.w523873 hX (Equiv.piCongrLeft (fun β => ZMod (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').v182645 hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → w136914 (X β₁) = w136914 (X β₂) := by rintro _ _ rfl; rfl
  have e1 : ((fun α => w136914 (X (eq α))) ∘ eq.symm) = fun β => w136914 (X β) := by
    funext β
    exact key _ _ (eq.apply_symm_apply β)
  rw [e1] at h1
  refine w892130 h1 fun P hP => ?_
  funext β
  simp [w824370 P hP]

end w230065

end w883580
