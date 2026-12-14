module
public import P.M55214
public import P.M97616
public import P.M83547
public import P.M40210
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.v753664.v182645 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.v753664 ω S n a β (fun α => q' (eqv α)) B e) :
    w.v753664 ω S n (fun P => a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : w369767 fun o α => X (eqv α) o := by
    have := w063112.w523873 hX (Equiv.piCongrLeft (fun α => w778835 w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').v182645 hst eqv
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → (fun o => w136914 (w.v072991 β) (X α₁ o)) = fun o => w136914 (w.v072991 β) (X α₂ o) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α o => w136914 (w.v072991 β) (X (eqv α) o)) ∘ eqv.symm) = fun α o => w136914 (w.v072991 β) (X α o) := by
    funext α
    exact key _ _ (eqv.apply_symm_apply α)
  rw [h2] at h1
  exact h1

theorem w087229 {w : w178017 L} {ω : v052466} {S : ℝ} {n Q : ℕ} (h : w.w323743 ω S n fun _ : Unit => Q)
    (ι : Type) : w.w323743 ω S n fun _ : ι => Q := by
  exact fun _ => h ()

theorem w110003 {w : w178017 L} {ω : v052466} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : w.w323743 ω S n fun _ : Unit => q₀)
    (h₁ : w.w323743 ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    w.w323743 ω S n fun _ : Unit => Q := by
  intro _
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hq₀.trans_le hlo
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hQ (by exact_mod_cast hhi))
    (Nat.cast_nonneg _)) (h₁ ()).1, fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

theorem w605720 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {q : σ → ℕ} {q' : σ' → ℕ} (h : w.w323743 ω S n q) (h' : w.w323743 ω S n q') : w.w323743 ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

end w883580.Field.v690086
