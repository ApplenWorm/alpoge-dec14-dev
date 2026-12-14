module
public import P.M47838
public import P.M70872
public import P.M47195
public import P.M52324
public import P.M99648
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.v753664.v182645 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q' : σ' → ℕ} [∀ β, NeZero (q' β)]
    (eqv : σ ≃ σ') {B e : ℝ} (h : w.v753664 ω S n a (fun α => q' (eqv α)) B e) :
    w.v753664 ω S n (fun P => a P ∘ eqv.symm) q' B e := by
  intro X hX
  have hX' : w369767 fun o α => X (eqv α) o := by
    have := w063112.w523873 hX (Equiv.piCongrLeft (fun β => ZMod (q' β)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').v182645 hst eqv
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → w136914 (X β₁) = w136914 (X β₂) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α => w136914 (X (eqv α))) ∘ eqv.symm) = fun β => w136914 (X β) := by
    funext β
    exact key _ _ (eqv.apply_symm_apply β)
  rw [h2] at h1
  exact h1

theorem w087229 {ω : v052466} {S : ℝ} {n Q : ℕ} (h : w323743 ω S n fun _ : Unit => Q) (ι : Type) :
    w323743 ω S n fun _ : ι => Q := fun _ => h ()

theorem w110003 {ω : v052466} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : w323743 ω S n fun _ : Unit => q₀)
    (h₁ : w323743 ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    w323743 ω S n fun _ : Unit => Q := by
  intro _
  refine ⟨(Real.log_le_log (by exact_mod_cast hq₀.trans_le hlo) (by exact_mod_cast hhi)).trans (h₁ ()).1,
    fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem w605720 {ω : v052466} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ} (h : w323743 ω S n q)
    (h' : w323743 ω S n q') : w323743 ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

def w336583 (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem w452610 (r : ℕ) (β : Fin (2 ^ r)) : ((w336583 r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem w462276 (r : ℕ) (β : Fin (2 ^ r)) :
    ((w336583 r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl

end w883580
