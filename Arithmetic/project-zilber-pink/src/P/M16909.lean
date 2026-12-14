module
public import P.M99648
public import P.M70872
public import P.M47195
public import P.M64431

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 w357961.w080701.w063112

theorem w178017.w230419 {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {q₁ : ℕ} [NeZero q₁]
    (w604799 : w323743 ω S 1 (fun _ : Unit => q₁)) {Z : w131897 → ZMod q₁} (w512847 : w369767 Z) {V₂ : w131897 → ℤ} (hV₂ : Loc V₂)
    {f g : Nat.Primes → ℝ → ℝ≥0} (w415925 : w263960 ω S 1 (fun P (_ : Unit) => w710744 (f P)))
    (hst : w263960 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → w131897 → ZMod ((P : ℕ) ^ 1)),
      w098394 (v918804 S) (Sum.elim E E') (Sum.elim (fun _ => w136914 Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (v908891 (fun o (_ : Unit) => w136914 Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.w463243 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)))
      (Sum.elim (fun _ => w136914 Z) (fun _ => V₂)) B e) :
    w.v753664 ω S 1 (fun P (_ : Unit) => w710744 (f P)) (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have w129980 : w369767 fun o (_ : Unit) => Z o := w523873 w512847 (Equiv.funUnique Unit (ZMod q₁)).symm
  have w630299 : w733139 ω S 1 (fun P (_ : Unit) => w710744 (f P)) (fun _ => w136914 Z) :=
    w990789 hS w415925 w604799 (X := fun _ => Z) w129980
  have w767376 : Loc (w136914 Z) := w512847.1.w966344 fun ω ω' e => by simp [w136914, e]
  have w271128 : w733139 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)))
      (Sum.elim (fun _ => w136914 Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact w767376
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by nlinarith [hreg.2.1, hreg.1, pow_pos (by linarith [hreg.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg w271128 w630299 hind (by linarith) (by linarith)
  exact w178017.w249892 w415925 (X := fun _ => Z) w129980 h1

end w883580
