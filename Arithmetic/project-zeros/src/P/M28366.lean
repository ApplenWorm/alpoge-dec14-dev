module
public import P.M48164
public import P.M26091
public import P.M26108
public import P.M70893
public import P.M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w267412
open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v359527

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem w987357 {sc : w816080} {τ' e : ℝ} {y : w889322 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hE : ∀ P, Eqv (yp P))
    (h : v922859 sc τ' y yp e) :
    sc.ω.w953472 e fun P => ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → ∀ E : w131897 → σ → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      (∀ α, v780494 (fun o => E o α ≠ w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.w420401 P (y.Y X)) ((w.core P).v133105 (yp P E)) ≤ e := by
  classical
  obtain ⟨w214124, w966046, -⟩ := w264918 (∀ α, ZMod (q α)) (Z := fun _ : w131897 => ()) ⟨∅, fun _ _ _ => rfl⟩
  refine v052466.w953472.mono _ (h w214124 w966046) le_rfl fun P _ hP => ?_
  intro X hX E w904687 hτ
  obtain ⟨g, rfl⟩ := w369767.conj w966046 hX
  have w076856 : w369767 (w205776 g⁻¹ E) := w904687.w205776 g⁻¹
  have w551961 : ∀ α, v780494 (fun o => w205776 g⁻¹ E o α ≠ w398963 _ (fun o' => ((w214124 o' α).val : ℤ)) o) ≤ τ' := by
    intro α
    have hA : Loc fun o => E o α ≠ w398963 ((P : ℕ) ^ sc.n) (fun o' => ((w205776 g w214124 o' α).val : ℤ)) o := by
      refine Loc.w966344 (Loc.v908891 w904687.1 hX.1) fun o o' ho => ?_
      simp only [Prod.mk.injEq] at ho
      simp only [w398963, ho.1, ho.2]
    have e : (fun o => w205776 g⁻¹ E o α ≠ w398963 ((P : ℕ) ^ sc.n) (fun o' => ((w214124 o' α).val : ℤ)) o) =
        w205776 g⁻¹ (fun o => E o α ≠ w398963 ((P : ℕ) ^ sc.n) (fun o' => ((w205776 g w214124 o' α).val : ℤ)) o) := by
      conv_lhs => rw [← w046331.w455801 g w214124]
      rfl
    rw [e, w428642 _ hA]
    exact hτ α
  have key := hP (w205776 g⁻¹ E) w076856 w551961
  have hy : y.Y (w205776 g w214124) = g • y.Y w214124 := (y.eqv g w214124 w966046).symm
  have hyp : yp P E = g • yp P (w205776 g⁻¹ E) := by
    rw [hE P g _ w076856, ← w046331.w514767, mul_inv_cancel, w046331.w708128]
  rw [hy, hyp, Core.w436187, w484024, _root_.dist_smul]
  exact key

end w920300.v359527.w267412
