import P.M53586
import P.M32886

set_option autoImplicit false
noncomputable section
namespace w399838.w503246
open Polynomial
open scoped Classical
attribute [-instance] instDecidableEqProd

variable {K K' Γ Γ' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {v' : Valuation K' Γ'}
theorem v537254 (w408590 : ∃ ρ, 1 < v ρ) (w163717 : ∃ ρ, 1 < v' ρ) : w419881.Core (v · ≤ v ·) (v' · ≤ v' ·) := fun d S fin h b => by
  lift S to Finset (K × K') using fin
  have l' := v952775 d
  have c := v777704 (S := S) (P := fun k x => x ∈ w419881.v510590 (k + 1) (S : Set (K × K'))) (fun _ => w419881.v929462) ⟨w419881.v130047, w419881.v452230, w419881.v480196 w419881.v452230⟩
    fun _ _ _ p q => ⟨w419881.add p q, w419881.mul p q⟩
  obtain ⟨b', g⟩ := w296653 w408590 w163717 (S := S) (d := d + 1 + (d + 1)) (fun x p y q => h x (w419881.up (c _ x p) l') y (w419881.up (c _ y q) l')) b
  have e : ∀ f ∈ w419881.v288669 d (w419881.v510590 0 (S : Set (K × K'))), f.eval (b, b') ∈ T (insert (b, b') S) (d + 1 + (d + 1)) := fun f p => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
    refine mono (v078602 fun i m => mul (k := d) ?_ (mono (pow (k := 0) (v929462 (Finset.mem_insert_self _ _)) i)
      (by have := Finset.mem_range.1 m; omega))) (by rw [Finset.card_range])
    rcases p.2 i with e | e | e
    exacts [e ▸ v665726, e ▸ v122109, v929462 (Finset.mem_insert_of_mem e)]
  exact ⟨b', by rintro _ ⟨f, p, rfl⟩ _ ⟨f', q, rfl⟩; exact g _ (e f p) _ (e f' q)⟩
omit [IsAlgClosed K] in
theorem w072722 : w419881.w287700 (v · ≤ v ·) := ⟨by simp, fun x y z o => by simp [mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.2 o) 2)]⟩
omit [IsAlgClosed K] in
theorem w408590 {O : ValuationSubring K} (h : O ≠ ⊤) : ∃ ρ, 1 < O.valuation ρ := by_contra fun q =>
  h (eq_top_iff.2 fun x _ => (O.valuation_le_one_iff x).1 (not_lt.1 fun l => q ⟨x, l⟩))
theorem w704239 : w399838.K.w570464 := w419881.w444515 (T := w884241) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => w072722 (v := w.1.valuation))
  fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => v537254 (w408590 w.2) (w408590 w'.2)

end w399838.w503246
