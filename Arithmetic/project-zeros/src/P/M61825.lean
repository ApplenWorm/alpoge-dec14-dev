module

public import P.M23373
public import P.M64110
import P.M86502

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

structure w900195 (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  w106771 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  w965123 : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) →
    (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  w374375 : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T)
    (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) →
    (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
private def w900195.w957108 {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : w900195 R T) :
    w573529.w911336 R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.w106771, NNReal.coe_zero]
  row a s t := (r.w965123 _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.w965123 _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.w374375 (fun _ => ⊤) (fun _ => ⊤) a a' t t'
      0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  w881442 a a' t t' w := by
    have h := (r.w374375 (fun _ => ⊤) (fun _ => ⊤) a a' t t'
      w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
theorem w900195.w188710 {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : w900195 R T) :
    ∃ (M : w322504.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        w322504.w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.w957108.w188710
end w357961
