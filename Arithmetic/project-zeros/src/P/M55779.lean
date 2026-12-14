module

public import P.M41945

@[expose] public section

noncomputable section

namespace w920300.w403676.w808617

open w357961

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def v113546 (T : v556251) (S : T.Sub ι) (r : ℕ → Matrix κ ι ℤ) : ℕ → T.Sub ι
  | 0 => S
  | t + 1 => v113546 T S r t ⊓ v747052.Sub.v663963 (r t) ⊥

theorem w463614 (T : v556251) {S : T.Sub ι} (hS : S ∈ T.C ι) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    v113546 T S r t ∈ T.C ι := by
  induction t with
  | zero => exact hS
  | succ t ih => exact T.w088030 (r t) (v113546 T S r t) ih ⊥ (T.bot_mem' κ)

theorem v210382 (T : v556251) {S S' : T.Sub ι} (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    v113546 T S' r t ≤ v113546 T S r t := by
  induction t with
  | zero => exact h
  | succ t ih => exact inf_le_inf_right _ ih

theorem w792014 (T : v556251) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((v113546 T S r t).map (r t)) ((v113546 T S' r t).map (r t)) +
      T.rel (v113546 T S r n) (v113546 T S' r n) = T.rel S S' := by
  induction n with
  | zero => simp [v113546]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    exact (w865360 T (w463614 T hS r n) (w463614 T hS' r n) (v210382 T h r n) (r n)).symm

theorem w654804 (T : v556251) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((v113546 T S r t).map (r t)) ((v113546 T S' r t).map (r t)) ≤
      T.rel S S' := by
  rw [← w792014 T hS hS' h r n]
  exact le_self_add

end w920300.w403676.w808617
