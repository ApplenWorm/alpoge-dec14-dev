import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588.w738769

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

theorem w428516 {n : ℕ} (f : Fin (n + 1) → ℝ≥0) :
    Finset.univ.sup f = max (f 0) (Finset.univ.sup fun i : Fin n => f i.succ) := by
  rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
  rfl

theorem w959689 {n : ℕ} {y : V} {x : Fin n → V} :
    w430315 b ν (Fin.cons y x : Fin (n + 1) → V) ↔ ∀ (a₀ : Ω) (a : Fin n → Ω),
      ν (a₀ • y + ∑ i, a i • x i) = max (b a₀) (Finset.univ.sup fun i => b (a i)) := by
  constructor
  · intro h a₀ a
    have h1 := h (Fin.cons a₀ a)
    rw [Fin.sum_univ_succ, w428516] at h1
    simpa using h1
  · intro h a
    rw [Fin.sum_univ_succ, w428516]
    simpa using h (a 0) fun i => a i.succ

theorem w430315.v440542 {n : ℕ} {y : V} {x : Fin n → V} (h : w430315 b ν (Fin.cons y x : Fin (n + 1) → V)) :
    w430315 b ν x := by
  intro a
  have h1 := w959689.mp h 0 a
  rw [zero_smul, zero_add, Valuation.map_zero] at h1
  rw [h1]
  exact max_eq_right (by positivity)

theorem w142194 {x y : Ω} {m : ℝ≥0} (hy : b y ≤ m) : max (b (x + y)) m = max (b x) m := by
  apply le_antisymm
  · exact max_le ((Valuation.map_add b x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc b x = b ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (b (x + y)) (b (-y)) := Valuation.map_add b _ _
      _ ≤ max (b (x + y)) m := max_le_max le_rfl (by rwa [Valuation.map_neg])

theorem w838435 {n : ℕ} {a d : Fin n → Ω} {m : ℝ≥0} (hd : ∀ i, b (d i) ≤ m) :
    max m (Finset.univ.sup fun i => b (a i + d i)) = max m (Finset.univ.sup fun i => b (a i)) := by
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun i _ => ?_)
    have hi : b (a i) ≤ Finset.univ.sup fun i => b (a i) :=
      Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    exact (Valuation.map_add b _ _).trans (max_le (hi.trans (le_max_right _ _)) ((hd i).trans (le_max_left _ _)))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun i _ => ?_)
    have hi : b (a i + d i) ≤ Finset.univ.sup fun i => b (a i + d i) :=
      Finset.le_sup (f := fun i => b (a i + d i)) (Finset.mem_univ i)
    calc b (a i) = b ((a i + d i) + -d i) := by rw [add_neg_cancel_right]
      _ ≤ max (b (a i + d i)) (b (-d i)) := Valuation.map_add b _ _
      _ ≤ max m (Finset.univ.sup fun i => b (a i + d i)) :=
          max_le (hi.trans (le_max_right _ _)) ((by rw [Valuation.map_neg]; exact hd i : b (-d i) ≤ m).trans (le_max_left _ _))

theorem w430315.w187155 {n : ℕ} {y : V} {x : Fin n → V} (h : w430315 b ν (Fin.cons y x : Fin (n + 1) → V))
    {t : Fin n → Ω} (ht : ∀ i, b (t i) ≤ 1) :
    w430315 b ν (Fin.cons (y + ∑ i, t i • x i) x : Fin (n + 1) → V) := by
  rw [w959689] at h ⊢
  intro a₀ a
  have hs : a₀ • (y + ∑ i, t i • x i) + ∑ i, a i • x i = a₀ • y + ∑ i, (a i + a₀ * t i) • x i := by
    simp only [smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    abel
  rw [hs, h]
  refine w838435 fun i => ?_
  rw [map_mul]
  exact mul_le_of_le_one_right (by positivity) (ht i)

theorem w430315.w013048 {n : ℕ} {y : V} {x : Fin n → V} (h : w430315 b ν (Fin.cons y x : Fin (n + 1) → V))
    {t : Fin n → Ω} (ht : ∀ i, b (t i) ≤ 1) :
    w430315 b ν (Fin.cons y (fun i => x i + t i • y) : Fin (n + 1) → V) := by
  rw [w959689] at h ⊢
  intro a₀ a
  have hs : a₀ • y + ∑ i, a i • (x i + t i • y) = (a₀ + ∑ i, a i * t i) • y + ∑ i, a i • x i := by
    simp only [smul_add, Finset.sum_add_distrib, add_smul, Finset.sum_smul, smul_smul]
    abel
  rw [hs, h]
  refine w142194 (Valuation.map_sum_le b fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_right (by positivity) (ht i)).trans
    (Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i))

theorem w430315.w482572 {n : ℕ} {y : V} {x x' : Fin n → V}
    (h : w430315 b ν (Fin.cons y x : Fin (n + 1) → V)) (h' : w430315 b ν x')
    (hs : Submodule.span Ω (Set.range x') = Submodule.span Ω (Set.range x)) :
    w430315 b ν (Fin.cons y x' : Fin (n + 1) → V) := by
  have hx : w430315 b ν x := w430315.v440542 h
  rw [w959689] at h ⊢
  intro a₀ a
  have hm : ∑ i, a i • x' i ∈ Submodule.span Ω (Set.range x) :=
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨β, hβ⟩ := w430315.v361618 _ hm
  rw [hβ, h, ← hx, ← hβ, h']

theorem w430315.v986267 {m n : ℕ} {e : Fin n → V} (h : w430315 b ν e) (σ : Fin m ≃ Fin n) :
    w430315 b ν (e ∘ σ) := by
  intro a
  have hs : ∑ i, a i • (e ∘ σ) i = ∑ j, a (σ.symm j) • e j :=
    (Equiv.sum_comp σ fun j => a (σ.symm j) • e j).symm.trans (by simp) |>.symm
  rw [hs, h]
  apply le_antisymm
  · exact Finset.sup_le fun j _ => Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ (σ.symm j))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using this

theorem w235188 {n : ℕ} {x y : Fin n → V} (hx : LinearIndependent Ω x)
    (hy : LinearIndependent Ω y) (hm : ∀ i, x i ∈ Submodule.span Ω (Set.range y)) :
    Submodule.span Ω (Set.range x) = Submodule.span Ω (Set.range y) := by
  have : FiniteDimensional Ω (Submodule.span Ω (Set.range y)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range y)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hm)) ?_
  rw [finrank_span_eq_card hx, finrank_span_eq_card hy]

end w439130.w902588.w738769
