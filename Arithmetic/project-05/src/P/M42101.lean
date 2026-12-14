module
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w711204

variable {E K : Type} [Field E] [Field K] [Algebra E K]

theorem w563119 {g m : ℕ} {e : Fin m → Fin g → E} {x : Fin g → E} (hx : x ∈ Submodule.span E (Set.range e)) :
    (fun a => algebraMap E K (x a)) ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    convert Submodule.zero_mem _ using 1
    funext a
    simp
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1
    funext a
    simp
  | smul c x _ hx =>
    convert Submodule.smul_mem _ (algebraMap E K c) hx using 1
    funext a
    simp

theorem w154901 {g m : ℕ} (e : Fin m → Fin g → E) :
    ∃ (p : ℕ) (lam : Fin p → Fin g → E), ∀ t : Fin g → K,
      (∀ i, ∑ a, lam i a • t a = 0) ↔ t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  classical
  obtain ⟨m', e', σ, w681963, -, w477261⟩ := w671996.w131125 (Submodule.span E (Set.range e))
  have w354342 : ∀ (t : Fin g → K) (i : Fin g),
      ∑ a, ((if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0) • t a =
        t i - ∑ s, e' s i • t (σ s) := by
    intro t i
    simp only [sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨g, fun i a => (if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have key : t = ∑ s, t (σ s) • fun a => algebraMap E K (e' s a) := by
      funext i
      have hi := ht i
      rw [w354342, sub_eq_zero] at hi
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (w563119 (w681963 s))
  · intro i
    rw [w354342]
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj := congrFun (w477261 (e j) (Submodule.subset_span ⟨j, rfl⟩)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      show algebraMap E K (e j i) - ∑ s, e' s i • algebraMap E K (e j (σ s)) = 0
      rw [sub_eq_zero, hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Algebra.smul_def, mul_comm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : ∀ s, e' s i • (c • x) (σ s) = c * (e' s i • x (σ s)) := fun s => by
        rw [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
      simp only [hc, ← Finset.mul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, hx, mul_zero]

end w387988.w430892.w711204
