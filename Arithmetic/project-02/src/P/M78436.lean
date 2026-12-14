import P.M09808
import P.M44677

noncomputable section

namespace w439130.w902588.Pair.w348609

open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)

theorem w422558 {x a : ℝ≥0} {S : Set ℝ≥0} (hS : S.Nonempty) (h : ∀ s ∈ S, x ≤ a * s) :
    x ≤ a * sInf S := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨s, hs⟩ := hS
    simpa using h s hs
  · have ha' : 0 < a := pos_iff_ne_zero.mpr ha
    rw [mul_comm, ← div_le_iff₀ ha']
    exact le_csInf hS fun s hs => (div_le_iff₀ ha').mpr (by rw [mul_comm]; exact h s hs)

theorem w765515 {A : Set V} {v : V} (w573381 : v ∈ Submodule.span Ω A) :
    {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧
      v = ∑ i, c i • q i}.Nonempty := by
  obtain ⟨n, c, q, h⟩ := Submodule.mem_span_set'.mp w573381
  exact ⟨Finset.univ.sup fun i => b (c i), n, c, fun i => q i, fun i => (q i).2,
    fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), h.symm⟩

theorem v212980 {A : Set V} {v : V} {s : ℝ≥0} {n : ℕ} (c : Fin n → Ω) (q : Fin n → V)
    (hq : ∀ i, q i ∈ A) (hc : ∀ i, b (c i) ≤ s) (w573381 : v = ∑ i, c i • q i) : v386819 b A v ≤ s :=
  csInf_le (OrderBot.bddBelow _) ⟨n, c, q, hq, hc, w573381⟩

theorem w682604 {A : Set V} {v : V} (w573381 : v ∈ Submodule.span Ω A) {x a : ℝ≥0}
    (h : ∀ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V) (s : ℝ≥0), (∀ i, q i ∈ A) → (∀ i, b (c i) ≤ s) →
      v = ∑ i, c i • q i → x ≤ a * s) :
    x ≤ a * v386819 b A v :=
  w422558 (w765515 b w573381) fun _ ⟨n, c, q, hq, hc, hs⟩ => h n c q _ hq hc hs

theorem v812981 {r : ℕ} {e : Fin r → V} {ν : V → ℝ≥0} (h : w430315 b ν e) {n : ℕ} (c : Fin n → Ω)
    (w : Fin n → V) (hw : ∀ i, w i ∈ Submodule.span Ω (Set.range e)) {s s' : ℝ≥0}
    (hc : ∀ i, b (c i) ≤ s') (hν : ∀ i, ν (w i) ≤ s) : ν (∑ i, c i • w i) ≤ s' * s := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [h.v558892]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hmem : ∑ j ∈ t, c j • w j ∈ Submodule.span Ω (Set.range e) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hw j)
    refine (h.v707039 (Submodule.smul_mem _ _ (hw i)) hmem).trans (max_le ?_ ih)
    rw [h.smul _ (hw i)]
    exact mul_le_mul' (hc i) (hν i)

end w439130.w902588.Pair.w348609

namespace w439130.w902588.Pair

open scoped NNReal
open w348609

theorem w176544 : w254611 := by
  intro Ω V V' V'' _ _ _ _ _ _ _ b A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν W' f s w493687 hA v w573381
    obtain ⟨r, e, rfl, w041700⟩ := w493687
    refine w682604 b w573381 fun n c q s' hq hc hrep => ?_
    subst hrep
    simp only [map_sum, map_smul]
    rw [mul_comm]
    exact v812981 b w041700 c (fun i => f (q i)) (fun i => (hA _ (hq i)).1) hc fun i => (hA _ (hq i)).2
  · intro r e hli w703266 w721131 a
    choose d hd w877104 using w721131
    apply le_antisymm
    · exact v212980 b a e w703266 (fun i => Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)) rfl
    · have w477261 : ∑ i, a i • e i ∈ Submodule.span Ω A :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (w703266 i))
      refine (w682604 b w477261 (a := 1) fun n c q s hq hc hrep => ?_).trans_eq (one_mul _)
      rw [one_mul]
      refine Finset.sup_le fun i _ => ?_
      have hx : ∑ i, (∑ j, c j * d (q j) (hq j) i) • e i = ∑ j, c j • q j := by
        conv_rhs => rw [Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (w877104 (q j) (hq j))]
        simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm
      have h0 := Fintype.linearIndependent_iff.mp hli (fun i => a i - ∑ j, c j * d (q j) (hq j) i)
        (by simp only [sub_smul, Finset.sum_sub_distrib, hx, hrep, sub_self]) i
      rw [sub_eq_zero.mp h0]
      refine Valuation.map_sum_le b fun j _ => ?_
      rw [map_mul, ← mul_one s]
      exact mul_le_mul' (hc j) (hd (q j) (hq j) i)
  · intro A₁ hA₁ v w573381
    refine csInf_le_csInf (OrderBot.bddBelow _) (w765515 b w573381) ?_
    rintro s ⟨n, c, q, hq, hc, h⟩
    exact ⟨n, c, q, fun i => hA₁ (hq i), hc, h⟩
  · intro A' A'' f hf v w573381 v' hv'
    rw [mul_comm]
    refine w682604 b w573381 fun n c q s hq hc hrep => ?_
    rw [mul_comm]
    refine w682604 b hv' fun m c' q' s' hq' hc' w534835 => ?_
    subst hrep w534835
    have hsum : f (∑ i, c i • q i) (∑ j, c' j • q' j) =
        ∑ p : Fin n × Fin m, (c p.1 * c' p.2) • f (q p.1) (q' p.2) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
        mul_smul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    refine v212980 b (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => f (q (finProdFinEquiv.symm k).1) (q' (finProdFinEquiv.symm k).2))
      (fun k => hf _ (hq _) _ (hq' _)) (fun k => ?_) ?_
    · rw [map_mul]
      exact mul_le_mul' (hc _) (hc' _)
    · rw [hsum]
      exact (Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin n × Fin m => (c p.1 * c' p.2) • f (q p.1) (q' p.2))).symm

end w439130.w902588.Pair
