module

public import P.M87689

@[expose] public section

open Finset

namespace w357961

namespace w080086.w851393
variable {k : ℕ} {Q : Type} (L : Fin 3 → (w651222 → Q) → ℚ)

def v333374 (w : Fin k → Fin 3) (z : w651222 → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

theorem w982233 (τ : Fin 3 → ℕ) :
    w983708 L k τ = ∑ w : Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then v333374 L w else 0 := by
  funext z
  rw [Finset.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

theorem w996142 [DecidableEq Q] (h : L 0 + L 1 + L 2 = w412903 Q) :
    w412903 (Fin k → Q) = ∑ w : Fin k → Fin 3, v333374 L w := by
  funext z
  have hsum : ∀ y, ∑ c, L c y = w412903 Q y := fun y => by rw [Fin.sum_univ_three, ← h]; rfl
  simp only [Finset.sum_apply, v333374]
  rw [← Fintype.prod_sum fun (i : Fin k) c => L c fun l => z l i]
  simp only [hsum, w412903, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun H i d => congrFun (H d) i, fun H d => funext fun i => H i d⟩

theorem w244625 [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(v333374 L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum fun i z => |(L (w i) z : ℝ)|]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [v333374, Rat.cast_prod, abs_prod]
  rfl

def w719858 (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem w519913 (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) : ∃ M, #M = μ ∧ w719858 w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [w719858]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, hlt⟩ := ih (by omega)
    have w713276 : (({i | w i = 0} : Finset (Fin k)) \ M).Nonempty := sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨a, ha, w159613⟩ := exists_min_image _ id w713276
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, id, and_imp] at ha w159613
    refine ⟨insert a M, by rw [card_insert_of_notMem ha.2, hM], forall_mem_insert .. |>.2 ⟨ha.1, h0⟩, ?_⟩
    intro i hi hw
    rw [mem_insert, not_or] at hi
    exact forall_mem_insert .. |>.2 ⟨lt_of_le_of_ne (w159613 i hw hi.2) (Ne.symm hi.1), hlt i hi.2 hw⟩

theorem w719858.v633342 {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : w719858 w M) (h' : w719858 w M')
    (hc : #M = #M') : M = M' := by
  by_contra w713276
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs : M ⊆ M' => w713276 (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs : M' ⊆ M => w713276 (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem w707953 (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    w983708 L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * w433116 L k τ M z := by
  simp only [w433116, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · obtain ⟨M, hM, hf⟩ := w519913 w (hμ.trans_eq (hw 0).symm)
    rw [sum_eq_single_of_mem M (mem_powersetCard_univ.2 hM), ite_eq_left ⟨hw, hf⟩, ← prod_mul_prod_compl M]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hf.1 i hi])
    · intro M' hM' w713276
      rw [ite_eq_right fun H => w713276 (w719858.v633342 H.2 hf ((mem_powersetCard_univ.1 hM').trans hM.symm)),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [ite_eq_right fun H => hw H.1, mul_zero]).symm

theorem w523517 (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : w651222 → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : w433116 L k τ M z = w433116 L k τ M z' := by
  refine sum_congr rfl fun w _ => if_congr Iff.rfl (prod_congr rfl fun i hi => ?_) rfl
  rw [funext fun l => h l i (mem_compl.1 hi)]

end w080086.w851393

end w357961
