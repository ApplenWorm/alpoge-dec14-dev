module
public import P.M12419

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module w439130.V w439130.V.w618655 w387988.w233111

section Aux
variable {L F : Type} [Field L] [Field F]

private theorem w276910 (z : v294081 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [v294081.val, hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  rw [← map_mul]
  rfl

private theorem w590253 (z : v294081 L F) : z.val 1 = 1 := by
  simp only [v294081.val, z.A.one_mem, ↓reduceDIte]
  rw [← map_one z.φ]
  rfl

private theorem w075963 (z : v294081 L F) {x u : L} (hx : x ∈ z.A) (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A)
    (h0 : z.val u ≠ 0) : z.val (x / u) = z.val x / z.val u := by
  have w713276 : u ≠ 0 := by
    rintro rfl
    apply h0
    simp only [v294081.val, z.A.zero_mem, ↓reduceDIte]
    rw [← map_zero z.φ]
    rfl
  have hinv : z.val u⁻¹ = (z.val u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← w276910 z hu hu', mul_inv_cancel₀ w713276, w590253]
  rw [div_eq_mul_inv, w276910 z hx hu', hinv, div_eq_mul_inv]

end Aux

theorem w401808 : w846693 := by
  intro hT k F L Z M ν _ _ _ _ _ _ _ _ _ D z 𝒰 co S Ξ c p v E h𝒰 hS w631905 w943557 w740289 a b
    ha hb hunit
  have w107972 : ∀ i, ∀ u ∈ Ξ i,
      z.val (D i u / u) = z.val (D i u) / z.val u ∧ z.val (D i u / u) ≠ 0 := by
    intro i u hu
    obtain ⟨w971712, w167379⟩ := w943557 i u hu
    obtain ⟨w598513, w178664, hu0, -, hDA⟩ := h𝒰 u w971712
    have hq := w075963 z (hDA i).1 w598513 w178664 hu0
    refine ⟨hq, ?_⟩
    rw [hq]
    exact div_ne_zero (h𝒰 _ w167379).2.2.1 hu0
  have key : ∀ x : M → L, (∀ i, x i ∈ Ξ i) →
      w015344 p v (fun s => Sum.inr (co (x s))) = ∏ i, z.val (D i (x i) / x i) := by
    intro x hx
    have hA : ∀ i, x i ∈ z.A ∧ (x i)⁻¹ ∈ z.A ∧ ∀ s, D s (x i) ∈ z.A := fun i =>
      ⟨(h𝒰 _ (w943557 i _ (hx i)).1).1, (h𝒰 _ (w943557 i _ (hx i)).1).2.1,
        fun s => ((h𝒰 _ (w943557 i _ (hx i)).1).2.2.2.2 s).1⟩
    rw [← hT k L F M D Ξ z x w631905 hx hA]
    unfold w015344
    congr 1
    ext s t
    simp only [Matrix.of_apply]
    rw [((h𝒰 _ (w943557 t _ (hx t)).1).2.2.2.2 s).2, (h𝒰 _ (w943557 t _ (hx t)).1).2.2.2.1]
  have w713276 : ∀ x : M → L, (∀ i, x i ∈ Ξ i) → ∏ i, z.val (D i (x i) / x i) ≠ 0 := fun x hx =>
    Finset.prod_ne_zero_iff.2 fun i _ => (w107972 i _ (hx i)).2
  have h := w740289 (fun w s => Sum.inr (co (a s w))) (fun w s => Sum.inr (co (b s w)))
    (fun w => by rw [key _ fun i => ha i w]; exact w713276 _ fun i => ha i w)
    (fun w => by rw [key _ fun i => hb i w]; exact w713276 _ fun i => hb i w)
  have hif : ∀ w : FinitePlace F,
      ¬ ((∀ j, c j ≠ 0 → w (c j) = 1) ∧ ∃ s, w (p (Sum.inr (co (b s w)))) ≠ 1) := by
    rintro w ⟨hc, s, hs⟩
    apply hs
    have w316422 := h𝒰 _ (w943557 s _ (hb s w)).1
    rw [w316422.2.2.2.1]
    refine hunit w (fun e he => ?_) s
    obtain ⟨he0, j, hj⟩ := hS e he
    rw [← hj]
    exact hc j (hj ▸ he0)
  simp only [hif, ite_false, sub_zero] at h
  simp only [key _ fun i => ha i _, key _ fun i => hb i _, map_prod] at h
  have w621234 : ∀ w : InfinitePlace F, Real.log (∏ i, w (z.val (D i (a i w) / a i w))) =
      ∑ i, Real.log (w (z.val (D i (a i w) / a i w))) := fun w =>
    Real.log_prod fun i _ => (InfinitePlace.pos_iff.2 (w107972 i _ (ha i w)).2).ne'
  have w295950 : ∀ w : FinitePlace F, Real.log (∏ i, w (z.val (D i (b i w) / b i w))) =
      ∑ i, Real.log (w (z.val (D i (b i w) / b i w))) := fun w =>
    Real.log_prod fun i _ => (FinitePlace.pos_iff.2 (w107972 i _ (hb i w)).2).ne'
  simp only [w621234, w295950] at h
  have hfin : ∀ i ∈ (Finset.univ : Finset M),
      (fun w : FinitePlace F => Real.log (w (z.val (D i (b i w) / b i w)))).HasFiniteSupport := by
    intro i _
    refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (w107972 i u hu).2).subset ?_
    intro w hw
    simp only [Function.mem_support] at hw
    simp only [Set.mem_iUnion]
    refine ⟨b i w, hb i w, ?_⟩
    intro h1
    simp only at h1
    exact hw (by rw [h1, Real.log_one])
  unfold w556843
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  beta_reduce
  rw [Finset.sum_add_distrib, Finset.sum_comm, sum_finsum_comm _ _ hfin]
  simpa only [Finset.mul_sum] using h

end w387988.w897473
