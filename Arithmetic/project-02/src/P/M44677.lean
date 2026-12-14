import P.M16477

noncomputable section

namespace w439130.w902588

open IntermediateField Module
open scoped NNReal

theorem w299637 : w553964 0 = 0 := by simp [w553964]

theorem w094607 : w553964 1 = 0 := by simp [w553964]

theorem w309752 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  simp only [w553964, NNReal.coe_mul]
  rw [Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring

theorem w012748 (x : ℝ≥0) : w553964 x⁻¹ = -w553964 x := by
  simp [w553964, Real.log_inv]

theorem w599189 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : w553964 y ≤ w553964 x := by
  simp only [w553964, neg_le_neg_iff]
  exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem w158415 {ι : Type} (s : Finset ι) (f : ι → ℝ≥0) (h : ∀ i ∈ s, f i ≠ 0) :
    w553964 (∏ i ∈ s, f i) = ∑ i ∈ s, w553964 (f i) := by
  simp only [w553964, NNReal.coe_prod]
  rw [Real.log_prod (fun i hi => by exact_mod_cast h i hi), Finset.sum_neg_distrib]

theorem w814998 (x : ℝ≥0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  simp [w553964, Real.log_pow]

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {r : ℕ} {e : Fin r → V}

theorem w430315.v558892 (h : w430315 b ν e) : ν 0 = 0 := by
  have h0 := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Valuation.map_zero] at h0
  rw [h0]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)

theorem w430315.apply (h : w430315 b ν e) (i : Fin r) : ν (e i) = 1 := by
  have h1 := h (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : Ω) : Fin r → Ω) j • e j = e i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have := Finset.le_sup (f := fun j => b ((Pi.single i (1 : Ω) : Fin r → Ω) j)) (Finset.mem_univ i)
    simpa using this

theorem w430315.v548843 (h : w430315 b ν e) : LinearIndependent Ω e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := h g
  rw [hg, h.v558892] at h1
  have hle : b (g i) ≤ Finset.univ.sup fun j => b (g j) :=
    Finset.le_sup (f := fun j => b (g j)) (Finset.mem_univ i)
  rw [← h1] at hle
  exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))

theorem w430315.v361618 (v : V) (w573381 : v ∈ Submodule.span Ω (Set.range e)) :
    ∃ a : Fin r → Ω, v = ∑ i, a i • e i := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp w573381
  exact ⟨a, ha.symm⟩

theorem w430315.smul (h : w430315 b ν e) (c : Ω) {v : V} (w573381 : v ∈ Submodule.span Ω (Set.range e)) :
    ν (c • v) = b c * ν v := by
  obtain ⟨a, rfl⟩ := w430315.v361618 v w573381
  have hc : c • ∑ i, a i • e i = ∑ i, (c * a i) • e i := by
    rw [Finset.smul_sum]; simp [mul_smul]
  rw [hc, h, h]
  simp only [map_mul]
  rw [NNReal.mul_finset_sup]

theorem w430315.v707039 (h : w430315 b ν e) {v w : V} (w573381 : v ∈ Submodule.span Ω (Set.range e))
    (hw : w ∈ Submodule.span Ω (Set.range e)) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨a, rfl⟩ := w430315.v361618 v w573381
  obtain ⟨a', rfl⟩ := w430315.v361618 w hw
  have hs : ∑ i, a i • e i + ∑ i, a' i • e i = ∑ i, (a i + a' i) • e i := by
    rw [← Finset.sum_add_distrib]; simp [add_smul]
  rw [hs, h, h, h]
  apply Finset.sup_le
  intro i _
  refine (Valuation.map_add b _ _).trans (max_le_max ?_ ?_)
  · exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => b (a' j)) (Finset.mem_univ i)

theorem v885827.v245173 {W : Submodule Ω V} (h : v885827 b ν W) : FiniteDimensional Ω W := by
  obtain ⟨r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem v885827.v596929 {W : Submodule Ω V} (h : w430315 b ν e) (hs : Submodule.span Ω (Set.range e) = W) :
    finrank Ω W = r := by
  subst hs
  rw [finrank_span_eq_card h.v548843, Fintype.card_fin]

theorem w936693 (W : Submodule Ω V) (i : Fin (finrank Ω W)) : v929462 W i ∈ W := by
  unfold v929462
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem w621096 (W : Submodule Ω V) [FiniteDimensional Ω W] :
    LinearIndependent Ω (v929462 W) ∧ Submodule.span Ω (Set.range (v929462 W)) = W := by
  have hb : v929462 W = W.subtype ∘ finBasis Ω W := by
    have hf : Module.Finite Ω W := inferInstance
    unfold v929462
    rw [dif_pos hf]
    rfl
  rw [hb]
  refine ⟨(finBasis Ω W).linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  rw [Set.range_comp, Submodule.span_image, (finBasis Ω W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem w430315.congr {ν' : V → ℝ≥0} (h : w430315 b ν e)
    (hν : ∀ v ∈ Submodule.span Ω (Set.range e), ν v = ν' v) : w430315 b ν' e := by
  intro a
  rw [← hν _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), h]

theorem v885827.congr {ν' : V → ℝ≥0} {W : Submodule Ω V} (h : v885827 b ν W) (hν : ∀ v ∈ W, ν v = ν' v) :
    v885827 b ν' W := by
  obtain ⟨r, e, hs, he⟩ := h
  exact ⟨r, e, hs, he.congr fun v w573381 => hν v (hs ▸ w573381)⟩

theorem w819844 {ν' : V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ v ∈ W, ν v = ν' v) (he : ∀ i, e i ∈ W) :
    w907786 Ω ν e = w907786 Ω ν' e := by
  unfold w907786
  congr 1
  funext g
  refine Finset.prod_congr rfl fun i _ => hν _ ?_
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

theorem w223967 {ν₁ ν₂ w459794 w317741 : V → ℝ≥0} {W : Submodule Ω V} (h₁ : ∀ v ∈ W, ν₁ v = w459794 v)
    (h₂ : ∀ v ∈ W, ν₂ v = w317741 v) : drop ν₁ ν₂ W = drop w459794 w317741 W := by
  unfold drop
  rw [w819844 h₁ (w936693 W), w819844 h₂ (w936693 W)]

end Local

section w854257

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem w986376 {ν ν' : w267866 L t → V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) :
    w180682 ν W = w180682 ν' W := by
  unfold w180682
  congr 1
  funext b
  rw [w819844 (hν b) (w936693 W)]

theorem w092911.congr {ν ν' : w267866 L t → V → ℝ≥0} {W : Submodule Ω V} (h : w092911 ν W)
    (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : w092911 ν' W := by
  obtain ⟨hl, N, r, e, hs, hr, ha⟩ := h
  have hm : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ W := fun a =>
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun b => (hl b).congr (hν b), N, r, e, hs, ?_, ?_⟩
  · intro γ b b' w495259 a
    rw [← hν b' _ (hm a), ← hν b _ (hm _), hr γ b b' w495259 a]
  · obtain ⟨c, hc, hp⟩ := ha
    exact ⟨c, hc, fun b hb => (hp b hb).congr fun v w573381 => hν b v (hs ▸ w573381)⟩

def v752461.v906890 : v752461 L t := ⟨⊥, inferInstance⟩

theorem w702783 : v114827 (0 : w267866 L t → ℝ) :=
  ⟨⟨v752461.v906890, fun _ _ _ => rfl⟩, ⟨1, one_ne_zero, fun _ _ => rfl⟩⟩

theorem v114827.map₂ (hA : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b)
    (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) {φ ψ : w267866 L t → ℝ} (hφ : v114827 φ) (hψ : v114827 ψ) :
    v114827 fun b => f (φ b) (ψ b) := by
  obtain ⟨⟨N₁, h₁⟩, a₁⟩ := hφ
  obtain ⟨⟨N₂, h₂⟩, a₂⟩ := hψ
  have := N₁.2
  have := N₂.2
  refine ⟨⟨⟨N₁.1 ⊔ N₂.1, inferInstance⟩, fun b b' hs => ?_⟩, ?_⟩
  · show f (φ b) (ψ b) = f (φ b') (ψ b')
    rw [h₁ b b' fun a ha => hs a ((le_sup_left : N₁.1 ≤ N₁.1 ⊔ N₂.1) ha),
      h₂ b b' fun a ha => hs a ((le_sup_right : N₂.1 ≤ N₁.1 ⊔ N₂.1) ha)]
  · obtain ⟨a, ha, hp⟩ := hA _ _ a₁ a₂
    exact ⟨a, ha, fun b hb => by obtain ⟨h1, h2⟩ := hp b hb; simp [h1, h2, hf]⟩

variable {I : (w267866 L t → ℝ) → ℝ}

theorem w831784.v665726 (hI : w831784 I) : I 0 = 0 := by
  have h := hI.smul 0 0 w702783
  simpa using h

theorem w831784.v121055 (hI : w831784 I) (hA : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b)
    {φ ψ : w267866 L t → ℝ} (hφ : v114827 φ) (hψ : v114827 ψ) : I (φ - ψ) = I φ - I ψ := by
  have hs : v114827 (φ - ψ) := v114827.map₂ hA (fun x y => x - y) (by simp) hφ hψ
  have h := hI.add ψ (φ - ψ) hψ hs
  rw [add_sub_cancel] at h
  linarith

theorem w831784.mono (hI : w831784 I) (hA : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b)
    {φ ψ : w267866 L t → ℝ} (hφ : v114827 φ) (hψ : v114827 ψ) (h : φ ≤ ψ) : I φ ≤ I ψ := by
  have hs : v114827 (ψ - φ) := v114827.map₂ hA (fun x y => x - y) (by simp) hψ hφ
  have h0 := hI.nonneg (ψ - φ) hs fun b => sub_nonneg.mpr (h b)
  rw [hI.v121055 hA hψ hφ] at h0
  linarith

theorem w831784.v078602 (hI : w831784 I) (hA : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (φ : ι → w267866 L t → ℝ) (h : ∀ i ∈ s, v114827 (φ i)) :
    v114827 (∑ i ∈ s, φ i) ∧ I (∑ i ∈ s, φ i) = ∑ i ∈ s, I (φ i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) fun a s ha ih h => ?_
  · simp only [Finset.sum_empty]
    exact ⟨w702783, hI.v665726⟩
  · have h' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨v114827.map₂ hA (fun x y => x + y) (by simp) ha' h'.1, by rw [hI.add _ _ ha' h'.1, h'.2]⟩

end w854257

end w439130.w902588
