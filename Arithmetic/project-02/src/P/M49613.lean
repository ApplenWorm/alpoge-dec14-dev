import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588.w189345

open Module Matrix
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

theorem w560524 {n : ℕ} (e : Fin (n + 1) → V) (a : Fin n → Ω) (y : Ω) :
    ∑ i, (Fin.snoc a y : Fin (n + 1) → Ω) i • e i = ∑ i, a i • e i.castSucc + y • e (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem w826386 {n : ℕ} {E : Fin n → V} {x : V} (h : w430315 b ν (Fin.snoc E x : Fin (n + 1) → V)) :
    w430315 b ν E := by
  intro a
  have h1 := h (Fin.snoc a 0)
  have hs : ∑ i, (Fin.snoc a 0 : Fin (n + 1) → Ω) i • (Fin.snoc E x : Fin (n + 1) → V) i =
      ∑ i, a i • E i := by
    rw [w560524]
    simp
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc]
      exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro j _
    have := Finset.le_sup (f := fun i => b ((Fin.snoc a 0 : Fin (n + 1) → Ω) i))
      (Finset.mem_univ j.castSucc)
    simpa using this

theorem w384469 (hN : ∀ ν : V → ℝ≥0, ∀ W W' : Submodule Ω V, v885827 b ν W → W' ≤ W →
      ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V), Submodule.span Ω (Set.range e) = W' ∧
        Submodule.span Ω (Set.range (Fin.append e e')) = W ∧ w430315 b ν (Fin.append e e'))
    (hV : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), w430315 b ν e →
      w907786 Ω ν (fun i => ∑ j, g i j • e j) = b g.det)
    {n : ℕ} (e : Fin (n + 1) → V) (he : LinearIndependent Ω e)
    (hl : v885827 b ν (Submodule.span Ω (Set.range e))) :
    ∃ β : ℝ≥0, 0 < β ∧ 0 < w907786 Ω ν (fun i => e i.castSucc) ∧
      w907786 Ω ν e = w907786 Ω ν (fun i => e i.castSucc) * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b y ≤ ν (∑ i, a i • e i.castSucc + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν (∑ i, a i • e i.castSucc + e (Fin.last n)) = β := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with w707836
  have hsn : (Fin.snoc e' (e (Fin.last n)) : Fin (n + 1) → V) = e := Fin.snoc_init_self e
  have hli := he
  rw [← hsn, linearIndependent_finSnoc] at hli
  obtain ⟨w382661, hnot⟩ := hli
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  obtain ⟨r₁, s₁, E, E', hE, w004449, w041700⟩ := hN ν _ _ hl hle
  have w300033 : LinearIndependent Ω E := by
    have h := w041700.v548843.comp (Fin.castAdd s₁) (Fin.castAdd_injective _ _)
    simpa [Function.comp_def, Fin.append_left] using h
  have hr₁ : r₁ = n := by
    have h1 := finrank_span_eq_card w300033
    have h2 := finrank_span_eq_card w382661
    rw [hE] at h1
    simpa using h1.symm.trans h2
  subst hr₁
  have hs₁ : s₁ = 1 := by
    have h1 := finrank_span_eq_card w041700.v548843
    have h2 := finrank_span_eq_card he
    rw [w004449] at h1
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hs₁
  rw [Fin.append_right_eq_snoc] at w004449 w041700
  set F : Fin (r₁ + 1) → V := Fin.snoc E (E' 0) with w517647
  have w782158 : w430315 b ν E := w826386 w041700
  have hA : ∀ k, ∃ c : Fin r₁ → Ω, ∑ j, c j • E j = e' k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (hE ▸ Submodule.subset_span ⟨k, rfl⟩)
  choose A₀ hA₀ using hA
  set A : Matrix (Fin r₁) (Fin r₁) Ω := Matrix.of A₀ with w948971
  have hA : ∀ k, ∑ j, A k j • E j = e' k := fun k => by simpa [w948971] using hA₀ k
  obtain ⟨c, hc⟩ : ∃ c : Fin (r₁ + 1) → Ω, ∑ j, c j • F j = e (Fin.last r₁) :=
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (w004449 ▸ Submodule.subset_span ⟨_, rfl⟩)
  have w715850 : ∀ d : Fin (r₁ + 1) → Ω,
      ∑ j, d j • F j = ∑ j, d j.castSucc • E j + d (Fin.last r₁) • E' 0 := by
    intro d
    rw [Fin.sum_univ_castSucc]
    simp [w517647, Fin.snoc_castSucc, Fin.snoc_last]
  have w005232 : c (Fin.last r₁) ≠ 0 := by
    intro h0
    apply hnot
    rw [← hc, w715850, h0, zero_smul, add_zero, ← hE]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have w557112 : A.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hw
    have hsum : ∑ k, w k • e' k = 0 := by
      calc ∑ k, w k • e' k = ∑ j, (w ᵥ* A) j • E j := by
            simp only [← hA, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [hw0]
    exact funext ((Fintype.linearIndependent_iff.mp w382661) w hsum)
  let G : Matrix (Fin (r₁ + 1)) (Fin (r₁ + 1)) Ω :=
    Fin.snoc (α := fun _ => Fin (r₁ + 1) → Ω) (fun k => Fin.snoc (A k) 0) c
  have hG : (fun i => ∑ j, G i j • F j) = e := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [G, Fin.snoc_last]
      exact hc
    · simp only [G, Fin.snoc_castSucc]
      rw [w715850]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
      exact hA k
  have w413371 : G.det = Matrix.det A * c (Fin.last r₁) := by
    have hsub : G.submatrix (Fin.last r₁).succAbove (Fin.last r₁).succAbove = A := by
      ext k j
      rw [Matrix.submatrix_apply, Fin.succAbove_last]
      simp only [G, Fin.snoc_castSucc]
    have hcol : ∀ k : Fin r₁, G k.castSucc (Fin.last r₁) = 0 := by
      intro k
      simp [G]
    have hll : G (Fin.last r₁) (Fin.last r₁) = c (Fin.last r₁) := by simp [G]
    rw [Matrix.det_succ_column G (Fin.last r₁), Fin.sum_univ_castSucc, hsub, hll]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have w462571 : ((-1 : Ω) ^ ((Fin.last r₁ : ℕ) + (Fin.last r₁ : ℕ))) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    rw [w462571, one_mul, mul_comm]
  have hvol : w907786 Ω ν e = b A.det * b (c (Fin.last r₁)) := by
    rw [← hG, hV ν _ F G w041700, w413371, map_mul]
  have w313358 : w907786 Ω ν e' = b A.det := by
    have h := hV ν _ E A w782158
    have hf : (fun i => ∑ j, A i j • E j) = e' := funext hA
    rw [hf] at h
    exact h
  refine ⟨b (c (Fin.last r₁)), (Valuation.pos_iff b).mpr w005232, ?_, ?_, ?_, ?_⟩
  · rw [w313358]
    exact (Valuation.pos_iff b).mpr w557112
  · rw [hvol, w313358]
  ·
    intro a y
    have hrep : ∑ i, a i • e' i + y • e (Fin.last r₁) = ∑ j,
        (Fin.snoc (fun j => (a ᵥ* A) j + y * c j.castSucc) (y * c (Fin.last r₁)) :
          Fin (r₁ + 1) → Ω) j • F j := by
      rw [w715850, ← hc, w715850]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hA, Finset.smul_sum, smul_add, smul_smul,
        add_smul, Finset.sum_add_distrib, Matrix.vecMul, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      abel
    rw [hrep, w041700]
    have := Finset.le_sup (f := fun j => b ((Fin.snoc (fun j => (a ᵥ* A) j + y * c j.castSucc)
      (y * c (Fin.last r₁)) : Fin (r₁ + 1) → Ω) j)) (Finset.mem_univ (Fin.last r₁))
    simp only [Fin.snoc_last, map_mul] at this
    rw [mul_comm]
    exact this
  ·
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr w557112
    refine ⟨-((fun j => c j.castSucc) ᵥ* A⁻¹), ?_⟩
    have hrep : ∑ i, (-((fun j => c j.castSucc) ᵥ* A⁻¹)) i • e' i + e (Fin.last r₁) =
        (c (Fin.last r₁)) • E' 0 := by
      have h1 : ∑ i, (-((fun j => c j.castSucc) ᵥ* A⁻¹)) i • e' i =
          ∑ j, ((-((fun j => c j.castSucc) ᵥ* A⁻¹)) ᵥ* A) j • E j := by
        simp only [← hA, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
      rw [h1, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu,
        Matrix.vecMul_one, ← hc, w715850]
      simp [Finset.sum_neg_distrib, neg_smul]
    have w203289 : (c (Fin.last r₁)) • E' 0 = ∑ j,
        (Fin.snoc (0 : Fin r₁ → Ω) (c (Fin.last r₁)) : Fin (r₁ + 1) → Ω) j • F j := by
      rw [w715850]
      simp
    rw [hrep, w203289, w041700]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · simp
    · have := Finset.le_sup (f := fun j => b ((Fin.snoc (0 : Fin r₁ → Ω) (c (Fin.last r₁)) :
        Fin (r₁ + 1) → Ω) j)) (Finset.mem_univ (Fin.last r₁))
      simpa using this

end w439130.w902588.w189345
