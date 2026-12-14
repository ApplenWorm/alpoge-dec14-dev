import P.M17326

set_option autoImplicit false

noncomputable section
namespace w901613
open IntermediateField Filter w955610 E291425 ENNReal

def w733139 (σ : w816080) (K : σ.I → v896959) : Prop := ∀ C : ℕ, σ.v054060 (fun i =>
  C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr (K i).F : ℝ)|)) = 0

theorem w983438.w706473 {Ω B : Type} [Field Ω] [Algebra w687479 Ω] [Fintype B] {n : ℕ} (hV : w262917)
    (D : Fin n → Derivation w687479 Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → Fin n → Ω) (hu : ∀ β, w527511 D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin w687479 (Set.range y)) (u β i))
    (ε : ℝ) (hε : 0 < ε) : ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (w972091 y u))) ∧
      ∀ (σ : w816080) (z : w439130.V.v294081 Ω σ.Q) (K : σ.I → v896959), w733139 σ K → (∀ g ∈ G, g ∈ z.A) →
        (∀ᶠ i in σ.U, ∀ g ∈ G, σ.rep (z.val g) i ∈ (K i).F) →
        σ.w130151 (fun β => z.val (w527511 D (u β))) (fun β i => z.val (u β i))
          (ENNReal.ofReal ε * σ.w868153 fun o => z.val (w972091 y u o)) := by
  classical
  obtain ⟨hj, G, hG, C, hC⟩ := hV Ω B n D y u hy hu alg ε hε
  let x : _ ⊕ B → Ω := Sum.elim (w972091 y u) fun β => w527511 D (u β)
  have x0 : ∀ o, x o ≠ 0 := Sum.rec (w768137 hy hu) hu
  have w790841 : ∀ o, x o ∈ Subfield.closure (Set.range (w972091 y u)) := Sum.rec (fun o => Subfield.subset_closure ⟨o, rfl⟩) hj
  obtain ⟨G', h1, h2, h3⟩ : ∃ G' : Finset Ω, (∀ g ∈ G', g ∈ Subfield.closure (Set.range (w972091 y u))) ∧ G ⊆ G' ∧
      ∀ o, x o ∈ G' ∧ (x o)⁻¹ ∈ G' := by
    refine ⟨G ∪ (Finset.univ.image x ∪ Finset.univ.image fun o => (x o)⁻¹), fun g hg => ?_, Finset.subset_union_left,
      fun o => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      obtain hg | ⟨o, -, rfl⟩ | ⟨o, -, rfl⟩ := hg
      exacts [hG g hg, w790841 o, inv_mem (w790841 o)]
    · simp only [Finset.mem_union, Finset.mem_image]
      exact ⟨.inr (.inl ⟨o, Finset.mem_univ _, rfl⟩), .inr (.inr ⟨o, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨G', h1, fun σ z K hT hz hK => ?_⟩
  refine ⟨fun i => ε * v818239 (fun o => σ.rep (z.val (w972091 y u o)) i) + C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) *
    (1 + Real.log |(NumberField.discr (K i).F : ℝ)|), ?_, (σ.w278068 _ _).trans ?_⟩
  · obtain ⟨K', w456038, w475049⟩ : ∃ K' : σ.I → v896959, (∀ i, ∀ g ∈ G', σ.rep (z.val g) i ∈ (K' i).F) ∧ ∀ᶠ i in σ.U, K i = K' i := by
      refine ⟨fun i => if ∀ g ∈ G', σ.rep (z.val g) i ∈ (K i).F then K i else v896959.gen fun g : G' => σ.rep (z.val g) i,
        fun i g hg => ?_, hK.mono fun i h => (if_pos h).symm⟩
      beta_reduce
      split_ifs with h
      exacts [h g hg, v896959.w551681 (fun g : G' => σ.rep (z.val g) i) ⟨g, hg⟩]
    filter_upwards [w475049, σ.w105066 z G' hz K' w456038] with i e ⟨z', _, w105579⟩
    rw [e]
    generalize K' i = K at z' w105579 ⊢
    have nz : ∀ o, z'.val (x o) ≠ 0 := fun o => by
      rw [w439130.V.v294081.val, dif_pos (w105579 _ (h3 o).1).1]
      refine left_ne_zero_of_mul_eq_one (b := z'.φ ⟨_, (w105579 _ (h3 o).2).1⟩) ?_
      rw [← map_mul, ← map_one z'.φ]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ (x0 o)))
    refine ⟨K, fun β => z'.val (w527511 D (u β)), fun β k => z'.val (u β k), fun β => (w105579 _ (h3 (.inr β)).1).2.symm,
      fun β k => (w105579 _ (h3 (.inl (some (.inr (β, k))))).1).2.symm, fun β => ⟨nz (.inr β),
        fun k => nz (.inl (some (.inr (β, k))))⟩, fun a b => (hC K.F z' (fun g hg => (w105579 g (h2 hg)).1) a b).trans ?_⟩
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have w763331 : 0 ≤ Real.log |(NumberField.discr K.F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    rw [show (fun o => σ.rep (z.val (w972091 y u o)) i) = fun o => (z'.val (w972091 y u o) : w687479) from
      funext fun o => (w105579 _ (h3 (.inl o)).1).2.symm, w466653, add_mul, mul_assoc ε, div_mul_cancel₀ _ (by linarith)]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) d1)
  · have a1 := σ.v277031 (C := 0) (g := fun i => v818239 fun o => σ.rep (z.val (w972091 y u o)) i) zero_le_one hε.le
      (.of_forall fun i => ((one_mul _).trans (add_zero _).symm).le)
    rw [hT C, add_zero]
    rwa [ENNReal.ofReal_one, one_mul] at a1

end w901613
