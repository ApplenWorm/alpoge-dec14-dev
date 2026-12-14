import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical Matrix

namespace w147634

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r : ℕ}

theorem w972818 : up K (0 : Fin r → Ω) = 0 := by
  ext <;> simp [up]

theorem w759210 (a c : Fin r → Ω) : up K (a + c) = up K a + up K c := by
  ext <;> simp [up]

theorem w642625 (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

def w318993 (ε : Matrix (Fin r) (Fin r) Ω) : Fin (r + 1) → w467740 K r :=
  Fin.lastCases (0, 1) fun i => up K (ε i)

theorem w898613 (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    LinearIndependent K (w318993 (K := K) ε) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [w318993, Fin.lastCases_castSucc, Fin.lastCases_last] at hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, up, mul_zero, Finset.sum_const_zero, zero_add,
    Prod.snd_zero, smul_eq_mul, mul_one] at h2
  have h1 := congrArg Prod.fst hg
  simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, h2, zero_smul, add_zero] at h1
  have w573381 : (fun i : Fin r => g i.castSucc) ᵥ* ε.map (algebraMap Ω K) = 0 := by
    ext j
    have := congrFun h1 j
    simpa [up, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  have w557112 : (ε.map (algebraMap Ω K)).det ≠ 0 := by
    rw [show (ε.map (algebraMap Ω K)).det = algebraMap Ω K ε.det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).2 hε
  have hz : (fun i : Fin r => g i.castSucc) = 0 := by
    by_contra w713276
    exact w557112 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, w713276, w573381⟩)
  intro i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast i => exact congrFun hz i

theorem v547014 : Fintype.card (Fin (r + 1)) = finrank K (w467740 K r) := by
  simp [Module.finrank_prod]

theorem w120693 (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    ∃ e : Basis (Fin (r + 1)) K (w467740 K r), w916388 ε e := by
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (w898613 ε hε) v547014, ?_, ?_⟩
  · intro i
    simp [w318993]
  · simp [w318993]

theorem w112340 {M : Submodule K (w467740 K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M) {v : Fin r → Ω}
    (w573381 : v ∈ Submodule.span Ω E) : up K v ∈ M := by
  induction w573381 using Submodule.span_induction with
  | mem e he => exact hE e he
  | zero => rw [w972818]; exact M.zero_mem
  | add a c _ _ ha hc => rw [w759210]; exact M.add_mem ha hc
  | smul c a _ ha => rw [w642625]; exact M.smul_mem _ ha

theorem w714538 {M : Submodule K (w467740 K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M)
    (w477261 : Submodule.span Ω E = ⊤) (w : Fin r → K) {σ : K} (hσ : σ ≠ 0) (hw : ((w, σ) : w467740 K r) ∈ M) :
    M = ⊤ := by
  have hbase : ∀ v : Fin r → K, ((v, 0) : w467740 K r) ∈ M := by
    intro v
    have w573381 : ((v, 0) : w467740 K r) = ∑ j, v j • up K (Pi.single j (1 : Ω)) := by
      ext i
      · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [up, Prod.snd_sum]
    rw [w573381]
    exact M.sum_mem fun j _ => M.smul_mem _ (w112340 E hE (w477261 ▸ Submodule.mem_top))
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have hvc : ((v, c) : w467740 K r) = (c / σ) • ((w, σ) : w467740 K r) + ((v - (c / σ) • w, 0) : w467740 K r) := by
    ext i
    · simp
    · simp [div_mul_cancel₀ _ hσ]
  rw [hvc]
  exact M.add_mem (M.smul_mem _ hw) (hbase _)

theorem v237384 {L : Type} [Field L] [Algebra L Ω] {t : Ω} {x : K} (k : w032377) (w733344 : w737261) (hL : v696127 L t)
    (hx : v696127 Ω x) {A A' : Derivation ℤ K K} {κ : Fin r → Ω} {ν : w267866 L t → (Fin r → Ω) → ℝ≥0}
    {P : Finset (Fin r → Ω)} {G : Finset (w467740 K r)} {D w859874 w418122 : v445937 K} (hS : w681938 A A' κ ν P G D w859874 w418122) :
    Submodule.span K (G : Set (w467740 K r)) = ⊤ := by
  have := hx.closed
  obtain ⟨b⟩ := k.w551985 hL
  obtain ⟨u, θ, y, hu, hθ, hy, -, p, -, -, w, hG⟩ := hS.shape b ⊤ fun _ _ => ValuationSubring.mem_top _
  have hu0 := ((w733344 K ⊤).2.1 D u hu).1
  have w965683 := ((w733344 K ⊤).2.1 w859874 θ hθ).1
  have hy0 := ((w733344 K ⊤).2.1 (-w418122) y hy).1
  set M := Submodule.span K (G : Set (w467740 K r))
  have key : ∀ s, s ∈ Submodule.span (⊤ : ValuationSubring K) (G : Set (w467740 K r)) → s ∈ M := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact M.zero_mem
    | add a c _ _ ha hc => exact M.add_mem ha hc
    | smul c a _ ha => exact M.smul_mem (c : K) ha
  have gen : ∀ s, s ∈ (fun e => u • up K e) '' {v | ν b v ≤ 1} ∪ {(u / y) • up K p, (w, u * θ * y)} → s ∈ M :=
    fun s hs => key s (hG ▸ Submodule.subset_span hs)
  have hE : ∀ e ∈ {v | ν b v ≤ 1}, up K e ∈ M := by
    intro e he
    have h1 := gen _ (Set.mem_union_left _ (Set.mem_image_of_mem _ he))
    have h2 := M.smul_mem u⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at h2
  obtain ⟨n, e, he, w041700⟩ := hS.w246212.1 b
  have w477261 : Submodule.span Ω {v | ν b v ≤ 1} = ⊤ := by
    rw [eq_top_iff, ← he]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    have hi := w041700 (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    show ν b (e i) ≤ 1
    rw [hi]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  exact w714538 _ hE w477261 w (mul_ne_zero (mul_ne_zero hu0 w965683) hy0)
    (gen _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)))

end w147634

theorem w818078 : w929955 := by
  intro k w111346 w733344 L Ω K _ _ _ _ _ t x hL hx A A' _hA r κ ν P G D w859874 w418122 hS
  exact ⟨w147634.v237384 k w733344 hL hx hS, fun ε hε => w147634.w120693 ε hε⟩
