import P.M26430

noncomputable section

namespace w439130.w902588.w478696

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem w455492 (b : Valuation Ω ℝ≥0) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω) :
    b M.det ≤ ∏ i, Finset.univ.sup fun j => b (M i j) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Valuation.map_sum_le b fun σ _ => ?_
  have hs : b (Equiv.Perm.sign σ • ∏ i, M.transpose (σ i) i) = b (∏ i, M.transpose (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rw [one_smul]
    · rw [Units.neg_smul, one_smul, Valuation.map_neg]
  rw [hs, map_prod]
  exact Finset.prod_le_prod fun i _ =>
    Finset.le_sup (f := fun j => b (M i j)) (Finset.mem_univ (σ i))

theorem w552734 {m n : ℕ} (G : Matrix (Fin m) (Fin n) Ω)
    (hG : ∀ v : Fin m → Ω, (∀ k, ∑ i, v i * G i k = 0) → v = 0) :
    ∃ S : Fin m → Fin n, (G.submatrix id S).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, w477261, hli⟩ :=
    exists_linearIndependent' Ω (fun k i => G i k : Fin n → Fin m → Ω)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have w307406 : ∀ v : Fin m → Ω, (∀ j, ∑ i, v i * G i (a j) = 0) → v = 0 := by
    intro v w573381
    refine hG v fun k => ?_
    let φ : (Fin m → Ω) →ₗ[Ω] Ω := ∑ i, v i • LinearMap.proj i
    have hφ : ∀ c, φ c = ∑ i, v i * c i := fun c => by simp [φ]
    have hle : Submodule.span Ω (Set.range ((fun k i => G i k : Fin n → Fin m → Ω) ∘ a)) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, Function.comp_apply]
      exact w573381 j
    have hk : (fun i => G i k) ∈
        Submodule.span Ω (Set.range ((fun k i => G i k : Fin n → Fin m → Ω) ∘ a)) := by
      rw [w477261]; exact Submodule.subset_span ⟨k, rfl⟩
    have := hle hk
    rwa [LinearMap.mem_ker, hφ] at this
  have hrows : LinearIndependent Ω (fun i (j : κ) => G i (a j)) := by
    rw [Fintype.linearIndependent_iff]
    intro v w573381 i
    refine congrFun (w307406 v fun j => ?_) i
    have := congrFun w573381 j
    simpa [Finset.sum_apply] using this
  have h1 := hrows.fintype_card_le_finrank
  have h2 := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h1 h2
  let σ : Fin m ≃ κ := (Fintype.equivFinOfCardEq (le_antisymm h2 h1)).symm
  refine ⟨a ∘ σ, fun hd => ?_⟩
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  refine w961853 (w307406 v fun j => ?_)
  have := congrFun w573381 (σ.symm j)
  simpa [Matrix.vecMul, dotProduct] using this

theorem w521872 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V)
    (he : LinearIndependent Ω e) (hL : v885827 b ν (Submodule.span Ω (Set.range e))) :
    ∃ M : ℝ≥0, ∀ a : Fin n → Ω,
      Finset.univ.sup (fun k => b (a k)) ≤ M * ν (∑ k, a k • e k) := by
  obtain ⟨s, d, hd, w041700⟩ := hL
  have hP : ∀ i, ∃ P : Fin n → Ω, ∑ k, P k • e k = d i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).mp
      (by rw [← hd]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hP
  refine ⟨Finset.univ.sup fun w919495 : Fin s × Fin n => b (P w919495.1 w919495.2), fun a => ?_⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin s → Ω, ∑ i, a' i • d i = ∑ k, a k • e k :=
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (by
      rw [hd]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hsum : ∑ i, a' i • d i = ∑ k, (∑ i, a' i * P i k) • e k := by
    simp_rw [← hP, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have w721131 : ∀ k, a k = ∑ i, a' i * P i k := by
    have := Fintype.linearIndependent_iff.mp he (fun k => a k - ∑ i, a' i * P i k) (by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hsum, ha', sub_self])
    exact fun k => sub_eq_zero.mp (this k)
  rw [← ha', w041700 a']
  refine Finset.sup_le fun k _ => ?_
  rw [w721131 k]
  refine Valuation.map_sum_le b fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (Finset.le_sup (f := fun w919495 : Fin s × Fin n => b (P w919495.1 w919495.2))
    (Finset.mem_univ (i, k))) (Finset.le_sup (f := fun i => b (a' i)) (Finset.mem_univ i))
    zero_le zero_le

def w882608 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V) : ℝ≥0 :=
  max 1 (⨆ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k))

theorem w656219 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V) (M : ℝ≥0)
    (hM : ∀ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) ≤ M * ν (∑ k, a k • e k))
    (a : Fin n → Ω) :
    Finset.univ.sup (fun k => b (a k)) ≤ w882608 b ν e * ν (∑ k, a k • e k) := by
  have hbdd : BddAbove (Set.range fun a : Fin n → Ω =>
      Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨a, rfl⟩
    by_cases h0 : ν (∑ k, a k • e k) = 0
    · simp [h0]
    · exact (div_le_iff₀ (pos_iff_ne_zero.mpr h0)).mpr (hM a)
  by_cases h0 : ν (∑ k, a k • e k) = 0
  · have := hM a
    rw [h0, mul_zero] at this
    rw [h0, mul_zero]
    exact this
  · calc Finset.univ.sup (fun k => b (a k))
        = Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k) * ν (∑ k, a k • e k) :=
          (div_mul_cancel₀ _ h0).symm
      _ ≤ w882608 b ν e * ν (∑ k, a k • e k) := by
        gcongr
        exact le_max_of_le_right (le_ciSup hbdd a)

theorem w771703 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {n : ℕ} {e : Fin n → V}
    (w041700 : w430315 b ν e) : w882608 b ν e = 1 := by
  refine max_eq_left (ciSup_le fun a => ?_)
  rw [w041700 a]
  exact div_self_le_one _

theorem w289563 (b b' : Valuation Ω ℝ≥0) (ν ν' : V → ℝ≥0) {n : ℕ} (e : Fin n → V)
    (γ : Ω ≃ Ω) (hb : ∀ x, b' x = b (γ x))
    (hν : ∀ a : Fin n → Ω, ν' (∑ k, a k • e k) = ν (∑ k, γ (a k) • e k)) :
    w882608 b' ν' e = w882608 b ν e := by
  unfold w882608
  congr 1
  have hs : Function.Surjective fun a : Fin n → Ω => fun k => γ (a k) :=
    fun c => ⟨fun k => γ.symm (c k), by simp⟩
  simp_rw [hb, hν]
  unfold iSup
  conv_rhs => rw [← hs.range_comp]
  rfl

theorem w274661 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {m n : ℕ} (e : Fin n → V)
    (f : Fin m → V) (G : Matrix (Fin m) (Fin n) Ω) (hf : ∀ i, f i = ∑ k, G i k • e k)
    (S : Fin m → Fin n) (K : ℝ≥0) (hK0 : 0 < K)
    (hK : ∀ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) ≤ K * ν (∑ k, a k • e k)) :
    b (G.submatrix id S).det ≤ K ^ m * w907786 Ω ν f := by
  rw [← div_le_iff₀' (pow_pos hK0 m)]
  refine le_ciInf fun g => ?_
  rw [div_le_iff₀' (pow_pos hK0 m)]
  have hu : ∀ i, ∑ j, g.1 i j • f j = ∑ k, (g.1 * G) i k • e k := by
    intro i
    simp_rw [hf, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  have w557112 : (G.submatrix id S).det = ((g.1 * G).submatrix id S).det := by
    have : (g.1 * G).submatrix id S = g.1 * G.submatrix id S := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, Matrix.det_mul, g.2, one_mul]
  rw [w557112]
  refine (w455492 b _).trans ?_
  calc ∏ i, Finset.univ.sup (fun j => b (((g.1 * G).submatrix id S) i j))
      ≤ ∏ i, K * ν (∑ j, g.1 i j • f j) := Finset.prod_le_prod fun i _ => by
        rw [hu i]
        exact (Finset.sup_le fun j _ => Finset.le_sup (f := fun k => b ((g.1 * G) i k))
          (Finset.mem_univ (S j))).trans (hK fun k => (g.1 * G) i k)
    _ = K ^ m * ∏ i, ν (∑ j, g.1 i j • f j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem w693358 {x v K : ℝ≥0} {m n : ℕ} (hx : 0 < x) (hK : 1 ≤ K) (hmn : m ≤ n)
    (h : x ≤ K ^ m * v) : w553964 v ≤ w553964 x + n * Real.log K := by
  have hK0 : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have w573381 : (0 : ℝ) < v := by
    rcases (zero_le : 0 ≤ v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h
      exact absurd h (not_le.mpr hx)
    · exact_mod_cast h0
  have h1 : Real.log x ≤ m * Real.log K + Real.log v := by
    have := Real.log_le_log (by exact_mod_cast hx)
      (show (x : ℝ) ≤ (K : ℝ) ^ m * v by exact_mod_cast h)
    rwa [Real.log_mul (pow_pos hK0 m).ne' w573381.ne', Real.log_pow] at this
  have h2 : (m : ℝ) * Real.log K ≤ n * Real.log K :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Real.log_nonneg (by exact_mod_cast hK))
  unfold w553964
  linarith

theorem w985871 (U : Submodule Ω V) [Module.Finite Ω U] :
    Submodule.span Ω (Set.range fun k => (Module.finBasis Ω U k : V)) = U := by
  have : (Set.range fun k => (Module.finBasis Ω U k : V)) =
      U.subtype '' Set.range (Module.finBasis Ω U) := by
    rw [← Set.range_comp]; rfl
  rw [this, ← Submodule.map_span, (Module.finBasis Ω U).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem w161831 (U : Submodule Ω V) [Module.Finite Ω U] :
    LinearIndependent Ω fun k => (Module.finBasis Ω U k : V) :=
  (Module.finBasis Ω U).linearIndependent.map' U.subtype U.ker_subtype

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem w132437 (hM : w476863 L t) {φ ψ : w267866 L t → ℝ} (hφ : v114827 φ) (hψ : v114827 ψ)
    (h : ∀ b, φ b ≤ ψ b) : v463997 φ ≤ v463997 ψ := by
  have hd : v114827 fun b => ψ b - φ b := hM.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have heq : ψ = φ + fun b => ψ b - φ b := by funext b; simp
  rw [heq, hM.w327158.add _ _ hφ hd]
  have := hM.w327158.nonneg _ hd (fun b => sub_nonneg.mpr (h b))
  linarith

end w478696

open Module w478696
open scoped NNReal

theorem w177197 : w913891 := by
  intro w865784 hM hSub hB w874637 L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W hW
  have hML : w476863 L t := hM L Ω t hb
  rcases isEmpty_or_nonempty (w267866 L t) with hE | w713276
  · refine ⟨0, fun W' _ => ?_⟩
    have h0 : ∀ U : Submodule Ω V, w180682 ν U = 0 := by
      intro U
      have hp := hML.product 1 one_ne_zero
      unfold w180682
      rw [← hp.2]
      congr 1
      funext b
      exact isEmptyElim b
    simp [h0]
  obtain ⟨w277002⟩ := w713276
  obtain ⟨s, d, hd, -⟩ := hW.1 w277002
  have w833597 : FiniteDimensional Ω W := hd ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range d)
  let B := Module.finBasis Ω W
  let e : Fin (finrank Ω W) → V := fun k => (B k : V)
  have w179694 : Submodule.span Ω (Set.range e) = W := w985871 W
  have w091581 : LinearIndependent Ω e := w161831 W
  obtain ⟨-, -, ⟨N, w775088⟩, w041700⟩ :=
    hB L Ω t hb V V V ν (finrank Ω W) e (by rw [w179694]; exact hW) w091581
  let θ : w267866 L t → ℝ := fun b => (finrank Ω W : ℝ) * Real.log (w882608 b.1 (ν b) e)
  have hθ : v114827 θ := by
    refine ⟨⟨N, fun b b' hbb' => ?_⟩, ?_⟩
    · obtain ⟨γ, hγ⟩ := hML.conj N b b' hbb'
      simp only [θ]
      rw [w289563 b.1 b'.1 (ν b) (ν b') e γ.toEquiv hγ (w775088 γ b b' hγ)]
    · obtain ⟨a, ha, w264725⟩ := w041700
      exact ⟨a, ha, fun b hb1 => by simp [θ, w771703 (w264725 b hb1)]⟩
  have hbound : ∀ W' ≤ W, w180682 ν W' ≤ v463997 θ := by
    intro W' hW'
    have w960931 : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
    have hmn : finrank Ω W' ≤ finrank Ω W := Submodule.finrank_mono hW'
    let B' := Module.finBasis Ω W'
    let f : Fin (finrank Ω W') → V := fun i => (B' i : V)
    have w090064 : Submodule.span Ω (Set.range f) = W' := w985871 W'
    have w418219 : LinearIndependent Ω f := w161831 W'
    have w482377 : w092911 ν W' := hSub L Ω t hb V V V ν W W' hW hW'
    obtain ⟨w679263, w047192, -, -⟩ :=
      hB L Ω t hb V V V ν (finrank Ω W') f (by rw [w090064]; exact w482377) w418219
    rw [w090064] at w047192
    have w784762 : ∀ i, f i ∈ W := fun i => hW' (B' i).2
    let G : Matrix (Fin (finrank Ω W')) (Fin (finrank Ω W)) Ω := fun i k => B.repr ⟨f i, w784762 i⟩ k
    have hG : ∀ i, f i = ∑ k, G i k • e k := by
      intro i
      have := congrArg Subtype.val (B.sum_repr ⟨f i, w784762 i⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have w688041 : ∀ v : Fin (finrank Ω W') → Ω, (∀ k, ∑ i, v i * G i k = 0) → v = 0 := by
      intro v w573381
      have h0 : ∑ i, v i • f i = 0 := by
        simp_rw [hG, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, w573381, zero_smul, Finset.sum_const_zero]
      funext i
      exact Fintype.linearIndependent_iff.mp w418219 v h0 i
    obtain ⟨S, hS⟩ := w552734 G w688041
    have hp := hML.product _ hS
    have w167635 : ∀ b : w267866 L t, w553964 (w907786 Ω (ν b) f) ≤ w553964 (b.1 (G.submatrix id S).det) + θ b := by
      intro b
      obtain ⟨M, hM⟩ := w521872 b.1 (ν b) e w091581 (by rw [w179694]; exact hW.1 b)
      have hK1 : 1 ≤ w882608 b.1 (ν b) e := le_max_left _ _
      exact w693358 (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hS)) hK1 hmn
        (w274661 b.1 (ν b) e f G hG S _ (zero_lt_one.trans_le hK1)
          (w656219 b.1 (ν b) e M hM))
    have hsum : v114827 fun b => w553964 (b.1 (G.submatrix id S).det) + θ b :=
      hML.map₂ (fun x y => x + y) _ _ (by simp) hp.1 hθ
    calc w180682 ν W' = v463997 fun b => w553964 (w907786 Ω (ν b) f) := w047192
      _ ≤ v463997 fun b => w553964 (b.1 (G.submatrix id S).det) + θ b := w132437 hML w679263 hsum w167635
      _ = v463997 θ := by
        rw [show (fun b => w553964 (b.1 (G.submatrix id S).det) + θ b) =
          (fun b => w553964 (b.1 (G.submatrix id S).det)) + θ from rfl,
          hML.w327158.add _ _ hp.1 hθ, hp.2, zero_add]
  refine ⟨max 0 (v463997 θ - w180682 ν W), fun W' hW' => ?_⟩
  have w960931 : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
  rcases eq_or_lt_of_le (Submodule.finrank_mono hW') with h | h
  · have : W' = W := Submodule.eq_of_le_of_finrank_eq hW' h
    subst this
    simp
  · have h1 : (1 : ℝ) ≤ (finrank Ω W : ℝ) - finrank Ω W' := by
      have : ((finrank Ω W' + 1 : ℕ) : ℝ) ≤ (finrank Ω W : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith
    have h2 := hbound W' hW'
    have ha : 0 ≤ max 0 (v463997 θ - w180682 ν W) := le_max_left _ _
    have w158765 : v463997 θ - w180682 ν W ≤ max 0 (v463997 θ - w180682 ν W) := le_max_right _ _
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h1)]

end w439130.w902588
