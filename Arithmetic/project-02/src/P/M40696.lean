import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

namespace w887114

variable {K : Type} [Field K] [Algebra w687479 K] [w030724 w687479 K]

omit [w030724 w687479 K] in
theorem w706039 (n : ℤ) (D : v211053 w687479 K) : (n • D).v957260 = n * D.v957260 := by
  unfold v211053.v957260
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

omit [w030724 w687479 K] in
theorem w341456 (P : w877358 w687479 K) : P.v121985 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.w600707 0 = 0 := by
    unfold w877358.w600707
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [w877358.v121985, P.R.zero_mem, h0]

theorem w300063 (L : w325526) (P : w877358 w687479 K) : P.v121985 1 = 0 := by
  have := L.w633397 w687479 K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem w997219 (L : w325526) (P : w877358 w687479 K) (a : K) (ha : a ≠ 0) (i : ℕ) :
    P.v121985 (a ^ i) = i * P.v121985 a := by
  induction i with
  | zero => simp [w300063 L P]
  | succ i ih =>
    rw [pow_succ, L.w633397 w687479 K P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w287788 (L : w325526) (X : Frame w687479 K) (P : w877358 w687479 K) (z : K)
    (hz : P.v121985 z = 1) : X.D z ≠ 0 := by
  intro h0
  have hc : ∀ c : w687479, z ≠ algebraMap w687479 K c := by
    intro c hc
    by_cases h : c = 0
    · rw [hc, h, map_zero, w341456] at hz
      exact absurd hz (by norm_num)
    · rw [hc, L.w041664 w687479 K P c h] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D, hD⟩ := L.w348956 w687479 K z hc
  have h1 := L.w302471 w687479 K D X.D z hD
  rw [h0, zero_smul] at h1
  have h2 : X.D X.x = 0 := by rw [h1]; exact Derivation.zero_apply _
  exact one_ne_zero (X.hD.symm.trans h2)

theorem v467394 (L : w325526) (X Y : Frame w687479 K) (u : K) :
    Y.D u = Y.D X.x * X.D u := by
  have h := L.w302471 w687479 K X.D Y.D X.x X.hD
  rw [DFunLike.congr_fun h u, Derivation.smul_apply, smul_eq_mul]

theorem w340695 (L : w325526) (X Y : Frame w687479 K) : Y.D X.x ≠ 0 := by
  intro h0
  have h := v467394 L X Y Y.x
  rw [h0, zero_mul, Y.hD] at h
  exact one_ne_zero h

theorem w749008 (L : w325526) (X Y : Frame w687479 K) (P : w877358 w687479 K) :
    Y.K P = X.K P - P.v121985 (Y.D X.x) := by
  obtain ⟨z, hz⟩ := L.w477299 w687479 K P
  rw [L.w381394 w687479 K Y P z hz, L.w381394 w687479 K X P z hz, v467394 L X Y z,
    L.w633397 w687479 K P _ _ (w340695 L X Y) (w287788 L X P z hz)]
  ring

theorem w183966 (L : w325526) (X : Frame w687479 K) (w : ℤ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : w877358 w687479 K, φ = 0 ∨ -(w * X.K P) ≤ P.v121985 φ := by
  show φ ∈ w169090 w687479 (w • X.K + 0) ↔ _
  rw [L.w335429]
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, w877358.v494659]

theorem v027533 (L : w325526) (X : Frame w687479 K) (w i : ℕ) (φ : K) (h : φ ∈ X.R w 0) :
    φ ^ i ∈ X.R (w * i : ℕ) 0 := by
  rw [w183966 L] at h ⊢
  intro P
  rcases i.eq_zero_or_pos with rfl | hi
  · right
    simp [w300063 L P]
  by_cases hφ : φ = 0
  · left
    rw [hφ]
    exact zero_pow hi.ne'
  rcases h P with h0 | h1
  · exact absurd h0 hφ
  right
  rw [w997219 L P φ hφ]
  push_cast
  have hi' : (0 : ℤ) ≤ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hi']

theorem w788411 (L : w325526) (X Y : Frame w687479 K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0 := by
  rw [w183966 L, w183966 L]
  apply forall_congr'
  intro P
  have ht := w340695 L X Y
  by_cases hφ : φ = 0
  · simp [hφ]
  have h1 : φ * Y.D X.x ^ w ≠ 0 := mul_ne_zero hφ (pow_ne_zero _ ht)
  rw [L.w633397 w687479 K P _ _ hφ (pow_ne_zero _ ht), w997219 L P _ ht, w749008 L X Y P]
  simp only [hφ, h1, false_or]
  constructor <;> intro h <;> linarith

theorem w669992 (L : w325526) (X Y : Frame w687479 K) (w : ℕ) (A : Set K) (φ : K)
    (h : w483372 X A w φ) : w483372 Y A w (φ * Y.D X.x ^ w) := by
  obtain ⟨c, hc, u, rfl⟩ := h
  refine ⟨c, hc, u, ?_⟩
  rw [v467394 L X Y u]
  ring

theorem w303018 (L : w325526) (X Y : Frame w687479 K) (w r : ℕ) (e : Fin r → K)
    (h : Submodule.span w687479 (.range e) = X.R w 0) :
    Submodule.span w687479 (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0 := by
  have hr : Set.range (fun j => e j * Y.D X.x ^ w) =
      (LinearMap.mulRight w687479 (Y.D X.x ^ w)) '' Set.range e := by
    rw [← Set.range_comp]
    congr 1
  rw [hr, Submodule.span_image, h]
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (w788411 L X Y w φ).1 hφ
  · intro hψ
    have ht := pow_ne_zero w (w340695 L X Y)
    refine ⟨ψ / Y.D X.x ^ w, (w788411 L X Y w _).2 ?_, ?_⟩
    · rwa [div_mul_cancel₀ _ ht]
    · rw [LinearMap.mulRight_apply, div_mul_cancel₀ _ ht]

theorem w877941 (L : w325526) (X : Frame w687479 K) (g w : ℕ) (hg : w236986 w687479 K = g)
    (g2 : 2 ≤ g) (w187560 : 2 ≤ w) :
    finrank w687479 (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
      Submodule.span w687479 (.range e) = X.R w 0 → LinearIndependent w687479 e := by
  have hw : (2 : ℤ) ≤ w := by exact_mod_cast w187560
  have hg2 : (2 : ℤ) ≤ g := by exact_mod_cast g2
  have w795580 : ((w : ℤ) • X.K + 0).v957260 = w * (2 * (g : ℤ) - 2) := by
    rw [add_zero, w706039, L.w350606 w687479 K X, hg]
  have hlt : 2 * (w236986 w687479 K : ℤ) - 2 < ((w : ℤ) • X.K + 0).v957260 := by
    rw [w795580, hg]
    nlinarith
  have hfr := L.w556807 w687479 K _ hlt
  rw [w795580, hg] at hfr
  have hfin : finrank w687479 (X.R w 0) = dim g w := by
    have : (finrank w687479 (X.R w 0) : ℤ) = ((dim g w : ℕ) : ℤ) := by
      rw [show X.R (w : ℤ) 0 = w169090 w687479 ((w : ℤ) • X.K + 0) from rfl, hfr]
      simp only [dim]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * w by omega), Nat.cast_sub (show 1 ≤ g by omega)]
      ring
    exact_mod_cast this
  refine ⟨hfin, fun e he => ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, he, hfin]

end w887114

theorem w887114 : w777522 := by
  intro L K _ _ _ X
  refine ⟨fun g w hg g2 w187560 => w887114.w877941 L X g w hg g2 w187560,
    fun w i φ hφ => w887114.v027533 L X w i φ hφ, fun Y => ?_⟩
  exact ⟨w887114.w340695 L X Y, fun u => w887114.v467394 L X Y u,
    fun w => ⟨fun φ => w887114.w788411 L X Y w φ,
      fun A φ h => w887114.w669992 L X Y w A φ h,
      fun r e h => w887114.w303018 L X Y w r e h⟩⟩

end w439130.w893729.v010040
