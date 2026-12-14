import P.M77914
section

noncomputable section
namespace w403962.w560503
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem w186069 {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    v633096 (fun a => c a • u a) = (∏ a, c a) • v633096 u := by
  funext I
  simp only [v633096, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem w465432 {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    v633096 (fun b => ∑ a, P a b • u a) = P.det • v633096 u := by
  funext I
  simp only [v633096, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (w988794 n s I a)) =
      (Matrix.of fun a b => u b (w988794 n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem w016448 {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    w297561 (fun r => m r • L r) J = (∏ a, m (J a)) • w297561 L J :=
  w186069 (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem w879615 {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    w190604 (fun r => m r • L r) om = w190604 L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext w506945
  show (∀ J : Fin k → Fin R, w297561 (fun r => m r • L r) J ⬝ᵥ om = 0 →
      w297561 (fun r => m r • L r) J ⬝ᵥ w506945 = 0) ↔
    ∀ J : Fin k → Fin R, w297561 L J ⬝ᵥ om = 0 → w297561 L J ⬝ᵥ w506945 = 0
  simp only [w016448, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem w636119 {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : w190604 L (c • om) = w190604 L om := by
  ext w506945
  show (∀ J : Fin k → Fin R, w297561 L J ⬝ᵥ (c • om) = 0 → w297561 L J ⬝ᵥ w506945 = 0) ↔
    ∀ J : Fin k → Fin R, w297561 L J ⬝ᵥ om = 0 → w297561 L J ⬝ᵥ w506945 = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem w739053 {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : w190604 L (v633096 u) = Submodule.span K {v633096 u}) : w833705 L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have w382661 : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ w382661 (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : w291105 T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc w291105 T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have w557112 : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, w465432, w636119 L w557112.ne_zero, hE,
    Submodule.span_singleton_smul_eq w557112]

omit [NumberField K] in
theorem w721706 (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (w209229 x k hk)) = v347674 x k := by
  unfold v347674 w209229
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

omit [NumberField K] in
theorem w322987 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (v347674 x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← w721706 x hk, finrank_span_eq_card (b := w209229 x k hk) h, Fintype.card_fin]

omit [NumberField K] in
theorem w819590 (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : v347674 x k ≤ v347674 x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem w453424 (x : Fin n → Fin n → K) : v347674 x 0 = ⊥ := by
  simp [v347674]

theorem w601724 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : v347674 x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [v347674, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem w085267 (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    w209229 x k hk a ∈ v347674 x k := by
  rw [← w721706 x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem w907734 {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (w578897 : 1 ≤ k)
    (hE : w190604 L (v633096 (w209229 x k hk.le)) =
      Submodule.span K {v633096 (w209229 x k hk.le)}) : w833705 L (v347674 x k) := by
  have hfr := w322987 hli hk.le
  refine w739053 L hfr (w085267 x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem w867415 {n w450000 : ℕ} (lam : Fin n → ℝ) (w159769 : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (w135309 : 1 ≤ w450000) (w825617 : w450000 ≤ n) (w063005 : ∀ h : w450000 - 1 < n, lam ⟨w450000 - 1,
        h⟩ ≤ 1)
    {q : ℝ} (w190203 : 0 ≤ q)
    (hE : ∀ k (hk : k < n), w450000 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have w463900 : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (w063005 (by omega))
      simpa using Real.log_nonpos (w159769 _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < w450000
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (w063005 (by omega))
        have h2 := Real.log_nonpos (w159769 _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) w190203
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (w159769 _).ne' (w159769 _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have w401818 : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => w463900 j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [w401818 n]
  rw [h2] at h1
  linarith

theorem w350030 (c₃ w114470 w194220 w505693 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + w114470 + w505693 + 1) * ((w194220 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (w194220 : ℝ) + 1 + R * (n + w194220 + w505693) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((w114470 : ℝ) * ((w194220 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (w505693 + w194220 + 1) + (c₃ : ℝ) * ((w194220 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w181890 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have w201026 : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ w181890 (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ w114470 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ w194220 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ w505693 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w220781 : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have w262441 : M = ((c₃ : ℝ) + w114470 + w505693 + 1) * ((w194220 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + w114470 + w505693 + 1 → a * ((w194220 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((w194220 : ℝ) + 1) ≤ ((c₃ : ℝ) + w114470 + w505693 + 1) * ((w194220 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have w694113 : ((c₃ : ℝ) + w114470 + w505693 + 1) * ((w194220 : ℝ) + 1) ≤ M := by
      rw [w262441]
      exact le_mul_of_one_le_right (by positivity) w220781
    linarith
  have w646646 : ((c₃ : ℝ) + w505693 + 1) * ((w194220 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have w154388 : (w114470 : ℝ) * ((w194220 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have w931902 : 0 ≤ M := le_trans (by positivity) w646646
  have w669733 : (w194220 : ℝ) + 1 + R * (n + w194220 + w505693) ≤ M := by
    have e1 : 0 ≤ ((w194220 : ℝ) + 1) * ((w505693 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((w194220 : ℝ) + 1 + R * (n + w194220 + w505693)) := by
      ring_nf
      positivity
    have g1 : ((w505693 : ℝ) + 1) * ((w194220 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + w114470 + w505693 + 1) * ((w194220 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((w194220 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (w505693 : ℝ) + 1 ≤ (c₃ : ℝ) + w114470 + w505693 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have w731638 := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have w376869 : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg w931902 (by linarith)) w376869
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨w931902, w669733, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) w931902
    linarith
  · have e1 := mul_le_mul_of_nonneg_left w154388
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have w674330 : (n : ℝ) * (w505693 + w194220 + 1) + (c₃ : ℝ) * ((w194220 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + w505693 + 1) * ((w194220 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + w505693 + 1) * ((w194220 : ℝ) + 1)) -
          ((n : ℝ) * (w505693 + w194220 + 1) + (c₃ : ℝ) * ((w194220 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have w399631 := mul_le_mul_of_nonneg_left w646646 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have w514551 : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have w532452 := mul_le_mul_of_nonneg_right w514551 w931902
    have w771264 := mul_le_mul_of_nonneg_left (w674330.trans (w399631.trans w532452))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end w403962.w560503
