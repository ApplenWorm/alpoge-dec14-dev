import P.M46662
section

noncomputable section
namespace w403962.w560503.w839857
open w439130 w439130.v447140.v804606
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem w126694 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ w467041 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem w980710 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ w369295 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem w302848 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ w467041 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem w634876 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ w369295 v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem w674196 {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => w369295 v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v w573381
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply w573381
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (w634876 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem w038942 (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem w541291 (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem w227937 (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    w369295 v x ≤ 1 :=
  Real.iSup_le (fun i => w038942 v (hx i)) zero_le_one

theorem w648759 {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem w306649 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, w369295 v x) = ∏ v ∈ F, w369295 v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := w674196 hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v w573381 => by simp [w573381], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v w573381 => by simp [w573381]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v w573381 => by simp [w573381]

open Classical in
theorem w326643 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * w467041 w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ w369295 v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, w467041 w x ^ w.mult) * ∏ v ∈ B, w369295 v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * w126728 x) := by
  classical
  obtain ⟨F, w842139, w298432, w644548⟩ := w306649 hx hy B
  have hP := prod_abs_eq_one hy
  rw [w298432, ← Finset.prod_sdiff w842139, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : w126728 x = ((∏ w ∈ Finset.univ \ A, w467041 w x ^ w.mult) * ∏ w ∈ A, w467041 w x ^ w.mult) *
      ((∏ v ∈ F \ B, w369295 v x) * ∏ v ∈ B, w369295 v x) := by
    rw [w126728, w644548, Finset.prod_sdiff w842139, Finset.prod_sdiff (Finset.subset_univ A)]
  have w158765 : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, w467041 w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, w369295 v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, w467041 w x ^ w.mult) * ∏ v ∈ B, w369295 v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (w126694 w x) _)
      (Finset.prod_nonneg fun v _ => w980710 v x)
  have w350689 : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w
      y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have w009678 : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, w467041 w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (w126694 w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, w467041 w x ^ w.mult) *
        ∏ v ∈ F \ B, w369295 v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, w467041 w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, w369295 v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right w158765 w350689) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg w009678 hX2) w350689)
      _ = _ := by ring
  calc (∏ w ∈ A, w467041 w x ^ w.mult) * ∏ v ∈ B, w369295 v x
      = ((∏ w ∈ A, w467041 w x ^ w.mult) * ∏ v ∈ B, w369295 v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, w467041 w x ^ w.mult) * ∏ v ∈ B, w369295 v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, w467041 w x ^ w.mult) *
            ∏ v ∈ F \ B, w369295 v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem w412936 (w : InfinitePlace K) : w467041 w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [w467041]

theorem w656500 (v : FinitePlace K) : w369295 v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [w369295]

theorem w230841 : w126728 (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [w126728, w412936, w656500]

open Classical in
theorem w972147 {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := w326643 (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero
      (congrFun h 0)) hz hc
    (fun w => by rw [w412936, mul_one]; exact hinf w)
    (fun v => by rw [w656500]; exact w038942 v hzi) A B
  simpa [w412936, w656500, w230841] using h

theorem w679283 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    w126728 x ≤ (∏ w, w467041 w x ^ w.mult) * ∏ v ∈ B, w369295 v x := by
  classical
  obtain ⟨F, w842139, -, w644548⟩ := w306649 hx one_ne_zero B
  rw [w126728, w644548, ← Finset.prod_sdiff w842139]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (w126694 w x) _)
  calc (∏ v ∈ F \ B, w369295 v x) * ∏ v ∈ B, w369295 v x ≤ 1 * ∏ v ∈ B, w369295 v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => w980710 v x)
          fun v _ => w227937 v hxi) (Finset.prod_nonneg fun v _ => w980710 v x)
    _ = _ := one_mul _


omit [NumberField K] in
theorem w059925 {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (w573381 : w474340 v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : v633096 (w209229 x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, w297561 L J ⬝ᵥ v633096 (w209229 x k hk) = 0 →
      w297561 L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      w297561 L (fun a => f (w988794 n k J a)) ⬝ᵥ v633096 (w209229 x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((w976337 k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (w297561 L (fun a => f (w988794 n k J a)) ⬝ᵥ v633096 (w209229 x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (w988794 n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with w332491
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with w836095
  set ω := v633096 (w209229 x k hk) with w151379
  set Y := ⨆ l, v (y l) with w850221
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have w315501 : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [w332491, w836095, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, w297561 L (fun a => f (w988794 n k J a)) ⬝ᵥ ω = (w976337 k B *ᵥ ω) J :=
    fun J => (w463548 L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (w988794 n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have w487440 : ∀ J : Fin (n.choose k), 0 < ∏ b, β (w988794 n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have w713276 : (Finset.univ.filter fun J : Fin (n.choose k) => (w976337 k B *ᵥ ω) J ≠
      0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (w452042 hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, w159613⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (w988794 n k J b)) w713276
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ w159613
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((w976337 k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [w463548, dotProduct]
    have h := w573381 (Fin (n.choose k))
      (fun I' => w297561 L (fun a => f (w988794 n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (w315501 I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := w085047 w573381
          (Matrix.of fun a b => L (f (w988794 n k J b)) (w988794 n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [w297561, v633096] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have w076856 : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set w744651 := (κ k.factorial * E ^ k * ((∏ a, β (w988794 n k I a))⁻¹ * (∏ b, α (w988794 n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with w404670
  have w348468 : 0 ≤ w744651 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg w076856 _))
      (mul_nonneg (inv_nonneg.mpr (w487440 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have w220495 : ∀ J, v (w976337 k (adjugate (B * X)) I J * (w976337 k B *ᵥ y) J) ≤ w744651 := by
    intro J
    by_cases w513829 : (w976337 k B *ᵥ ω) J = 0
    · have h0 : (w976337 k B *ᵥ y) J = 0 := by
        rw [w463548]
        exact hy _ (by rw [hθ]; exact w513829)
      rw [h0, mul_zero, map_zero]
      exact w348468
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg w076856 _))
          (mul_nonneg (inv_nonneg.mpr (w487440 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (w358899 w573381 hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (w487440 I).le)) (mul_nonneg (hκ _) (pow_nonneg w076856 _))
      exact inv_anti₀ (hPα J₀) (w159613 J w513829)
  have hδ : B.det ^ k * (w976337 k (adjugate X) *ᵥ y) I =
      ∑ J, w976337 k (adjugate (B * X)) I J * (w976337 k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (w390672 k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (w976337 k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * w744651 := by
    rw [hδ]
    simpa [Fintype.card_fin] using w573381 (Fin (n.choose k)) _ w744651 w348468 w220495
  have w511358 : v ((w976337 k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (w988794 n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [w151379, ← (w223864 K n k B B).2.2 (w209229 x k hk)]
    exact w085047 w573381 _ (fun a => α (w988794 n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [w209229] using hG _ _)
  have w576806 := (hPα J₀).ne'
  have w800312 := (w487440 I).ne'
  calc v B.det ^ k * v ((w976337 k (adjugate X) *ᵥ y) I) *
        v (w297561 L (fun a => f (w988794 n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (w976337 k (adjugate X) *ᵥ y) I) * v ((w976337 k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * w744651) *
        (κ k.factorial * ((∏ a, α (w988794 n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum w511358 (v.nonneg _) (mul_nonneg (hκ _) w348468)
    _ = _ := by
        rw [w404670, hE]
        field_simp
        ring

end w403962.w560503.w839857
