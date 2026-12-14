module

public import P.M41889
public import P.M17872
public import P.M91135
public import P.M47271
public import P.M43210
public import P.M91076
public import P.M38030
public import P.M96020
public import P.M71721
public import P.M32731
public import P.M91008
public import P.M72443
public import P.M12678

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w440283

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

open Classical in
theorem w618587 {p : ℕ} [Fact p.Prime] {W : w630197 p} (c : Core W) {k : ℕ} (ν : Fin k → ℤ)
    (x : OnePoint (ZMod p) → c.W'.M.F) (z : OnePoint (AlgebraicClosure (ZMod p)) → W.M.F)
    (hz : ∀ v, z (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      c.v133105 (x (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))))
    (s : ZMod p) :
    w926984 p (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p)))) z
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
    c.v133105 (v812354 p (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))) x (s : OnePoint (ZMod p))) := by
  classical
  have hr : ∀ u : ZMod p, v343061 (K := AlgebraicClosure (ZMod p)) p (u : OnePoint (ZMod p)) =
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := fun u => rfl
  have hri : ∀ i : ℤ, v343061 (K := AlgebraicClosure (ZMod p)) p ((i : ZMod p) : OnePoint (ZMod p)) =
      ((i : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) := by
    intro i
    rw [hr, map_intCast]
  unfold v812354
  show _ = w322504.w842033 c.φ (c.w553964 Unit) _
  rw [← w761758 (p := p) (φ := c.φ) (hφ := c.w553964 Unit), hr s]
  have hN : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))).map
      (v343061 (K := AlgebraicClosure (ZMod p)) p) =
      Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply w771558
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [hz i]
  have hinv : Function.invFun (v343061 (K := AlgebraicClosure (ZMod p)) p)
      (((ν i : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      (((ν i : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hri (ν i)]
    exact Function.leftInverse_invFun (v343061 (K := AlgebraicClosure (ZMod p)) p).injective _
  rw [hinv]
  rfl


theorem w882645 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
    {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
    {m : ℕ} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (w167635 : ∀ i μ, |(a i μ : ℝ) - b i μ| ≤ δ) (hsupp : ∀ i μ, a i μ ≠ b i μ → i < m ∧ μ ∈ Set.Icc A B) :
    dist (w255659 S n a E) (w255659 S n b E) ≤ δ * Real.sqrt (m * Real.log (B / A)) := by
  set L := Real.log (B / A) with hL
  have w262360 : 0 ≤ L := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hsq := Cone.w589569 S ha hb hE
  have w220495 : ∀ i ∈ Finset.range n, w357961.w560388.w629832 p (w883580.v036057 p (a i)) (w883580.v036057 p (b i)) ≤
      if i < m then δ ^ 2 * L else 0 := by
    intro i _
    split_ifs with w588651
    · exact w883580.w720855.w058817 hA hAB hδ (w167635 i) (fun μ w713276 => (hsupp i μ w713276).2)
    · have hab : a i = b i := by
        funext μ
        by_contra w713276
        exact w588651 (hsupp i μ w713276).1
      rw [hab]
      unfold w357961.w560388.w629832
      simp
  have hbound : Cone.w521941 p n a b ≤ m * (δ ^ 2 * L) := by
    unfold Cone.w521941
    refine (Finset.sum_le_sum w220495).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg δ) w262360)
    have hc : ((Finset.range n).filter fun i => i < m).card ≤ m := by
      calc ((Finset.range n).filter fun i => i < m).card ≤ (Finset.range m).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2
        _ = m := Finset.card_range m
    exact_mod_cast hc
  have hd : dist (w255659 S n a E) (w255659 S n b E) ≤ Real.sqrt (m * (δ ^ 2 * L)) := by
    rw [← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (hsq ▸ hbound)
  have he : Real.sqrt (m * (δ ^ 2 * L)) = δ * Real.sqrt (m * L) := by
    rw [show (m : ℝ) * (δ ^ 2 * L) = δ ^ 2 * (m * L) by ring, Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ]
  rw [he] at hd
  exact hd



theorem w650086 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 m a) (hmn : m ≤ n) : w849085 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (le_trans hmn hj)⟩

theorem w491507 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem w394064 {n k : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ i μ, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hd : ∀ m μ, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    w849085 n (a - Cone.w518974 k a c) ∧ w849085 n (c + Cone.w518974 k a c) ∧
      ∀ i μ, (c + Cone.w518974 k a c) i μ ≤ (a - Cone.w518974 k a c) i μ ∧
        (a - Cone.w518974 k a c) (i + 1) μ ≤ (c + Cone.w518974 k a c) i μ := by
  have h2 : ∀ i μ, c i μ + Cone.w518974 k a c i μ + Cone.w518974 k a c i μ ≤ a i μ := by
    intro i μ
    unfold Cone.w518974
    split_ifs with he
    · simp [he]
    · rcases hd i μ with h | ⟨h1, -⟩
      · exact absurd h he
      · rw [← NNReal.coe_le_coe]
        push_cast
        rcases le_or_gt μ 0 with hμ | hμ
        · rw [Real.toNNReal_of_nonpos hμ]; simp; exact_mod_cast (hac i μ).1
        · rw [Real.coe_toNNReal _ hμ.le]
          have : μ / k + μ / k = 2 * μ / k := by ring
          linarith
  have w249263 : ∀ i μ, c i μ + Cone.w518974 k a c i μ ≤ a i μ - Cone.w518974 k a c i μ := by
    intro i μ
    exact le_tsub_of_add_le_right (h2 i μ)
  have hmeas : ∀ m, Measurable (Cone.w518974 k a c m) := by
    intro m
    unfold Cone.w518974
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  obtain ⟨w672824, w674354⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (hmeas m), ⟨w672824, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (hmeas m), ⟨w672824, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun i μ => ⟨w249263 i μ, ?_⟩⟩
  · exact (tsub_le_self).trans (w674354 m μ)
  · show a (m + 1) μ - _ ≤ a m μ - _
    exact (tsub_le_self.trans (hac m μ).2).trans (le_add_right le_rfl |>.trans (w249263 m μ))
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    show a m μ - _ = 0
    rw [h0]; simp
  · exact (w249263 m μ).trans (tsub_le_self.trans (w674354 m μ))
  · show c (m + 1) μ + _ ≤ c m μ + _
    exact ((w249263 (m + 1) μ).trans (tsub_le_self.trans (hac m μ).2)).trans le_self_add
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    have h1 : c m μ = 0 := by rw [hc.2.2.2 m hm]; rfl
    show c m μ + Cone.w518974 k a c m μ = 0
    simp [Cone.w518974, h0, h1]
  · show a (i + 1) μ - _ ≤ c i μ + _
    exact (tsub_le_self.trans (hac i μ).2).trans le_self_add

theorem w764702 (ω : v052466) (ε : ℝ) (hε : 0 ≤ ε) (Q : Nat.Primes → Prop)
    (hQ : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Q P) : ω.w953472 ε Q := by
  classical
  unfold v052466.w953472
  rw [Finset.filter_false_of_mem fun P hP => not_not.2 (hQ P (ω.w899016 P hP))]
  simpa using hε

theorem w918122 {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} (Z : w131897 → Γ) :
    w080701.v050344 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [w903466.v720974]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [w903466.v720974]

end w920300.w440283
