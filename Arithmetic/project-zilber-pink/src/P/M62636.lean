import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.E.w590302
open Filter Topology IsUltrametricDist

variable {l : ℕ} [Fact l.Prime]
theorem w702372 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem w575353 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 w702372
theorem v385814 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
theorem w022064 : Tendsto (fun k : ℕ => ‖(l : ℚ_[l])‖ ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one w575353.le v385814
theorem w978236 : Tendsto (fun k : ℕ => (l : ℚ_[l]) ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one v385814
theorem v952861 (C : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ k : ℕ in atTop, ‖(l : ℚ_[l])‖ ^ k * C < ε := by
  have := (w022064 (l := l)).mul_const C
  rw [zero_mul] at this
  exact this.eventually (gt_mem_nhds h)

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸]
variable (l) in
def w599387 (G : Submonoid 𝔸) (X : 𝔸) : Prop :=
  ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∃ a, 1 + (l : ℚ_[l]) ^ k • a ∈ G ∧ ‖a - X‖ < ε
variable {G : Submonoid 𝔸} {X Y : 𝔸}

theorem w599387.v665726 : w599387 l G 0 := fun ε h => .of_forall fun k => ⟨0, by simpa using G.one_mem, by simpa using h⟩

theorem w599387.add (h : w599387 l G X) (h' : w599387 l G Y) : w599387 l G (X + Y) := fun ε e => by
  have w694113 : 0 < ε / 3 := by positivity
  filter_upwards [h _ w694113, h' _ w694113, v952861 (l := l) ((‖X‖ + ε / 3) * (‖Y‖ + ε / 3)) w694113] with k ⟨a, m, d⟩ ⟨b, m', d'⟩ s
  refine ⟨a + b + (l : ℚ_[l]) ^ k • (a * b), ?_, ?_⟩
  · convert G.mul_mem m m' using 1
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
    abel
  · have a1 : ‖a‖ ≤ ‖X‖ + ε / 3 := by have := norm_sub_norm_le a X; linarith
    have w747348 : ‖b‖ ≤ ‖Y‖ + ε / 3 := by have := norm_sub_norm_le b Y; linarith
    have c1 : ‖(l : ℚ_[l]) ^ k • (a * b)‖ < ε / 3 := by
      rw [norm_smul, norm_pow]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_mul_le a b).trans ?_) (by positivity)) s
      exact mul_le_mul a1 w747348 (norm_nonneg _) (by positivity)
    have e1 : a + b + (l : ℚ_[l]) ^ k • (a * b) - (X + Y) = (a - X) + (b - Y) + (l : ℚ_[l]) ^ k • (a * b) := by abel
    rw [e1]
    have := norm_add₃_le (a := a - X) (b := b - Y) (c := (l : ℚ_[l]) ^ k • (a * b))
    linarith

theorem w599387.v964276 (h : w599387 l G X) : w599387 l G ((l : ℚ_[l])⁻¹ • X) := fun ε e => by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h _ (mul_pos (w575353 (l := l)) e))
  refine eventually_atTop.2 ⟨N + 1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a, m, d⟩ := hN k (by omega)
  refine ⟨(l : ℚ_[l])⁻¹ • a, ?_, ?_⟩
  · rwa [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ w702372, mul_one]
  · rw [← smul_sub, norm_smul, norm_inv, inv_mul_lt_iff₀ w575353]
    exact d

theorem w599387.v417229 : IsClosed {X | w599387 l G X} := by
  refine isClosed_of_closure_subset fun X h ε e => ?_
  obtain ⟨Y, m, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
  filter_upwards [m _ (half_pos e)] with k ⟨a, m', d'⟩
  refine ⟨a, m', ?_⟩
  rw [dist_comm, dist_eq_norm] at d
  have := norm_add_le (a - Y) (Y - X)
  rw [sub_add_sub_cancel] at this
  linarith

theorem w599387.smul (h : w599387 l G X) (c : ℚ_[l]) : w599387 l G (c • X) := by
  have hz : ∀ z : ℤ_[l], w599387 l G ((z : ℚ_[l]) • X) := fun z => by
    refine PadicInt.denseRange_natCast.induction_on z
      (w599387.v417229.preimage (f := fun z : ℤ_[l] => (z : ℚ_[l]) • X) (continuous_subtype_val.smul continuous_const)) fun m => ?_
    rw [PadicInt.coe_natCast]
    induction m with
    | zero => simpa using w599387.v665726
    | succ m ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h
  obtain ⟨k, hk⟩ := (v952861 (l := l) ‖c‖ one_pos).exists
  have h1 : w599387 l G (((l : ℚ_[l]) ^ k * c) • X) := hz ⟨_, by rw [norm_mul, norm_pow]; exact hk.le⟩
  clear hk
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    refine ih ?_
    have := h1.v964276
    rwa [smul_smul, pow_succ', mul_assoc, inv_mul_cancel_left₀ w702372] at this

variable (l G) in
def v833398 : Submodule ℚ_[l] 𝔸 where
  carrier := {X | w599387 l G X}
  add_mem' := w599387.add
  zero_mem' := w599387.v665726
  smul_mem' c _ h := w599387.smul h c

theorem w599387.w716053 {a : ℕ → 𝔸} (m : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ G) (t : Tendsto a atTop (𝓝 X)) : w599387 l G X := fun ε e => by
  filter_upwards [Metric.tendsto_nhds.1 t ε e] with k d
  exact ⟨a k, m k, by rwa [dist_eq_norm] at d⟩

variable (G) in
def w488775 : Prop := ∀ g ∈ G, ‖g‖ ≤ 1 ∧ ∃ g' ∈ G, g * g' = 1 ∧ g' * g = 1

theorem w110838 {g : 𝔸} (h : ‖g‖ ≤ 1) (x : 𝔸) : ‖g * x‖ ≤ ‖x‖ := (norm_mul_le g x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem w962180 {g : 𝔸} (h : ‖g‖ ≤ 1) (x : 𝔸) : ‖x * g‖ ≤ ‖x‖ := (norm_mul_le x g).trans (mul_le_of_le_one_right (norm_nonneg _) h)

theorem w599387.conj (b : w488775 G) (h : w599387 l G X) {g g' : 𝔸} (m : g ∈ G) (m' : g' ∈ G) (e : g * g' = 1) : w599387 l G (g * X * g') :=
  fun ε he => by
  filter_upwards [h ε he] with k ⟨a, w845128, d⟩
  refine ⟨g * a * g', ?_, ?_⟩
  · convert G.mul_mem (G.mul_mem m w845128) m' using 1
    simp only [add_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, e]
  · rw [← sub_mul, ← mul_sub]
    exact ((w962180 (b _ m').1 _).trans (w110838 (b _ m).1 _)).trans_lt d

variable [IsUltrametricDist 𝔸]

theorem w919658 {x : 𝔸} (h : ‖x‖ ≤ 1) (m : ℕ) : ∃ c, ‖c‖ ≤ ‖x‖ ∧ (1 + x) ^ m = 1 + m • x + c * x := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨c, d, e⟩ := ih
    refine ⟨c + m • x + c * x, ?_, ?_⟩
    · refine (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le d ?_)) ((w962180 h c).trans d))
      exact IsUltrametricDist.norm_nsmul_le x m
    · rw [pow_succ, e]
      simp only [add_mul, mul_add, one_mul, mul_one, succ_nsmul]
      abel

theorem w338351 {w : 𝔸} (h : ‖w‖ < 1) (y : 𝔸) : ‖y‖ ≤ ‖y + w * y‖ := by
  have h1 := norm_add_le_max (y + w * y) (-(w * y))
  rw [add_neg_cancel_right, norm_neg] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · have h3 := h2.trans (norm_mul_le w y)
    have h4 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
    exact h4.trans (norm_nonneg _)

theorem w553964 [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ (a : ℕ → 𝔸) (X : 𝔸),
    (∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k) ∧ Tendsto a atTop (𝓝 X) ∧ ∀ b, X * b = 0 → (δ - 1) * b = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → 𝔸, ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k :=
    ⟨fun k => ((l : ℚ_[l]) ^ k)⁻¹ • (δ ^ l ^ k - 1), fun k => by rw [smul_inv_smul₀ (pow_ne_zero _ w702372), add_sub_cancel]⟩
  have p0 := w575353 (l := l)
  have p1 := v385814 (l := l)
  have w794211 : ∀ k : ℕ, ‖(l : ℚ_[l])‖ ^ k ≤ 1 := fun k => pow_le_one₀ p0.le p1.le
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  have st : ∀ k, ‖a k‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 → ∃ w, ‖w‖ ≤ ‖(l : ℚ_[l])‖ ^ (k + 1) ∧ a (k + 1) = a k + w * a k := fun k hk => by
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) := by
      rw [norm_smul, norm_pow, pow_add]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    obtain ⟨c, d, e⟩ := w919658 (n1.trans (w794211 _)) l
    refine ⟨(l : ℚ_[l])⁻¹ • c, ?_, ?_⟩
    · rw [norm_smul, norm_inv, inv_mul_le_iff₀ p0, ← pow_succ']
      exact d.trans n1
    · rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj] at e
      refine smul_right_injective 𝔸 (pow_ne_zero (k + 1) (w702372 (l := l))) ?_
      simp only
      rw [e, smul_add, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, ← pow_succ', smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ,
        mul_assoc, mul_inv_cancel₀ w702372, mul_one]
  have w236842 : ∀ k, ‖a k‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := fun k => by
    induction k with
    | zero => rwa [a0]
    | succ k ih =>
      obtain ⟨w, d, e⟩ := st k ih
      rw [e]
      exact (norm_add_le_max _ _).trans (max_le ih ((w110838 (d.trans (w794211 _)) _).trans ih))
  have w032096 : CauchySeq a := cauchySeq_of_le_geometric _ 1 p1 fun k => by
    obtain ⟨w, d, e⟩ := st k (w236842 k)
    rw [dist_comm, dist_eq_norm, e, add_sub_cancel_left, one_mul]
    exact (w962180 ((w236842 k).trans (w794211 _)) w).trans (d.trans (pow_le_pow_of_le_one p0.le p1.le (Nat.le_succ k)))
  obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete w032096
  refine ⟨a, X, ha, hX, fun b hb => ?_⟩
  have w097175 : ∀ k, ‖a 0 * b‖ ≤ ‖a k * b‖ := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      obtain ⟨w, d, e⟩ := st k (w236842 k)
      rw [e, add_mul, mul_assoc]
      exact ih.trans (w338351 (d.trans_lt (pow_lt_one₀ p0.le p1 (Nat.succ_ne_zero k))) _)
  have := ge_of_tendsto' (hX.mul_const b).norm w097175
  rwa [hb, norm_zero, norm_le_zero_iff, a0] at this

variable [ProperSpace 𝔸]

theorem w857491 (b : w488775 G) {g : 𝔸} (m : g ∈ G) {ε : ℝ} (e : 0 < ε) : ∃ j : ℕ, 0 < j ∧ ‖g ^ j - 1‖ < ε := by
  obtain ⟨X, -, φ, w097175, t⟩ := (isCompact_closedBall (0 : 𝔸) 1).tendsto_subseq (x := fun k : ℕ => g ^ k)
    fun k => mem_closedBall_zero_iff.2 (b _ (G.pow_mem m k)).1
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq ε e
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (w097175 (Nat.lt_succ_self N))
  have d := hN (N + 1) (Nat.le_succ N)
  obtain ⟨g', m', -, e'⟩ := (b _ (G.pow_mem m (φ N))).2
  refine ⟨j + 1, j.succ_pos, lt_of_le_of_lt ?_ d⟩
  have := w110838 (b _ m').1 (g ^ φ (N + 1) - g ^ φ N)
  rw [mul_sub, e', show φ (N + 1) = φ N + (j + 1) from hj, pow_add, ← mul_assoc, e', one_mul] at this
  rw [dist_eq_norm]
  simpa only [Function.comp, show φ (N + 1) = φ N + (j + 1) from hj, pow_add] using this

theorem w955998 (b : w488775 G) (A : Set 𝔸) (hA : ∀ g ∈ G, ∀ x ∈ A, g * x ∈ A)
    (hT : ∀ (X : 𝔸) (t : ℕ → ℚ_[l]) (a : ℕ → 𝔸), (∀ i, t i ≠ 0 ∧ 1 + t i • a i ∈ A) → Tendsto t atTop (𝓝 0) →
      Tendsto a atTop (𝓝 X) → w599387 l G X) :
    ∃ ε > 0, ∀ x ∈ A, ‖x - 1‖ ≤ ε → ∀ ε' > 0, ∃ g ∈ G, ‖g - x‖ < ε' := by
  have p0 := w575353 (l := l)
  have w456038 : ∀ᶠ k : ℕ in atTop, ∀ a, ‖a‖ ≤ 1 → 1 + (l : ℚ_[l]) ^ k • a ∈ A →
      ∃ a', 1 + (l : ℚ_[l]) ^ k • a' ∈ G ∧ ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ := by
    by_contra hn
    obtain ⟨φ, w145733, hφ⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
    push Not at hφ
    choose a a1 a2 a3 using hφ
    obtain ⟨X, -, ψ, w054205, t⟩ := (isCompact_closedBall (0 : 𝔸) 1).tendsto_subseq fun k => mem_closedBall_zero_iff.2 (a1 k)
    have tt := (w145733.comp w054205).tendsto_atTop
    have hX := hT X (fun i => (l : ℚ_[l]) ^ φ (ψ i)) (a ∘ ψ) (fun i => ⟨pow_ne_zero _ w702372, a2 _⟩) (w978236.comp tt) t
    obtain ⟨i, ⟨a', m, d⟩, d'⟩ := ((tt.eventually (hX _ p0)).and (Metric.tendsto_nhds.1 t _ p0)).exists
    rw [dist_comm, dist_eq_norm] at d'
    have := norm_add_le_max (a' - X) (X - a (ψ i))
    rw [sub_add_sub_cancel] at this
    exact absurd (a3 _ a' m) (not_lt.2 (this.trans (max_le d.le d'.le)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 w456038
  refine ⟨‖(l : ℚ_[l])‖ ^ N, by positivity, fun x hx d ε' e' => ?_⟩
  have w475049 : ∀ k, N ≤ k → ∃ g ∈ G, ‖g - x‖ ≤ ‖(l : ℚ_[l])‖ ^ k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨1, G.one_mem, by rwa [norm_sub_rev]⟩
    | succ k hk ih =>
      obtain ⟨g, m, dg⟩ := ih
      obtain ⟨n1, g', m', e1, e2⟩ := b g m
      have w445233 : 1 + (l : ℚ_[l]) ^ k • (((l : ℚ_[l]) ^ k)⁻¹ • (g' * x - 1)) = g' * x := by
        rw [smul_inv_smul₀ (pow_ne_zero _ w702372), add_sub_cancel]
      obtain ⟨a', w845128, w015032⟩ := hN k hk (((l : ℚ_[l]) ^ k)⁻¹ • (g' * x - 1)) (by
        rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity), mul_one, ← e2, ← mul_sub]
        exact (w110838 (b _ m').1 _).trans (by rwa [norm_sub_rev])) (by rw [w445233]; exact hA _ m' _ hx)
      refine ⟨_, G.mul_mem m w845128, ?_⟩
      have ex : g * (1 + (l : ℚ_[l]) ^ k • a') - x = g * ((l : ℚ_[l]) ^ k • (a' - ((l : ℚ_[l]) ^ k)⁻¹ • (g' * x - 1))) := by
        rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ w702372), mul_sub, mul_sub, ← mul_assoc, e1, mul_add, one_mul]
        abel
      rw [ex]
      refine (w110838 n1 _).trans ?_
      rw [norm_smul, norm_pow, pow_succ]
      exact mul_le_mul_of_nonneg_left w015032 (by positivity)
  obtain ⟨k, h1, h2⟩ := ((v952861 (l := l) 1 e').and (eventually_ge_atTop N)).exists
  obtain ⟨g, m, dg⟩ := w475049 k h2
  exact ⟨g, m, dg.trans_lt (by rwa [mul_one] at h1)⟩

end w581521.E.w590302

namespace w581521.E.w590302
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
section
open scoped Matrix.Norms.Elementwise
theorem w479395 (A B : Matrix (Fin n) (Fin n) ℚ_[l]) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.norm_le_iff (by positivity)).2 fun i j => by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A) (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _)
      (norm_nonneg _)
end
scoped instance v117088 : NormedRing (Matrix (Fin n) (Fin n) ℚ_[l]) :=
  { Matrix.normedAddCommGroup, Matrix.instRing with norm_mul_le := w479395 }
scoped instance n746359 : NormedAlgebra ℚ_[l] (Matrix (Fin n) (Fin n) ℚ_[l]) := { Matrix.normedSpace, Matrix.instAlgebra with }
scoped instance w535036 : IsUltrametricDist (Matrix (Fin n) (Fin n) ℚ_[l]) := inferInstanceAs (IsUltrametricDist (Fin n → Fin n → ℚ_[l]))
scoped instance w716020 : ProperSpace (Matrix (Fin n) (Fin n) ℚ_[l]) := inferInstanceAs (ProperSpace (Fin n → Fin n → ℚ_[l]))
theorem w968726 {A : Matrix (Fin n) (Fin n) ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : ‖A‖ ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := Matrix.norm_le_iff h
theorem w015743 {A : Matrix (Fin n) (Fin n) ℚ_[l]} {r : ℝ} (h : 0 < r) : ‖A‖ < r ↔ ∀ i j, ‖A i j‖ < r := Matrix.norm_lt_iff h
end w581521.E.w590302
