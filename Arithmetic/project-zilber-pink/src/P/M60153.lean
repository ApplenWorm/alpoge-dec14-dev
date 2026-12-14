import P.M35780
import P.M90223
import P.M73067
import P.M39948
import P.M25579

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w813371
open Filter Topology Matrix
section
open Metric Polynomial

section
variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem v807956 [CompleteSpace Z] [CompleteSpace V] {f : Z × V → V} {f' : Z × V →L[ℝ] V} {x₀ : V} (hf : HasStrictFDerivAt f f' (0, x₀))
    (w085608 : f (0, x₀) = x₀) (P : V →L[ℝ] V) (w020667 : ∀ t, ∃ z k, f' (z, 0) + P k = t) {X : Set V}
    (inj : ∀ᶠ p : V × V in 𝓝 (x₀, x₀), p.1 ∈ X → p.2 ∈ X → ∀ k, p.1 + P k = p.2 → p.1 = p.2)
    {g : Z → Prop} (hg : ∀ᶠ z in 𝓝 0, g z) (mem : ∀ z, g z → ∀ x ∈ X, f (z, x) ∈ X) :
    ∀ᶠ p : ℝ × V in 𝓝 (0, x₀), p.2 ∈ X → ∀ y ∈ X, ‖y - p.2‖ ≤ p.1 →
      ∃ z, ∀ z', ‖z' - z‖ ≤ p.1 → g z' ∧ p.1 * ‖y - f (z', p.2)‖ ≤ ‖z' - z‖ := by
  obtain ⟨K, s, hs, w994276⟩ := hf.exists_lipschitzOnWith
  obtain ⟨η, w512593, hη⟩ := Metric.eventually_nhds_iff.1 ((show ∀ᶠ p in 𝓝 ((0 : Z), x₀), p ∈ s from hs).and
    ((continuousAt_fst (p := ((0 : Z), x₀))).eventually hg))
  have d1 : HasStrictFDerivAt (fun p : (Z × V) × V => f p.1) (f'.comp (.fst ℝ _ _)) ((0, x₀), 0) :=
    HasStrictFDerivAt.comp (g := f) (f := Prod.fst) (((0 : Z), x₀), (0 : V)) hf hasStrictFDerivAt_fst
  have d2 := d1.fun_add (P.comp (.snd ℝ (Z × V) V)).hasStrictFDerivAt
  have d := d2.prodMk ((ContinuousLinearMap.snd ℝ Z V).comp (.fst ℝ (Z × V) V)).hasStrictFDerivAt
  have m := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun t => by
    obtain ⟨z, k, e⟩ := w020667 (t.1 - f' (0, t.2))
    refine ⟨((z, t.2), k), Prod.ext ?_ rfl⟩
    change f' (z, t.2) + P k = t.1
    rw [← eq_sub_iff_add_eq.1 e, add_right_comm, ← map_add, Prod.mk_add_mk, add_zero, zero_add])
  have c := (d1.prodMk d2).continuousAt.tendsto
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, add_zero, w085608] at m c
  have k : ∀ᶠ q : V × V in 𝓝 (x₀, x₀), q.2 ∈ X → q.1 ∈ X → ∃ z, dist (z, q.2) (0, x₀) < η / 2 ∧ f (z, q.2) = q.1 := by
    rw [← m, eventually_map]
    filter_upwards [c.eventually inj, (continuousAt_fst (p := (((0 : Z), x₀), (0 : V)))).eventually (ball_mem_nhds _ (half_pos w512593))]
      with p u v a b
    exact ⟨p.1.1, v, u (mem _ (hη (v.trans (half_lt_self w512593))).2 _ a) b _ rfl⟩
  obtain ⟨ρ, w873201, hρ⟩ := Metric.eventually_nhds_iff.1 k
  have K0 : (0 : ℝ) < K + 1 := by positivity
  filter_upwards [ball_mem_nhds _ (lt_min (half_pos w873201) (lt_min (half_pos w512593) (inv_pos.2 K0)))] with p u a y b e
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, lt_min_iff, lt_min_iff, lt_min_iff] at u
  have l := le_abs_self p.1
  obtain ⟨z, v, w⟩ := hρ (y := (y, p.2)) (max_lt ((dist_triangle _ p.2 _).trans_lt (by
    rw [dist_eq_norm y]; linarith [u.1.1, u.2.1])) (u.2.1.trans (half_lt_self w873201))) a b
  refine ⟨z, fun z' r => ?_⟩
  have t : dist (z', p.2) (z, p.2) = ‖z' - z‖ := by rw [dist_prod_same_right, dist_eq_norm]
  have o := hη (y := (z', p.2)) ((dist_triangle _ (z, p.2) _).trans_lt (by rw [t]; linarith [u.1.2.1]))
  have i := w994276.dist_le_mul _ o.1 _ (hη (v.trans (half_lt_self w512593))).1
  have p0 := (norm_nonneg _).trans r
  have p1 : p.1 * (K + 1) ≤ 1 := (le_div_iff₀ K0).1 (by rw [one_div]; exact l.trans u.1.2.2.le)
  rw [t, w, dist_comm, dist_eq_norm] at i
  exact ⟨o.2, (mul_le_mul_of_nonneg_left i p0).trans (by nlinarith [norm_nonneg (z' - z)])⟩

theorem w069397 [FiniteDimensional ℝ V] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] (a : V →ₗ[ℝ] 𝔄) {x : V} (h : a x ^ 3 = -a x) :
    ∀ᶠ p : V × V in 𝓝 (x, x), a p.1 ^ 3 = -a p.1 → a p.2 ^ 3 = -a p.2 → a x * (a p.1 - a p.2) = (a p.1 - a p.2) * a x → a p.1 = a p.2 := by
  have c := a.continuous_of_finiteDimensional
  have k : Continuous fun p : V × V => ‖2 + 3 * a x ^ 2‖ *
    (‖a x ^ 2 - a p.1 ^ 2‖ + ‖a x - a p.1‖ * ‖a x‖ + ‖a p.1‖ * ‖a x - a p.2‖ + ‖a x ^ 2 - a p.2 ^ 2‖) := by fun_prop
  filter_upwards [(k.tendsto (x, x)).eventually (gt_mem_nhds (a := 2) (by simp))] with p
  generalize a x = C at *
  generalize a p.1 = A
  generalize a p.2 = B
  intro u r s t
  have e1 : (C ^ 2 - A ^ 2) * (A - B) + (C - A) * (A - B) * C + A * (A - B) * (C - B) + (A - B) * (C ^ 2 - B ^ 2) =
      (1 + 3 * C ^ 2) * (A - B) := by linear_combination (norm := noncomm_ring) s - r - C * t - t * C - C * t
  have e2 : (2 + 3 * C ^ 2) * ((1 + 3 * C ^ 2) * (A - B)) = (2 : ℝ) • (A - B) := by
    rw [two_smul]; linear_combination (norm := noncomm_ring) 9 * (C * h * (A - B))
  have n := norm_mul_le (2 + 3 * C ^ 2) ((1 + 3 * C ^ 2) * (A - B))
  rw [e2, ← e1, norm_smul, Real.norm_two] at n
  have n' := n.trans (mul_le_mul_of_nonneg_left (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_mul_le _ _)
    norm_mul₃_le) norm_mul₃_le) (norm_mul_le _ _)) (norm_nonneg _))
  by_contra q
  nlinarith [mul_lt_mul_of_pos_right u (norm_pos_iff.2 (sub_ne_zero.2 q))]

theorem v791119 {n : ℕ} {w : Z → Fin n → ℝ} {w' : Z →L[ℝ] Fin n → ℝ} {s : Z →L[ℝ] ℝ} {p : Z} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, HasStrictDerivAt (M · i j) (A i j) 0) (M0 : M 0 = 1) (s0 : s p = 0)
    (hw : HasStrictFDerivAt w w' p) : HasStrictFDerivAt (fun z => M (s z) *ᵥ w z) (s.smulRight (A *ᵥ w p) + w') p := by
  refine hasStrictFDerivAt_pi'.2 fun i => (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hM i j).comp_hasStrictFDerivAt_of_eq p s.hasStrictFDerivAt s0.symm).fun_mul (hasStrictFDerivAt_pi'.1 hw j)).congr_fderiv ?_
  ext v
  simp [s0, M0, Matrix.one_apply, mulVec, dotProduct, Finset.sum_add_distrib, Finset.mul_sum, add_comm]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

variable {n m : ℕ}
section
variable (M : Fin m → ℝ → Matrix (Fin n) (Fin n) ℝ)
def W (p : (Fin m → ℝ) × (Fin n → ℝ)) : Fin (m + 1) → Fin n → ℝ := Fin.induction p.2 fun l w => M l (p.1 l) *ᵥ w
theorem w848028 (p) : W M p 0 = p.2 := Fin.induction_zero ..
theorem w832439 (p) (l : Fin m) : W M p l.succ = M l (p.1 l) *ᵥ W M p l.castSucc := Fin.induction_succ ..
variable {M} {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ l i j, HasStrictDerivAt (M l · i j) (A l i j) 0) (M0 : ∀ l, M l 0 = 1)
include hM M0
theorem w459498 (x : Fin n → ℝ) (k : Fin (m + 1)) : W M (0, x) k = x ∧ ∃ f' : _ →L[ℝ] _, HasStrictFDerivAt (W M · k) f' (0, x) ∧
    ∀ l, f' (Pi.single l 1, 0) = if l.1 < k.1 then A l *ᵥ x else 0 := by
  induction k using Fin.induction with
  | zero => simp only [w848028]; exact ⟨trivial, _, hasStrictFDerivAt_snd, fun l => by simp⟩
  | succ k ih =>
    obtain ⟨e, f', d, v⟩ := ih
    simp only [w832439]
    refine ⟨by rw [e, Pi.zero_apply, M0, one_mulVec], _,
      v791119 (s := (ContinuousLinearMap.proj k).comp (.fst ℝ (Fin m → ℝ) _)) (hM k) (M0 k) rfl d, fun l => ?_⟩
    change (Pi.single l 1 : Fin m → ℝ) k • (A k *ᵥ W M (0, x) k.castSucc) + f' _ = _
    rw [e, v, Fin.val_succ, Fin.val_castSucc]
    rcases eq_or_ne k l with rfl | h
    · simp
    · have := Fin.val_ne_of_ne h
      rw [Pi.single_eq_of_ne h, zero_smul, zero_add]
      exact if_congr (by omega) rfl rfl
theorem w917848 {X K : Set (Fin n → ℝ)} (w067778 : IsCompact K) (w398595 : K ⊆ X) (a : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (inj : Function.Injective a) (w059037 : ∀ x y, a (a x *ᵥ y) = a x * a y - a y * a x) (w246440 : ∀ x ∈ X, a x ^ 3 = -a x)
    (sp : ∀ x t, a x *ᵥ t ∈ Submodule.span ℝ (Set.range fun l => A l *ᵥ x)) {g : (Fin m → ℝ) → Prop} (hg : ∀ᶠ z in 𝓝 0, g z)
    (mem : ∀ z, g z → ∀ l, ∀ x ∈ X, M l (z l) *ᵥ x ∈ X) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, x ∈ X → ∀ y ∈ X, ‖y - x‖ ≤ t →
      ∃ z, ∀ z', ‖z' - z‖ ≤ t → g z' ∧ t * ‖y - W M (z', x) (Fin.last m)‖ ≤ ‖z' - z‖ := by
  refine w067778.eventually_forall_of_forall_eventually fun x hx => ?_
  obtain ⟨e, f', d, v⟩ := w459498 hM M0 x (Fin.last m)
  refine v807956 d e (1 + a x ^ 2).mulVecLin.toContinuousLinearMap (fun t => ?_) ?_ hg fun z h y hy => ?_
  · obtain ⟨z, q⟩ := (Submodule.span_le (p := (f'.comp (.inl ℝ _ _)).range)).2
      (Set.range_subset_iff.2 fun l => ⟨Pi.single l 1, (v l).trans (ite_eq_left l.2)⟩) (sp x (-(a x *ᵥ t)))
    refine ⟨z, t, (congrArg (· + (1 + a x ^ 2) *ᵥ t) q).trans ?_⟩
    simp [add_mulVec, mulVec_neg, sq]
  · let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin n) (R := ℝ) (α := ℝ)
    refine (w069397 a (w246440 x (w398595 hx))).mono fun p h u u' k q => inj (h (w246440 _ u) (w246440 _ u') (sub_eq_zero.1 ?_))
    have : a x *ᵥ (p.1 - p.2) = 0 := by
      rw [← q, sub_add_cancel_left, mulVec_neg]
      change -(a x *ᵥ (1 + a x ^ 2) *ᵥ k) = 0
      rw [mulVec_mulVec, mul_add, mul_one, ← pow_succ', w246440 x (w398595 hx), add_neg_cancel, zero_mulVec, neg_zero]
    rw [← map_sub, ← w059037, this, map_zero]
  · generalize Fin.last m = k
    induction k using Fin.induction with
    | zero => exact (w848028 M _).symm ▸ hy
    | succ k ih => exact (w832439 M _ k).symm ▸ mem z h k _ ih
end

def w391041 (H : ℕ) (α : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ (d : ℤ) (B : Matrix (Fin n) (Fin n) ℤ), d ≠ 0 ∧ |d| ≤ H ∧ ∀ i j, |B i j| ≤ H ∧ d * α i j = B i j
theorem w391041.v122109 : w391041 1 (1 : Matrix (Fin n) (Fin n) ℚ) := ⟨1, 1, one_ne_zero, by simp, fun i j => by
  simp only [Matrix.one_apply]; split_ifs <;> simp⟩
theorem w391041.mul {H H' : ℕ} {α β : Matrix (Fin n) (Fin n) ℚ} : w391041 H α → w391041 H' β → w391041 ((n + 1) * H * H') (α * β)
  | ⟨d, B, d0, a, b⟩, ⟨d', B', w761428, a', b'⟩ => by
    have p : (0 : ℤ) ≤ H * H' := by positivity
    refine ⟨d * d', B * B', mul_ne_zero d0 w761428, ?_, fun i j => ⟨mul_apply (M := B) ▸ (Finset.abs_sum_le_sum_abs _ _).trans ?_, ?_⟩⟩
    · rw [abs_mul]; push_cast
      nlinarith [mul_le_mul a a' (abs_nonneg _) H.cast_nonneg, mul_nonneg n.cast_nonneg p]
    · refine (Finset.sum_le_card_nsmul _ _ (H * H' : ℤ) fun k _ => (abs_mul _ _).trans_le
        (mul_le_mul (b i k).1 (b' k j).1 (abs_nonneg _) H.cast_nonneg)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; nlinarith
    · rw [mul_apply, mul_apply, Finset.mul_sum]; push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [← (b i k).2, ← (b' k j).2]; ring
theorem w718058 {H : ℕ} {d k : ℤ} {z : ℚ} (d0 : d ≠ 0) (a : |d| ≤ H) (b : |k| ≤ H) (e : d * z = k) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, |P.coeff i| ≤ H) ∧ aeval z P = 0 := by
  have n := natDegree_linear (b := -k) d0
  refine ⟨_, ne_zero_of_natDegree_gt (one_pos.trans_eq n.symm), n.trans_le (Nat.one_le_cast.1 ((Int.one_le_abs d0).trans a)), fun i => ?_,
    by simp [e]⟩
  rw [coeff_add, coeff_C_mul_X, coeff_C]
  rw [abs_le] at a b ⊢
  split_ifs <;> omega
theorem w860943 {p : ℤ[X]} {Y N : ℕ} (h : p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y) {ν : ℤ} (w314287 : 0 < N) (l : |ν| ≤ N) :
    ∃ k : ℤ, |k| ≤ ((Y + 1) * (Y * N ^ Y) : ℕ) ∧ (k : ℚ) = N ^ Y * aeval ((ν : ℚ) / N) p := by
  refine ⟨∑ i ∈ Finset.range (Y + 1), p.coeff i * (ν ^ i * N ^ (Y - i)), (Finset.abs_sum_le_sum_abs _ _).trans ?_, ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ (Y * N ^ Y : ℤ) fun i hi => ?_).trans_eq (by simp)
    rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, ← pow_mul_pow_sub (N : ℤ) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    gcongr
    exact h.2 i
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h.1), Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  rw [← pow_mul_pow_sub (N : ℚ) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), zsmul_eq_mul, div_pow]
  push_cast
  field_simp
variable (G : Matrix (Fin n) (Fin n) ℤ[X]) (q : ℤ[X])
def w321856 {K : Type} [Field K] (s : K) : Matrix (Fin n) (Fin n) K := (aeval s q)⁻¹ • G.map (aeval s)
theorem w667911 (z : ℚ) : ((aeval z q : ℚ) : ℝ) = aeval (z : ℝ) q := (aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom z q).symm
theorem w023927 (z : ℚ) : (w321856 G q z).map (Rat.cast : ℚ → ℝ) = w321856 G q (z : ℝ) := Matrix.ext fun i j => by
  change (((aeval z q)⁻¹ * aeval z (G i j) : ℚ) : ℝ) = (aeval (z : ℝ) q)⁻¹ * aeval (z : ℝ) (G i j)
  rw [Rat.cast_mul, Rat.cast_inv, w667911, w667911]
variable {G q}
theorem w223356 {Y N : ℕ} (h : q.natDegree ≤ Y ∧ ∀ i, |q.coeff i| ≤ Y) (h' : ∀ i j, (G i j).natDegree ≤ Y ∧ ∀ k, |(G i j).coeff k| ≤ Y)
    {ν : ℤ} (w314287 : 0 < N) (l : |ν| ≤ N) (o : aeval ((ν : ℚ) / N) q ≠ 0) : w391041 ((Y + 1) * (Y * N ^ Y)) (w321856 G q ((ν : ℚ) / N)) := by
  obtain ⟨k, a, b⟩ := w860943 h w314287 l
  choose B a' b' using fun i j => w860943 (h' i j) w314287 l
  refine ⟨k, of B, Int.cast_ne_zero.1 (b.trans_ne (mul_ne_zero (by positivity) o)), a, fun i j => ⟨a' i j, ?_⟩⟩
  change (k : ℚ) * ((aeval ((ν : ℚ) / N) q)⁻¹ * aeval ((ν : ℚ) / N) (G i j)) = B i j
  rw [b, b', mul_assoc, mul_inv_cancel_left₀ o]
theorem w863286 {X : Set (Fin n → ℝ)} (c : IsClosed X) {x : Fin n → ℝ} (h : ∀ z : ℚ, aeval z q ≠ 0 → (w321856 G q z).map (Rat.cast : ℚ → ℝ) *ᵥ x ∈ X)
    {s : ℝ} (o : aeval s q ≠ 0) : w321856 G q s *ᵥ x ∈ X := by
  have u : ∀ p : ℤ[X], ContinuousAt (fun s : ℝ => aeval s p) s := fun p => p.continuous_aeval.continuousAt
  refine c.mem_of_frequently_of_tendsto (f := fun s : ℝ => w321856 G q s *ᵥ x) (((mem_closure_iff_frequently.1
    (Rat.denseRange_cast (𝕜 := ℝ) s)).and_eventually ((u q).eventually_ne o)).mono ?_) (continuousAt_pi.2 fun i => ?_)
  · rintro _ ⟨⟨z, rfl⟩, k⟩
    exact w023927 G q z ▸ h z fun e => k (by rw [← w667911, e, Rat.cast_zero])
  · exact tendsto_finsetSum Finset.univ fun j _ => (((u q).inv₀ o).mul (u (G i j))).mul (continuousAt_const (y := x j))
theorem w227522 {μ : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (o : q.eval 0 ≠ 0)
    (h : G.map (·.coeff 0) = q.coeff 0 • 1 ∧ G.map (·.coeff 1) = q.coeff 1 • 1 + (μ * q.coeff 0) • A) :
    aeval (0 : ℝ) q ≠ 0 ∧ w321856 G q (0 : ℝ) = 1 ∧ ∀ i j, HasStrictDerivAt (fun s : ℝ => w321856 G q s i j) (μ * (A i j : ℝ)) 0 := by
  have a0 : ∀ p : ℤ[X], aeval (0 : ℝ) p = (p.coeff 0 : ℝ) := fun p => (coeff_zero_eq_aeval_zero' p).symm
  have a1 : ∀ p : ℤ[X], HasStrictDerivAt (fun s : ℝ => aeval s p) (p.coeff 1 : ℝ) 0 := fun p =>
    (p.hasStrictDerivAt_aeval 0).congr_deriv (by rw [a0, coeff_derivative]; simp)
  have e : ∀ (s : ℝ) i j, w321856 G q s i j = aeval s (G i j) / aeval s q := fun _ _ _ => (div_eq_inv_mul _ _).symm
  have q0 : (q.coeff 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 ((coeff_zero_eq_eval_zero q).trans_ne o)
  have u : ∀ i j, (((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j => by simp [Matrix.one_apply]
  have w271445 : ∀ i j, ((G i j).coeff 0 : ℝ) = q.coeff 0 * (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j => by
    rw [← u, ← Int.cast_mul]; exact congrArg _ (congrFun₂ h.1 i j)
  have w630743 : ∀ i j, ((G i j).coeff 1 : ℝ) = q.coeff 1 * (1 : Matrix (Fin n) (Fin n) ℝ) i j + μ * q.coeff 0 * (A i j : ℝ) := fun i j => by
    rw [← u]; exact_mod_cast (congrFun₂ h.2 i j : (G i j).coeff 1 = q.coeff 1 * (1 : Matrix (Fin n) (Fin n) ℤ) i j + μ * q.coeff 0 * A i j)
  refine ⟨(a0 q).trans_ne q0, Matrix.ext fun i j => by rw [e, a0, a0, w271445, mul_div_cancel_left₀ _ q0], fun i j => ?_⟩
  simp only [e]
  exact ((a1 (G i j)).fun_div (a1 q) ((a0 q).trans_ne q0)).congr_deriv (by
    simp only [a0, w271445, w630743]
    field_simp
    ring)
end

open w581521 K
open scoped Polynomial
open Polynomial (aeval)
variable {D : w063846} {R b : ℕ}
theorem w391041.v728589 {n H B : ℕ} {β : w427199 n ℚ} : w391041 H β → H ≤ B → w599178 B β
  | ⟨_, _, d0, a, b⟩, l => fun i j => w060607.w758391 (R := H) (w718058 d0 a (b i j).1 (b i j).2) l
theorem v439092 (D : w063846) : ∀ᶠ u : ℝ in atTop, ‖D.y₀‖ ≤ u ∧ ∀ v : w295602 D.n ℝ, ‖v - u • D.y₀‖ ≤ 1 → ∃ x ∈ D.X, ad D.L ℝ x *ᵥ v = 0 := by
  obtain ⟨c, -, h⟩ := w817237.w095070 D.n
  have k : Continuous fun v => c * w926680.v974390 D D.y₀ v := by unfold w926680.v974390 w926680.w770535; fun_prop
  obtain ⟨ε, ε0, e⟩ := Metric.eventually_nhds_iff.1 ((k.tendsto D.y₀).eventually (gt_mem_nhds (a := 1) (by simp [w926680.v974390, w926680.w770535])))
  filter_upwards [eventually_ge_atTop ‖D.y₀‖, eventually_gt_atTop ε⁻¹] with u a o
  refine ⟨a, fun v w573381 => ?_⟩
  have u0 := (inv_pos.2 ε0).trans o
  obtain ⟨x, m, -, -, t⟩ := h D le_rfl _ (mem_connectedComponentIn D.mem) (u⁻¹ • v) (e (by
    rw [dist_eq_norm, ← inv_smul_smul₀ u0.ne' D.y₀, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 u0).le]
    exact (mul_le_of_le_one_right (inv_pos.2 u0).le w573381).trans_lt (inv_lt_of_inv_lt₀ ε0 o))).le
  exact ⟨x, m, t v (by rw [L.w758509, smul_mulVec, L.w567354, smul_zero])⟩
variable {a : Fin (D.n + 1) → w295602 D.n ℤ} {G : Fin (D.n + 1) → w427199 D.n ℤ[X]} {q : Fin (D.n + 1) → ℤ[X]} {μ : Fin (D.n + 1) → ℕ}
variable (R G q) in
def v568754 (u : ℝ) : Prop := ∀ x ∈ D.X, ‖x‖ ≤ R → ∀ y ∈ D.X, u * ‖y - x‖ ≤ 1 → ∃ z : Fin (D.n + 1) → ℝ, ∀ z', u * ‖z' - z‖ ≤ 1 → ‖z'‖ ≤ 1 ∧
  ∃ w : Fin (D.n + 1 + 1) → w295602 D.n ℝ, w 0 = x ∧ ‖y - w (Fin.last _)‖ ≤ u * ‖z' - z‖ ∧
    ∀ l, aeval (z' l) (q l) ≠ 0 ∧ aeval (z' l) (q l) • w l.succ = (G l).map (aeval (z' l)) *ᵥ w l.castSucc
variable (c : ∀ l, w209888.w656009 D (a l) R (G l) (q l) (μ l))
include c
theorem w804608 (sp : ∀ i, a i.succ = a 0 + Pi.single i 1) : ∀ᶠ u in atTop, v568754 R G q u := by
  have cl : IsClosed D.X := (L.w062206 D.mem).2
  have d := fun l => w227522 (c l).sz.2.1 (c l).w324956
  have k := w917848 (M := fun l => w321856 (G l) (q l)) (A := fun l => (μ l : ℝ) • ad D.L ℝ fun i => a l i)
    (fun l i j => ((d l).2.2 i j).congr_deriv (by simp [ad, Matrix.sum_apply, -zsmul_eq_mul])) (fun l => (d l).2.1)
    ((isCompact_closedBall 0 R).inter_left cl) Set.inter_subset_left (L.w447472 D.L ℝ) (L.w304938 D.mem) L.w343292
    (fun x h => (connectedComponentIn_subset _ _ h).1) (fun x t => ?_) (g := fun z => ‖z‖ ≤ 1 ∧ ∀ l, aeval (z l) (q l) ≠ 0)
    (.and (mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun _ => mem_closedBall_zero_iff.1) (eventually_all.2 fun l =>
      ((q l).continuous_aeval.comp (continuous_apply l)).continuousAt.eventually_ne (d l).1))
    fun z h l x m => w863286 cl (fun r o => ((c l).aut r o).1.2.2.2 x m) (h.2 l)
  · filter_upwards [tendsto_inv_atTop_zero.eventually k, eventually_gt_atTop 0] with u h u0 x m o y m' e
    have w136914 : ∀ {r}, u * r ≤ 1 → r ≤ u⁻¹ := fun h => ((le_div_iff₀' u0).2 h).trans_eq (one_div u)
    refine (h x ⟨m, mem_closedBall_zero_iff.2 o⟩ m y m' (w136914 e)).imp fun z t z' r => ?_
    obtain ⟨⟨v, w⟩, t⟩ := t z' (w136914 r)
    refine ⟨v, _, w848028 _ (z', x), (inv_mul_le_iff₀ u0).1 t, fun l => ⟨w l, ?_⟩⟩
    rw [w832439, w321856, smul_mulVec, smul_inv_smul₀ (w l)]
  have m : ∀ l, ad D.L ℝ x *ᵥ (fun i => a l i) ∈ Submodule.span ℝ (Set.range fun l => ((μ l : ℝ) • ad D.L ℝ fun i => a l i) *ᵥ x) := fun l => by
    rw [L.w605519]
    exact neg_mem ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 (c l).sz.1.ne')).1 (Submodule.subset_span ⟨l, smul_mulVec ..⟩))
  rw [pi_eq_sum_univ' t, mulVec_sum]
  refine sum_mem fun i _ => ?_
  have e : (Pi.single i 1 : w295602 D.n ℝ) = (fun k => (a i.succ k : ℝ)) - fun k => (a 0 k : ℝ) := funext fun k => by simp [sp, Pi.single_apply]
  rw [mulVec_smul, e, mulVec_sub]
  exact Submodule.smul_mem _ _ (sub_mem (m _) (m _))
theorem w079781 {u : ℕ} (u0 : 0 < u) (h : v568754 R G q u) (l : ((D.n + 1) * ((R + 1) * (R * u ^ R))) ^ (D.n + 1) + R * (D.n + 1) + u ≤ b) :
    w379866 D R b := by
  refine ⟨u, by omega, u0, fun x m Q w828684 y m' e => ?_⟩
  have u1 : (0 : ℝ) < u := Nat.cast_pos.2 u0
  have w314287 := Nat.mul_pos u0 w828684
  have w966260 : (0 : ℝ) < (u * Q : ℕ) := Nat.cast_pos.2 w314287
  obtain ⟨z, t⟩ := h x m.1 m.2 y m' ((le_div_iff₀' u1).1 e)
  let r : Fin (D.n + 1) → ℚ := fun l => (⌊z l * (u * Q : ℕ)⌋ : ℚ) / (u * Q : ℕ)
  have cr : ∀ l, (r l : ℝ) = ⌊z l * (u * Q : ℕ)⌋ / (u * Q : ℕ) := fun l => by rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  have o : u * ‖(fun l => (r l : ℝ)) - z‖ ≤ 1 / Q := (le_div_iff₀' u1).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
    rw [Pi.sub_apply, cr, div_sub' w966260.ne', norm_div, Real.norm_of_nonneg w966260.le, div_div, ← Nat.cast_mul, mul_comm Q, mul_comm _ (z l)]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [Int.lt_floor_add_one (z l * (u * Q : ℕ))],
      by linarith [Int.floor_le (z l * (u * Q : ℕ))]⟩) w966260.le)
  obtain ⟨v, w, w579066, p, t⟩ := t _ (o.trans ((div_le_one (Nat.cast_pos.2 w828684)).2 (Nat.one_le_cast.2 w828684)))
  have k : ∀ k : Fin (D.n + 1 + 1), ∃ β, D.v463352 D β ∧ w391041 (((D.n + 1) * ((R + 1) * (R * (u * Q) ^ R))) ^ k.1) β ∧ H.v481252 D β x = w k := fun k => by
    induction k using Fin.induction with
    | zero => exact ⟨1, Z.v080436.w597340, w391041.v122109, (Z.v080436.w129485 x).trans w579066.symm⟩
    | succ k ih =>
      obtain ⟨β, i, j, e⟩ := ih
      have n0 : aeval (r k) (q k) ≠ 0 := fun e => (t k).1 (by rw [← w667911, e, Rat.cast_zero])
      have n1 := (norm_le_pi_norm _ k).trans v
      rw [cr, norm_div, Real.norm_of_nonneg w966260.le, div_le_one w966260, Real.norm_eq_abs] at n1
      refine ⟨w321856 (G k) (q k) (r k) * β, Z.v080436.w846888 ((c k).aut _ n0).1 i, ?_, ?_⟩
      · rw [Fin.val_succ, pow_succ']
        exact (w223356 ((c k).sz.2.2 _ (Set.mem_insert _ _)) (fun i j => (c k).sz.2.2 _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)) w314287
          (by exact_mod_cast n1) n0).mul j
      · rw [Z.v080436.w873907, e, H.v481252, w023927, w321856, smul_mulVec, ← (t k).2, inv_smul_smul₀ (t k).1]
  obtain ⟨β, i, j, e⟩ := k (Fin.last _)
  refine ⟨β, ⟨i, j.v728589 ?_⟩, e ▸ p.trans o⟩
  calc _ = ((D.n + 1) * ((R + 1) * (R * u ^ R))) ^ (D.n + 1) * Q ^ (R * (D.n + 1)) := by
        rw [Fin.val_last, pow_mul, ← mul_pow, mul_pow u]; congr 1; ring
    _ ≤ b ^ b * Q ^ b := Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) b)) (Nat.pow_le_pow_right w828684 (by omega))
    _ = _ := (mul_pow ..).symm

end w399838.w276988.w813371
