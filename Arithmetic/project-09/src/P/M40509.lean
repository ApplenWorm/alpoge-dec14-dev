module

public import P.M31701

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w633356
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : v412880 P)

theorem w148278 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (w819932 F y).w167355 S ws + (w819932 F y).w167355 T wt ≤
      (w819932 F y).w167355 (w595371 S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine w228227
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (w819932 F y).v305056 (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (w819932 F y).v305056 (fun _ a => a) wt hT n
  have h3 := (w819932 F y).w416846 (w085598 hS hT) (fun v a => ws v a.1 + wt v a.2) (w085598 hσ hτ)
    (fun v a => w161023 a.1 (σ v) ∧ w161023 a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [w595371, w033886, w857491]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(w509279 (left_ne_zero_of_mul hz)).1 v, (w509279 (right_ne_zero_of_mul hz)).1 v⟩)
    (w := w287727 ws σ + w287727 wt τ) fun z hz => by
      rw [← w428955 (left_ne_zero_of_mul hz), ← w428955 (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [w250731, F.mul _ _ y hσ hτ] at h3
  simp only [w250731, w649887] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w023787 (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    v804236 (fun _ a => a) (c • T) n τ = c ^ n • v804236 (fun _ a => a) T n τ := by
  funext z
  simp only [w033886, w857491, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem w914473 {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (w819932 F y).w167355 T wt ≤ (w819932 F y).w167355 (c • T) wt := by
  refine (w819932 F y).w784391 hT wt fun n τ h => ?_
  have h1 := (w819932 F y).w259158 (fun _ a => a) wt (c • T) n τ
    (by rw [w023787]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [w023787, w250731, F.smul (pow_ne_zero n hc)] at h1

theorem w469933 {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem w394896 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : w119258 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (w819932 F y).w167355 S ws ≤ (w819932 F y).w167355 T wt := by
  obtain ⟨q, B, hq, hB⟩ := w469933 fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (w914473 F hc h0 y ws).trans ((w819932 F y).w180106 (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v w573381 => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [w573381]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem w498568 {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem w588276 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (w819932 F (y ∘ h)).w167355 T wt ≤
    (w819932 F y).w167355 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (w819932 F (y ∘ h)).w784391 h0 wt fun n τ hτ => ?_
  rw [w250731, ← F.push' h, ← w250731]
  refine (w819932 F y).w416846 (w081962 h0 h) _ (w081962 hτ h)
    (fun v' a => ∀ v, h v = v' → w161023 (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, w033886, w857491]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (w509279 hz).1 v
  · rw [← w428955 hz wt, ← w498568 h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v w573381 => ?_).le
    rw [(mem_filter.1 w573381).2]

theorem w658324 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (w819932 F y).w167355 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (w819932 F (y ∘ h)).w167355 T wt := by
  refine (w819932 F y).w784391 (w081962 h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : v949032 (v804236 (fun _ a => a) (push h T) n τ) (push h (v036057 T wt n c)) := by
    refine w261423 (fun v' a => w161023 a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (w509279 hz).1
    simp only [push, w033886, v036057, w857491]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).v017624 fun a => wt v (a v)]
  have w469651 : v036057 T wt n c ≠ 0 := fun h1 => hres.v915263 hτ (by rw [h1]; rfl)
  have h1 := (w819932 F (y ∘ h)).w918041 h0 wt w469651
  have h2 := F.v163401 hres y
  have h3 : w287727 (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [w287727, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v w573381 => by simp only [hc, (mem_filter.1 w573381).2]
  rw [F.push'] at h2
  simp only [w250731] at h1 ⊢
  linarith

end push
end w357961.v174784.w633356
