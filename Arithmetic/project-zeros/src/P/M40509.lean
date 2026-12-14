module

public import P.M31701

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w633356
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] (F : v412880 P)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
private theorem w392489 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    w595371 S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, z v), mul_ne_zero hx hz⟩

theorem w148278 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0)
    (hT : T ≠ 0) (ws : ∀ v, X v → ℝ) (wt : ∀ v, Y v → ℝ) :
    (w819932 F y).w167355 S ws + (w819932 F y).w167355 T wt ≤
      (w819932 F y).w167355 (w595371 S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine w228227 (C := (w819932 F y).G * ((∑ v, (Fintype.card (X v) : ℝ)) +
    ∑ v, (Fintype.card (Y v) : ℝ))) fun n => ?_
  obtain ⟨σ, hσ, hs⟩ := (w819932 F y).v305056 (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, ht⟩ := (w819932 F y).v305056 (fun _ a => a) wt hT n
  have key := (w819932 F y).w416846 (w392489 hS hT) (fun v a => ws v a.1 + wt v a.2)
    (w392489 hσ hτ) (fun v a => w161023 a.1 (σ v) ∧ w161023 a.2 (τ v)) (fun v a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp [w595371, w033886, hz, w857491, prod_mul_distrib])
    (fun z hz v => ⟨(w509279 (mul_ne_zero_iff.1 hz).1).1 v,
      (w509279 (mul_ne_zero_iff.1 hz).2).1 v⟩) (w := w287727 ws σ + w287727 wt τ) fun z hz => by
      rw [← w428955 (mul_ne_zero_iff.1 hz).1 ws, ← w428955 (mul_ne_zero_iff.1 hz).2 wt,
        ← sum_add_distrib]
      simp only [← sum_add_distrib, le_refl]
  simp only [w250731, F.mul _ _ y hσ hτ] at key hs ht
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w023787 (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    v804236 (fun _ a => a) (c • T) n τ = c ^ n • v804236 (fun _ a => a) T n τ := by
  ext
  simp [v804236, w857491, prod_mul_distrib]

theorem w914473 {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) : (w819932 F y).w167355 T wt ≤ (w819932 F y).w167355 (c • T) wt := by
  refine (w819932 F y).w784391 hT wt fun n τ hp => ?_
  have h := (w819932 F y).w259158 (fun _ a => a) wt (c • T) n τ
    (by rw [w023787]; exact smul_ne_zero (pow_ne_zero _ hc) hp)
  simp only [w250731, w023787, F.smul (pow_ne_zero _ hc)] at h ⊢
  exact h

theorem w469933 {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) :
    ∃ (q : ℚ) (B : ι → Polynomial ℤ),
      q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hB using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i),
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast nonZeroDivisors.ne_zero (hb i), fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← prod_erase_mul _ _ (mem_univ i)]
  erw [hB i]
  simp [Algebra.smul_def, mul_assoc]

theorem w394896 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : w119258 A e S T) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (w819932 F y).w167355 S ws ≤ (w819932 F y).w167355 T wt := by
  obtain ⟨q, B, hq, hB⟩ := w469933 fun k : Σ v, X v × Y v => A k.1 k.2.1 k.2.2
  have hq' := pow_ne_zero (Fintype.card V) hq
  refine (w914473 F hq' h0 y ws).trans <| (w819932 F y).w180106 (A := fun v a b => B ⟨v, a, b⟩)
    (e := e) ?_ (smul_ne_zero hq' h0) fun x z hz hA => hw x z hz fun v w573381 => hA v ?_
  · simp only [w871735, w119258] at h ⊢
    intro x i hi
    simp only [hB, prod_mul_distrib, prod_const, card_univ, ← Polynomial.C_pow, mul_assoc,
      ← mul_sum, Polynomial.coeff_C_mul, h x i hi, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hB, w573381])

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq V'] [Fintype V] [Fintype V'] in
private theorem w107644 (h0 : T ≠ 0) : push h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩

theorem w588276 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (w819932 F (y ∘ h)).w167355 T wt ≤
      (w819932 F y).w167355 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (w819932 F (y ∘ h)).w784391 h0 wt fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have key := (w819932 F y).w416846 (w107644 h h0)
    (fun v' a => ∑ v with h v = v', wt v (a v)) (R := push h (v804236 (fun _ a => a) T n τ))
    (Function.ne_iff.2 ⟨fun _ v => x v, hx⟩)
    (fun v' a => ∀ v, h v = v' → w161023 (a v) (τ v)) (fun _ a i v => a v i)
    (fun z hz => by simp [push, w033886, fun v => hz (h v) v rfl]; rfl)
    (fun z hz v' v w573381 => by subst w573381; exact (w509279 (z := fun v => z (h v) v) hz).1 v)
    (w := w287727 wt τ) fun z hz => by
      rw [← w428955 (z := fun v => z (h v) v) hz wt,
        ← sum_fiberwise univ h fun v => ∑ i, wt v (z (h v) v i)]
      refine (sum_congr rfl fun v' _ => ?_).le
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
  simp only [w250731, F.push'] at key ⊢
  exact key

theorem w658324 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (w819932 F y).w167355 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤
      (w819932 F (y ∘ h)).w167355 T wt := by
  refine (w819932 F y).w784391 (w107644 h h0) _ fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have h1 : ∀ x, (∀ v', w161023 (x v') (τ v')) → v804236 (fun _ a => a) (push h T) n τ x =
      push h (v036057 T wt n fun v => ∑ a, wt v (a v) * τ (h v) a) fun v' v i => x v' i v := by
    intro x hx
    simp [w033886, hx, push, v036057, fun v => (hx (h v)).v017624 fun a => wt v (a v)]
    rfl
  have hc := (w819932 F (y ∘ h)).w918041 h0 wt
    (Function.ne_iff.2 ⟨_, (h1 x fun v' => (w509279 hx).1 v') ▸ hx⟩)
  have hres := F.v163401 (w261423 (fun v' a => w161023 a (τ v')) (fun _ a v i => a i v) h1
    fun x hx => (w509279 hx).1) y
  have e : w287727 (fun v' a => ∑ v with h v = v', wt v (a v)) τ =
      ∑ v, ∑ a, wt v (a v) * τ (h v) a := by
    rw [w287727, ← sum_fiberwise univ h]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v w573381 => by rw [(mem_filter.1 w573381).2]
  simp only [w250731, F.push'] at hc hres ⊢
  linarith

end push
end w357961.v174784.w633356
