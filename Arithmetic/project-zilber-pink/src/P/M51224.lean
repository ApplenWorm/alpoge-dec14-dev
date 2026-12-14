import Mathlib
import P.M81238
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.w209888
open w581521.Lie (v298013 w059037)

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K]

theorem w064027 (h : w295602 n K) (hfx : ⨆ i : ℤ, Module.End.eigenspace (ad L K h).mulVecLin (i : K) = ⊤) :
    ∃ (v : Module.Basis (Fin n) K (w295602 n K)) (w : Fin n → ℤ),
      ∀ b, v b ∈ Module.End.eigenspace (ad L K h).mulVecLin (w b : K) := by
  classical
  set S0 : Set (w295602 n K) := ⋃ i : ℤ, (Module.End.eigenspace (ad L K h).mulVecLin (i : K) : Set (w295602 n K)) with hS0
  obtain ⟨b, w418262, w477261, hli⟩ := exists_linearIndependent K S0
  have htop : Submodule.span K S0 = ⊤ := by
    rw [hS0, ← Submodule.iSup_eq_span]; exact hfx
  have hle : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → w295602 n K)) := by
    rw [Subtype.range_coe, w477261, htop]
  let v0 := Module.Basis.mk hli hle
  let v := v0.reindex (v0.indexEquiv (Pi.basisFun K (Fin n)))
  have w573381 : ∀ c, v c ∈ S0 := fun c => by
    simp only [v, Module.Basis.reindex_apply, v0, Module.Basis.mk_apply]
    exact w418262 (Subtype.mem _)
  choose w hw using fun c => Set.mem_iUnion.1 (w573381 c)
  exact ⟨v, w, hw⟩

theorem w850155 (c : K) (x : w295602 n K) : ad L K (c • x) = c • ad L K x := by
  rw [w581521.L.w945512, w581521.L.w945512, map_smul]

theorem w902582 (x y : w295602 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  rw [w581521.L.w945512, w581521.L.w945512, w581521.L.w945512, map_add]

theorem w367335 {α : Type} {p : Prop} [Decidable p] {x y : α} (h : p) : (if p then x else y) = x := by simp [h]
theorem w253122 {α : Type} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) : (if p then x else y) = y := by simp [h]

def w398542 (w : Fin n → ℤ) (M : w427199 n K) : Prop := ∀ a b, w a < w b → M a b = 0

def w240244 (w : Fin n → ℤ) (M : w427199 n K) : w427199 n K := Matrix.of fun a b => if w a = w b then M a b else 0

theorem w884912 {w : Fin n → ℤ} {M N : w427199 n K} (hM : w398542 w M) (hN : w398542 w N) :
    w398542 w (M * N) := by
  intro a b hab
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (w a) (w c) with h | h
  · rw [hM a c h, zero_mul]
  · rw [hN c b (lt_of_le_of_lt h hab), mul_zero]

theorem w310889 {w : Fin n → ℤ} {M N : w427199 n K} (hM : w398542 w M) (hN : w398542 w N) :
    w240244 w (M * N) = w240244 w M * w240244 w N := by
  ext a b
  simp only [w240244, of_apply, mul_apply]
  by_cases hab : w a = w b
  · rw [w367335 hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (w a) (w c) with h | h | h
    · rw [hM a c h, zero_mul, w253122 h.ne, zero_mul]
    · rw [w367335 h, w367335 (h.symm.trans hab)]
    · rw [hN c b (h.trans_eq hab), mul_zero, w253122 (h.trans_eq hab).ne, mul_zero]
  · rw [w253122 hab]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : w a = w c
    · by_cases h2 : w c = w b
      · exact absurd (h1.trans h2) hab
      · rw [w253122 h2, mul_zero]
    · rw [w253122 h1, zero_mul]

theorem w280483 (w : Fin n → ℤ) (M N : w427199 n K) : w240244 w (M + N) = w240244 w M + w240244 w N := by
  ext a b; simp only [w240244, of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem w835718 (w : Fin n → ℤ) (c : K) : w240244 w (c • (1 : w427199 n K)) = c • 1 := by
  ext a b; simp only [w240244, of_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem w982318 (w : Fin n → ℤ) (c : K) : w398542 w (c • (1 : w427199 n K)) := by
  intro a b hab
  have : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  simp [Matrix.smul_apply, one_apply, this]

theorem w890889 {Q w786328 : w427199 n K} (hQ : Q * w786328 = 1) (X Y : w427199 n K) :
    w786328 * (X * Y) * Q = (w786328 * X * Q) * (w786328 * Y * Q) := by
  calc w786328 * (X * Y) * Q = w786328 * X * (Q * w786328) * Y * Q := by rw [hQ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem w231027 {Q w786328 : w427199 n K} (hQ : Q * w786328 = 1) (X : w427199 n K) : Q * (w786328 * X * Q) * w786328 = X := by
  calc Q * (w786328 * X * Q) * w786328 = (Q * w786328) * X * (Q * w786328) := by simp only [mul_assoc]
    _ = X := by rw [hQ, one_mul, mul_one]

def w316516 {Q w786328 : w427199 n K} (hQ : Q * w786328 = 1) (hQ' : w786328 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (w295602 n K)) : Subalgebra K (w427199 n K) where
  carrier := {X | w398542 w (w786328 * X * Q) ∧ ∀ v ∈ s, (Q * w240244 w (w786328 * X * Q) * w786328) *ᵥ v ∈ s}
  mul_mem' := by
    intro X Y hX hY
    refine ⟨?_, fun v w573381 => ?_⟩
    · rw [w890889 hQ]; exact w884912 hX.1 hY.1
    · rw [w890889 hQ, w310889 hX.1 hY.1]
      have e : Q * (w240244 w (w786328 * X * Q) * w240244 w (w786328 * Y * Q)) * w786328 =
          (Q * w240244 w (w786328 * X * Q) * w786328) * (Q * w240244 w (w786328 * Y * Q) * w786328) := by
        calc _ = Q * w240244 w (w786328 * X * Q) * (w786328 * Q) * w240244 w (w786328 * Y * Q) * w786328 := by
                rw [hQ', mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact hX.2 _ (hY.2 v w573381)
  add_mem' := by
    intro X Y hX hY
    have e : w786328 * (X + Y) * Q = w786328 * X * Q + w786328 * Y * Q := by rw [mul_add, add_mul]
    refine ⟨?_, fun v w573381 => ?_⟩
    · intro a b hab; rw [e, Matrix.add_apply, hX.1 a b hab, hY.1 a b hab, add_zero]
    · rw [e, w280483, mul_add, add_mul, add_mulVec]
      exact s.add_mem (hX.2 v w573381) (hY.2 v w573381)
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    have e : w786328 * (c • (1 : w427199 n K)) * Q = c • 1 := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc, hQ']
    refine ⟨?_, fun v w573381 => ?_⟩
    · rw [e]; exact w982318 w c
    · rw [e, w835718, mul_smul_comm, mul_one, smul_mul_assoc, hQ, smul_mulVec, one_mulVec]
      exact s.smul_mem c w573381

theorem w951925 {Q w786328 : w427199 n K} (hQ' : w786328 * Q = 1) (A : w427199 n K) (c : Fin n → K)
    (h : ∀ b, A *ᵥ (fun i => Q i b) = c b • fun i => Q i b) : w786328 * A * Q = diagonal c := by
  have e : A * Q = Q * diagonal c := by
    ext i b
    have := congrFun (h b) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, this, mul_diagonal, mul_comm]
  rw [mul_assoc, e, ← mul_assoc, hQ', one_mul]

theorem w091927 [CharZero K] {Q w786328 : w427199 n K} (hQ : Q * w786328 = 1) (w : Fin n → ℤ) (h : w295602 n K)
    (hD : w786328 * ad L K h * Q = diagonal fun b => (w b : K)) (i : ℤ) (x : w295602 n K)
    (hx : ad L K h *ᵥ x = (i : K) • x) :
    ∀ a b, (w786328 * ad L K x * Q) a b ≠ 0 → w a = w b + i := by
  have e := w581521.L.w343292 (L := L) h x
  rw [hx, w850155] at e
  have e' := congrArg (fun X => w786328 * X * Q) e
  simp only [mul_sub, sub_mul, w890889 hQ, hD, smul_mul_assoc, mul_smul_comm] at e'
  intro a b w713276
  by_contra hc
  apply w713276
  have := congrFun (congrFun e' a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
  have h0 : ((w a - w b - i : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have h1 : ((w a - w b - i : ℤ) : K) * (w786328 * ad L K x * Q) a b = 0 := by
    push_cast; linear_combination -this
  exact (mul_eq_zero.1 h1).resolve_left h0

end

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K]

def w920443 (X : w427199 n K) : Prop := ∀ x, X * ad L K x = ad L K (X *ᵥ x) * X

theorem w267911 {X Y : w427199 n K} (hX : w920443 L X) (hY : w920443 L Y) : w920443 L (X * Y) := by
  intro x
  rw [mul_assoc, hY x, ← mul_assoc, hX, mul_assoc, mulVec_mulVec]

theorem w147993 : w920443 L (1 : w427199 n K) := fun x => by rw [one_mul, one_mulVec, mul_one]

theorem w177631 {X : w427199 n K} (hX : w920443 L X) (m : ℕ) : w920443 L (X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact w147993 L
  | succ m ih => rw [pow_succ]; exact w267911 L ih hX

theorem w530737 {X Y : w427199 n K} (hX : w920443 L X) (h1 : X * Y = 1) (h2 : Y * X = 1) : w920443 L Y := by
  intro x
  have e : X *ᵥ (Y *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  calc Y * ad L K x = Y * (ad L K (X *ᵥ (Y *ᵥ x)) * X) * Y := by
          rw [e]; simp only [mul_assoc, h1, mul_one]
    _ = Y * (X * ad L K (Y *ᵥ x)) * Y := by rw [hX]
    _ = ad L K (Y *ᵥ x) * Y := by rw [← mul_assoc Y X, h2, one_mul]

theorem w800845 (v : Module.Basis (Fin n) K (w295602 n K)) :
    ∃ Q w786328 : w427199 n K, Q * w786328 = 1 ∧ w786328 * Q = 1 ∧ ∀ b, (fun i => Q i b) = v b :=
  ⟨(Pi.basisFun K (Fin n)).toMatrix v, v.toMatrix (Pi.basisFun K (Fin n)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun b => by ext i; simp [Module.Basis.toMatrix_apply]⟩

theorem w384302 {Q w786328 : w427199 n K} (hQ' : w786328 * Q = 1) (D : w427199 n K) : w786328 * (Q * D * w786328) * Q = D := by
  rw [show w786328 * (Q * D * w786328) * Q = (w786328 * Q) * D * (w786328 * Q) by simp only [mul_assoc], hQ', one_mul, mul_one]

theorem w431607 [CharZero K] (v : Module.Basis (Fin n) K (w295602 n K)) (w : Fin n → ℤ) (h : w295602 n K)
    (w573381 : ∀ b, ad L K h *ᵥ v b = (w b : K) • v b) (t : K) (ht : t ≠ 0) (lm : w427199 n K)
    (hlm : ∀ b, lm *ᵥ v b = (t ^ (w b)) • v b) : w920443 L lm := by
  obtain ⟨Q, w786328, hQ, hQ', hcol⟩ := w800845 v
  have hD : w786328 * ad L K h * Q = diagonal fun b => (w b : K) :=
    w951925 hQ' _ _ fun b => by rw [hcol]; exact w573381 b
  have hL : w786328 * lm * Q = diagonal fun b => t ^ (w b) :=
    w951925 hQ' _ _ fun b => by rw [hcol]; exact hlm b
  have key : ∀ c, lm * ad L K (v c) = ad L K (lm *ᵥ v c) * lm := by
    intro c
    rw [hlm c, w850155, ← w231027 hQ (lm * ad L K (v c)), ← w231027 hQ ((t ^ w c • ad L K (v c)) * lm)]
    congr 2
    rw [w890889 hQ, w890889 hQ, hL]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have w795580 := w091927 L hQ w h hD (w c) (v c) (w573381 c)
    ext a b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hM : (w786328 * ad L K (v c) * Q) a b = 0
    · simp [hM]
    · rw [w795580 a b hM, zpow_add₀ ht]; ring
  let f : w295602 n K →ₗ[K] w427199 n K := LinearMap.mulLeft K lm ∘ₗ w581521.L.w447472 L K -
    (LinearMap.mulRight K lm ∘ₗ w581521.L.w447472 L K) ∘ₗ lm.mulVecLin
  have hf : f = 0 := v.ext fun c => by
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← w581521.L.w945512, key c, sub_self, LinearMap.zero_apply]
  intro x
  have := LinearMap.congr_fun hf x
  simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← w581521.L.w945512, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

end

section
open Filter Topology
variable {n : ℕ} (L : w148367 n) {K : Type} [NormedField K]

theorem w639698 (x : w295602 n K) : Continuous fun M : w427199 n K => ad L K (M *ᵥ x) := by
  have e : ∀ v : w295602 n K, ad L K v = ∑ i, v i • (L.c i).map (Int.cast : ℤ → K) := fun v => rfl
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).smul continuous_const

theorem w689817 {Q w786328 : w427199 n K} (hQ : Q * w786328 = 1) (hQ' : w786328 * Q = 1) (w : Fin n → ℤ) (t : K) (ht : t ≠ 0)
    (w038255 : ‖t‖ < 1) (lm : w427199 n K) (hL : w786328 * lm * Q = diagonal fun b => t ^ (w b)) (hlm : w920443 L lm)
    (Y : w427199 n K) (hY : w920443 L Y) (w974735 : w398542 w (w786328 * Y * Q)) :
    w920443 L (Q * w240244 w (w786328 * Y * Q) * w786328) := by
  set d : Fin n → K := fun b => t ^ (w b) with hd
  have w579870 : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ ht
  let Λ : ℕ → w427199 n K := fun m => Q * diagonal (fun b => (d b ^ m)⁻¹) * w786328
  have w822890 : lm = Q * diagonal d * w786328 := by rw [← hL, w231027 hQ]
  have w895817 : ∀ D1 D2 : Fin n → K, Q * diagonal D1 * w786328 * (Q * diagonal D2 * w786328) = Q * diagonal (D1 * D2) * w786328 := by
    intro D1 D2
    rw [show Q * diagonal D1 * w786328 * (Q * diagonal D2 * w786328) = Q * (diagonal D1 * (w786328 * Q) * diagonal D2) * w786328 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have w462571 : ∀ m : ℕ, lm ^ m = Q * diagonal (fun b => d b ^ m) * w786328 := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [pow_succ, ih, w822890, w895817]
      have e : ((fun b => d b ^ m) * d) = fun b => d b ^ (m + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [e]
  have h1 : ∀ m, lm ^ m * Λ m = 1 := by
    intro m
    rw [w462571, w895817]
    have : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : K) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (w579870 b))
    rw [this, diagonal_one, mul_one, hQ]
  have h2 : ∀ m, Λ m * lm ^ m = 1 := by
    intro m
    rw [w462571, w895817]
    have : ((fun b => (d b ^ m)⁻¹) * fun b => d b ^ m) = fun _ => (1 : K) := by
      funext b; exact inv_mul_cancel₀ (pow_ne_zero _ (w579870 b))
    rw [this, diagonal_one, mul_one, hQ]
  have hX : ∀ m, w920443 L (lm ^ m * Y * Λ m) := fun m =>
    w267911 L (w267911 L (w177631 L hlm m) hY) (w530737 L (w177631 L hlm m) (h1 m) (h2 m))
  have hpr : ∀ m, w786328 * (lm ^ m * Y * Λ m) * Q =
      diagonal (fun b => d b ^ m) * (w786328 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    intro m
    rw [w890889 hQ, w890889 hQ, w462571, w384302 hQ']
    simp only [Λ]
    rw [w384302 hQ']
  have hT : Tendsto (fun m => w786328 * (lm ^ m * Y * Λ m) * Q) atTop (𝓝 (w240244 w (w786328 * Y * Q))) := by
    simp only [hpr]
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [diagonal_mul, mul_diagonal, w240244, of_apply]
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · rw [w253122 hab.ne, w974735 a b hab]
      simp only [mul_zero, zero_mul]
      exact tendsto_const_nhds
    · rw [w367335 hab]
      have e : ∀ m : ℕ, d a ^ m * (w786328 * Y * Q) a b * (d b ^ m)⁻¹ = (w786328 * Y * Q) a b := by
        intro m
        have : d a = d b := by simp only [hd, hab]
        rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (w579870 b)), one_mul]
      simp only [e]
      exact tendsto_const_nhds
    · rw [w253122 hab.ne']
      obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
      have e : ∀ m : ℕ, d a ^ m * (w786328 * Y * Q) a b * (d b ^ m)⁻¹ = (t ^ (k + 1)) ^ m * (w786328 * Y * Q) a b := by
        intro m
        have : d a = d b * t ^ (k + 1) := by simp only [hd, hk, zpow_add₀ ht, zpow_natCast]
        rw [this, mul_pow]
        field_simp [pow_ne_zero m (w579870 b)]
      simp only [e]
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := t ^ (k + 1))
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) w038255 (Nat.succ_ne_zero k))).mul_const ((w786328 * Y * Q) a b)
      simpa using this
  have hc : Continuous fun M : w427199 n K => Q * M * w786328 :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hX' : Tendsto (fun m => lm ^ m * Y * Λ m) atTop (𝓝 (Q * w240244 w (w786328 * Y * Q) * w786328)) := by
    have := (hc.tendsto _).comp hT
    simpa only [Function.comp_def, w231027 hQ] using this
  intro x
  have hFc : Continuous fun M : w427199 n K => M * ad L K x - ad L K (M *ᵥ x) * M :=
    (continuous_id.matrix_mul continuous_const).sub ((w639698 L x).matrix_mul continuous_id)
  have w305252 := (hFc.tendsto _).comp hX'
  have w602443 : Tendsto (fun m => (lm ^ m * Y * Λ m) * ad L K x - ad L K ((lm ^ m * Y * Λ m) *ᵥ x) * (lm ^ m * Y * Λ m))
      atTop (𝓝 0) := by
    simp only [fun m => sub_eq_zero.2 (hX m x)]
    exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique w305252 w602443)

end

section
variable {n : ℕ} {K : Type} [NormedField K]

theorem w537647 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (n : ℝ) * (a * b) :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha hb)

theorem w739097 {a b : ℝ} {X Y : w427199 n K} (ha : 0 ≤ a) (hX : w732326 a X) (hY : w732326 b Y) :
    w732326 ((n : ℝ) * (a * b)) (X * Y) := by
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖X i k * Y k j‖ ≤ ∑ _k : Fin n, a * b := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by simp

theorem w365288 {a b : ℝ} {X Y : w427199 n K} (hX : w732326 a X) (hY : w732326 b Y) : w732326 (a + b) (X + Y) := fun i j => by
  rw [Matrix.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hX i j) (hY i j))

theorem w526268 {a b : ℝ} {X : w427199 n K} (hX : w732326 a X) (hab : a ≤ b) : w732326 b X := fun i j => (hX i j).trans hab

theorem w319814 (X : w427199 n K) : w732326 (∑ i, ∑ j, ‖X i j‖) X := fun i j =>
  (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem w091009 (X : w427199 n K) : 0 ≤ ∑ i, ∑ j, ‖X i j‖ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem w942515 (w : Fin n → ℤ) {c : ℝ} {M : w427199 n K} (hc : 0 ≤ c) (hM : w732326 c M) : w732326 c (w240244 w M) := fun a b => by
  simp only [w240244, of_apply]
  split_ifs with h
  · exact hM a b
  · simpa using hc

theorem w011306 {ι : Type} (s : Finset ι) (c : ι → ℝ) (X : ι → w427199 n K) (h : ∀ i ∈ s, w732326 (c i) (X i)) :
    w732326 (∑ i ∈ s, c i) (∑ i ∈ s, X i) := fun a b => by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi a b)

theorem w637511 {F : Type} [Field F] (A : w427199 n F) (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly A
  rw [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3
  exact h3

theorem w290508 [CharZero K] (A : w427199 n K) (hA : A ^ n = 0) : ∃ w110973 : ℝ, 0 ≤ w110973 ∧ ∀ (R : ℝ) (s : K), 1 ≤ R →
    ‖s‖ ≤ R → w732326 (w110973 * R ^ n) (IsNilpotent.exp (s • A)) := by
  let c : ℕ → ℝ := fun i => ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * ∑ p, ∑ q, ‖(A ^ i) p q‖
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (norm_nonneg _) (w091009 _)
  refine ⟨∑ i ∈ Finset.range n, c i, Finset.sum_nonneg fun i _ => hc i, fun R s hR hs => ?_⟩
  have hsn : (s • A) ^ n = 0 := by rw [smul_pow, hA, smul_zero]
  rw [IsNilpotent.exp_eq_sum hsn, Finset.sum_mul]
  refine w011306 _ _ _ fun i hi => ?_
  intro p q
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul, norm_mul, norm_mul, norm_pow]
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have h1 : ‖s‖ ^ i ≤ R ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hs i).trans (pow_le_pow_right₀ hR hi')
  have h2 : ‖(A ^ i) p q‖ ≤ ∑ p, ∑ q, ‖(A ^ i) p q‖ := w319814 _ p q
  calc ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (‖s‖ ^ i * ‖(A ^ i) p q‖)
      ≤ ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (R ^ n * ∑ p, ∑ q, ‖(A ^ i) p q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _))
          (norm_nonneg _)
    _ = c i * R ^ n := by simp only [c]; ring

theorem w869401 (w : Fin n → ℤ) (t : K) (ht : t ≠ 0) (w038255 : ‖t‖ ≤ 1) (M : w427199 n K) (w974735 : w398542 w M) (c : ℝ)
    (hc : w732326 c M) (m : ℕ) :
    w732326 (‖t‖ ^ m * c) (diagonal (fun b => (t ^ (w b)) ^ m) * M * diagonal (fun b => ((t ^ (w b)) ^ m)⁻¹) -
      w240244 w M) := by
  intro a b
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a b)
  have hm0 : 0 ≤ ‖t‖ ^ m * c := mul_nonneg (pow_nonneg (norm_nonneg _) _) hc0
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, w240244, of_apply]
  rcases lt_trichotomy (w a) (w b) with hab | hab | hab
  · rw [w253122 hab.ne, w974735 a b hab]; simpa using hm0
  · rw [w367335 hab, hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ ht)), one_mul,
      sub_self, norm_zero]
    exact hm0
  · rw [w253122 hab.ne']
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
    have e : (t ^ w a) ^ m * M a b * ((t ^ w b) ^ m)⁻¹ = (t ^ (k + 1)) ^ m * M a b := by
      rw [hk, zpow_add₀ ht, zpow_natCast, mul_pow]
      field_simp [pow_ne_zero m (zpow_ne_zero (w b) ht)]
    rw [e, sub_zero, norm_mul, norm_pow, norm_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) w038255 (Nat.le_mul_of_pos_left m (Nat.succ_pos k)))
      (hc a b) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

end

section
variable {n : ℕ} (L : w148367 n)

theorem w300484 {l : ℕ} [Fact l.Prime] (h Z : w295602 n ℚ_[l]) (𝔰 : Submodule ℚ_[l] (w295602 n ℚ_[l])) (T lam : w427199 n ℚ_[l])
    (e : ℕ) (he : 0 < e) {Q w786328 : w427199 n ℚ_[l]} (hQ : Q * w786328 = 1) (hQ' : w786328 * Q = 1) (w : Fin n → ℤ)
    (hD : w786328 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]))
    (hL : w786328 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b)) (w605702 : w920443 L lam)
    (hT : v298013 L T) (w112154 : T *ᵥ h = h) (hTs : ∀ a ∈ 𝔰, T *ᵥ a = a) (w512847 : Z ∈ 𝔰)
    (w104329 : IsNilpotent (ad L ℚ_[l] Z)) :
    ∃ C : ℝ, ∀ ϑ : w427199 n ℚ_[l], v298013 L ϑ → w732326 1 ϑ → w732326 1 ϑ⁻¹ → ϑ ∈ w316516 hQ hQ' w 𝔰 →
      ϑ⁻¹ ∈ w316516 hQ hQ' w 𝔰 → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ (l : ℝ) ^ B →
      w732326 C ((IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ) * T *
        (IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ)⁻¹) := by
  set t : ℚ_[l] := (l : ℚ_[l]) ^ e with w709570
  have w239942 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have w308160 : (0 : ℝ) < l := zero_lt_one.trans w239942
  have hnl : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  have hnt : ‖t‖ = ((l : ℝ)⁻¹) ^ e := by rw [w709570, norm_pow, hnl]
  have w846707 : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have w018517 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ w239942
  have w038255 : ‖t‖ < 1 := by rw [hnt]; exact pow_lt_one₀ (inv_nonneg.2 w308160.le) w018517 he.ne'
  have w326185 : ‖t‖ ≤ (l : ℝ)⁻¹ := by
    rw [hnt]; exact pow_le_of_le_one (inv_nonneg.2 w308160.le) w018517.le he.ne'
  have w039027 : T * ad L ℚ_[l] h = ad L ℚ_[l] h * T := by have := hT.2 h; rwa [w112154] at this
  have w966369 : ∀ a b, w a ≠ w b → (w786328 * T * Q) a b = 0 := by
    intro a b hab
    have e1 := congrArg (fun X => w786328 * X * Q) w039027
    simp only [w890889 hQ, hD] at e1
    have e2 := congrFun (congrFun e1 a) b
    simp only [mul_diagonal, diagonal_mul] at e2
    have h0 : ((w a : ℚ_[l]) - w b) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hab
    have w694113 : ((w a : ℚ_[l]) - w b) * (w786328 * T * Q) a b = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 w694113).resolve_left h0
  have w488815 : w398542 w (w786328 * T * Q) := fun a b hab => w966369 a b hab.ne
  have w471462 : w240244 w (w786328 * T * Q) = w786328 * T * Q := by
    ext a b; simp only [w240244, of_apply]
    split_ifs with hab
    · rfl
    · exact (w966369 a b hab).symm
  obtain ⟨w110973, hCE, hE⟩ := w290508 (ad L ℚ_[l] Z) (w637511 _ w104329)
  have w645461 := w091009 Q
  have w858379 := w091009 w786328
  have w251034 := w091009 T
  set w430135 := ∑ i, ∑ j, ‖Q i j‖
  set w395143 := ∑ i, ∑ j, ‖w786328 i j‖
  set w908345 := ∑ i, ∑ j, ‖T i j‖
  have hc1 : 0 ≤ (n : ℝ) * (n * (n * (w395143 * 1) * w908345) * 1) :=
    w537647 (w537647 (w537647 w858379 zero_le_one) w251034) zero_le_one
  set w234395 : ℝ := (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (w395143 * 1) * w908345) * 1) * w430135)
  have w797787 : 0 ≤ w234395 := w537647 hc1 w645461
  set K1 : ℝ := (n : ℝ) * ((n : ℝ) * (w430135 * w234395) * w395143)
  have hK1 : 0 ≤ K1 := w537647 (w537647 w645461 w797787) w858379
  refine ⟨K1 + (n : ℝ) * ((n : ℝ) * (w110973 * K1) * w110973), ?_⟩
  intro ϑ w370961 hb1 hb2 w237722 w384045 B s hs
  set R : ℝ := (l : ℝ) ^ B with w726349
  have hR : 1 ≤ R := one_le_pow₀ w239942.le
  set m := 2 * n * B with hm
  set A := ad L ℚ_[l] Z
  have hAn : A ^ n = 0 := w637511 _ w104329
  have hnil : IsNilpotent (s • A) := ⟨n, by rw [smul_pow, hAn, smul_zero]⟩
  set E := IsNilpotent.exp (s • A)
  set E' := IsNilpotent.exp (-(s • A))
  have w004449 : E * E' = 1 := IsNilpotent.exp_mul_exp_neg_self hnil
  have w148147 : w732326 (w110973 * R ^ n) E := hE R s hR hs
  have w201242 : w732326 (w110973 * R ^ n) E' := by
    show w732326 _ (IsNilpotent.exp (-(s • A)))
    rw [← neg_smul]; exact hE R (-s) hR (by rwa [norm_neg])
  have w040614 : IsUnit ϑ.det := (Matrix.isUnit_iff_isUnit_det ϑ).1 w370961.1
  have w021293 : ϑ * ϑ⁻¹ = 1 := Matrix.mul_nonsing_inv ϑ w040614
  have w717500 : ϑ⁻¹ * ϑ = 1 := Matrix.nonsing_inv_mul ϑ w040614
  set d : Fin n → ℚ_[l] := fun b => t ^ (w b) with hd
  have w579870 : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ w846707
  have w822890 : lam = Q * diagonal d * w786328 := by rw [← hL, w231027 hQ]
  have w895817 : ∀ D1 D2 : Fin n → ℚ_[l], Q * diagonal D1 * w786328 * (Q * diagonal D2 * w786328) = Q * diagonal (D1 * D2) * w786328 := by
    intro D1 D2
    rw [show Q * diagonal D1 * w786328 * (Q * diagonal D2 * w786328) = Q * (diagonal D1 * (w786328 * Q) * diagonal D2) * w786328 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have w462571 : lam ^ m = Q * diagonal (fun b => d b ^ m) * w786328 := by
    induction m with
    | zero => simp [hQ]
    | succ k ih =>
      rw [pow_succ, ih, w822890, w895817]
      have w033666 : ((fun b => d b ^ k) * d) = fun b => d b ^ (k + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [w033666]
  set Λ := Q * diagonal (fun b => (d b ^ m)⁻¹) * w786328
  have h1 : lam ^ m * Λ = 1 := by
    rw [w462571, w895817]
    have w574061 : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : ℚ_[l]) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (w579870 b))
    rw [w574061, diagonal_one, mul_one, hQ]
  have w549444 : (E * lam ^ m * ϑ)⁻¹ = ϑ⁻¹ * (Λ * E') := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv w004449]
  rw [w549444]
  set Y := ϑ * T * ϑ⁻¹ with w850221
  have e1 : E * lam ^ m * ϑ * T * (ϑ⁻¹ * (Λ * E')) = E * (lam ^ m * Y * Λ) * E' := by
    simp only [w850221, mul_assoc]
  rw [e1]
  have w128883 : w920443 L ϑ := w370961.2
  have w158783 : w920443 L ϑ⁻¹ := w530737 L w128883 w021293 w717500
  have w186063 : w920443 L Y := w267911 L (w267911 L w128883 hT.2) w158783
  have w896762 : w786328 * Y * Q = (w786328 * ϑ * Q) * (w786328 * T * Q) * (w786328 * ϑ⁻¹ * Q) := by
    simp only [w850221, w890889 hQ]
  have w057959 : w398542 w (w786328 * Y * Q) := by
    rw [w896762]; exact w884912 (w884912 w237722.1 w488815) w384045.1
  set w279962 := Q * w240244 w (w786328 * Y * Q) * w786328 with w143755
  have w579236 : w920443 L w279962 := w689817 L hQ hQ' w t w846707 w038255 lam hL w605702 Y w186063 w057959
  set z := Q * w240244 w (w786328 * ϑ * Q) * w786328
  set z' := Q * w240244 w (w786328 * ϑ⁻¹ * Q) * w786328
  have w234304 : w279962 = z * T * z' := by
    have w727708 : z * T * z' = Q * (w240244 w (w786328 * ϑ * Q) * (w786328 * T * Q) * w240244 w (w786328 * ϑ⁻¹ * Q)) * w786328 := by
      simp only [z, z', mul_assoc]
    rw [w727708, w143755, w896762, w310889 (w884912 w237722.1 w488815) w384045.1, w310889 w237722.1 w488815, w471462]
  have w808970 : z * z' = 1 := by
    have w586233 : z * z' = Q * (w240244 w (w786328 * ϑ * Q) * w240244 w (w786328 * ϑ⁻¹ * Q)) * w786328 := by
      calc z * z' = Q * w240244 w (w786328 * ϑ * Q) * (w786328 * Q) * w240244 w (w786328 * ϑ⁻¹ * Q) * w786328 := by
            simp only [z, z', mul_assoc]
        _ = _ := by rw [hQ', mul_one]; simp only [mul_assoc]
    have w734877 := w835718 w (1 : ℚ_[l])
    rw [one_smul] at w734877
    rw [w586233, ← w310889 w237722.1 w384045.1, ← w890889 hQ, w021293, mul_one, hQ', w734877, mul_one, hQ]
  have w418411 : w279962 *ᵥ Z = Z := by
    have w064906 : z' *ᵥ Z ∈ 𝔰 := w384045.2 Z w512847
    rw [w234304, ← mulVec_mulVec, ← mulVec_mulVec, hTs _ w064906, mulVec_mulVec, w808970, one_mulVec]
  have hcomm : Commute w279962 A := by
    show w279962 * A = A * w279962
    rw [w579236 Z, w418411]
  have w097519 : Commute w279962 E := by
    show Commute w279962 (IsNilpotent.exp (s • A))
    rw [IsNilpotent.exp_eq_sum (k := n) (by rw [smul_pow, hAn, smul_zero])]
    exact Commute.sum_right _ _ _ fun i _ => ((hcomm.smul_right s).pow_right i).smul_right _
  set w320677 := lam ^ m * Y * Λ with w516867
  have hXm : w320677 = w279962 + Q * (w786328 * w320677 * Q - w240244 w (w786328 * Y * Q)) * w786328 := by
    rw [mul_sub, sub_mul, w231027 hQ]; exact (add_sub_cancel _ _).symm
  have hsplit : E * w320677 * E' = w279962 + E * (Q * (w786328 * w320677 * Q - w240244 w (w786328 * Y * Q)) * w786328) * E' := by
    conv_lhs => rw [hXm]
    rw [mul_add, add_mul, ← w097519.eq, mul_assoc w279962, w004449, mul_one]
  rw [hsplit]
  have w181331 : w732326 w234395 (w786328 * Y * Q) := by
    rw [show w786328 * Y * Q = w786328 * ϑ * T * ϑ⁻¹ * Q by simp only [w850221, mul_assoc]]
    exact w739097 hc1 (w739097 (w537647 (w537647 w858379 zero_le_one) w251034)
      (w739097 (w537647 w858379 zero_le_one) (w739097 w858379 (w319814 w786328) hb1) (w319814 T)) hb2) (w319814 Q)
  have w883921 : w732326 K1 w279962 :=
    w739097 (w537647 w645461 w797787) (w739097 w645461 (w319814 Q) (w942515 w w797787 w181331)) (w319814 w786328)
  have w401770 : 0 ≤ ‖t‖ ^ m := pow_nonneg (norm_nonneg _) _
  have hpr : w786328 * w320677 * Q = diagonal (fun b => d b ^ m) * (w786328 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    rw [w516867, w890889 hQ, w890889 hQ, w462571, w384302 hQ', w384302 hQ']
  have w826361 : w732326 (‖t‖ ^ m * w234395) (w786328 * w320677 * Q - w240244 w (w786328 * Y * Q)) := by
    rw [hpr]; exact w869401 w t w846707 w038255.le _ w057959 w234395 w181331 m
  have w703229 := w739097 (w537647 w645461 (mul_nonneg w401770 w797787)) (w739097 w645461 (w319814 Q) w826361) (w319814 w786328)
  have w547309 : 0 ≤ (n : ℝ) * ((n : ℝ) * (w430135 * (‖t‖ ^ m * w234395)) * w395143) :=
    w537647 (w537647 w645461 (mul_nonneg w401770 w797787)) w858379
  have w683021 : 0 ≤ w110973 * R ^ n := mul_nonneg hCE (pow_nonneg (zero_le_one.trans hR) _)
  have w499430 := w739097 (w537647 w683021 w547309) (w739097 w683021 w148147 w703229) w201242
  refine w526268 (w365288 w883921 w499430) (add_le_add le_rfl ?_)
  have w181890 : R ^ n * R ^ n = (l : ℝ) ^ m := by
    rw [w726349, ← pow_mul, ← pow_add, hm]; congr 1; ring
  have hρ : ‖t‖ ^ m * (R ^ n * R ^ n) ≤ 1 := by
    rw [w181890]
    calc ‖t‖ ^ m * (l : ℝ) ^ m ≤ ((l : ℝ)⁻¹) ^ m * (l : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) w326185 m) (pow_nonneg w308160.le _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ w308160.ne', one_pow]
  have hfac : 0 ≤ (n : ℝ) * ((n : ℝ) * (w110973 * K1) * w110973) := w537647 (w537647 hCE hK1) hCE
  calc (n : ℝ) * ((n : ℝ) * (w110973 * R ^ n * ((n : ℝ) * ((n : ℝ) * (w430135 * (‖t‖ ^ m * w234395)) * w395143))) * (w110973 * R ^ n))
      = (n : ℝ) * ((n : ℝ) * (w110973 * K1) * w110973) * (‖t‖ ^ m * (R ^ n * R ^ n)) := by simp only [K1]; ring
    _ ≤ (n : ℝ) * ((n : ℝ) * (w110973 * K1) * w110973) * 1 := mul_le_mul_of_nonneg_left hρ hfac
    _ = _ := mul_one _

end

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K]

theorem w162874 {Q w786328 : w427199 n K} (hQ : Q * w786328 = 1) (hQ' : w786328 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (w295602 n K)) (X : w427199 n K) :
    X ∈ w316516 hQ hQ' w s ↔ (w398542 w (w786328 * X * Q) ∧ ∀ v ∈ s, (Q * w240244 w (w786328 * X * Q) * w786328) *ᵥ v ∈ s) :=
  Iff.rfl

theorem w320340 {Q w786328 : w427199 n K} (hQ : Q * w786328 = 1) (hQ' : w786328 * Q = 1) (w : Fin n → ℤ) (h : w295602 n K)
    (hD : w786328 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (w295602 n K)) (x : w295602 n K)
    (hx : ad L K h *ᵥ x = ((0 : ℤ) : K) • x) (hxn : ∀ b ∈ s, ad L K b *ᵥ x ∈ s) :
    ad L K x ∈ w316516 hQ hQ' w s := by
  have w795580 := w091927 L hQ w h hD 0 x hx
  have hm : w240244 w (w786328 * ad L K x * Q) = w786328 * ad L K x * Q := by
    ext a b; simp only [w240244, of_apply]
    split_ifs with hab
    · rfl
    · by_contra w713276
      exact hab (by have := w795580 a b (Ne.symm w713276); omega)
  rw [w162874]
  refine ⟨fun a b hab => ?_, fun v w573381 => ?_⟩
  · by_contra w713276
    have := w795580 a b w713276
    omega
  · rw [hm, w231027 hQ, w581521.L.w605519]
    exact s.neg_mem (hxn v w573381)

theorem w920949 {Q w786328 : w427199 n K} (hQ : Q * w786328 = 1) (hQ' : w786328 * Q = 1) (w : Fin n → ℤ) (h : w295602 n K)
    (hD : w786328 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (w295602 n K)) (i : ℤ) (hi : 0 < i)
    (x : w295602 n K) (hx : ad L K h *ᵥ x = (i : K) • x) : ad L K x ∈ w316516 hQ hQ' w s := by
  have w795580 := w091927 L hQ w h hD i x hx
  have hm : w240244 w (w786328 * ad L K x * Q) = 0 := by
    ext a b; simp only [w240244, of_apply, Matrix.zero_apply]
    split_ifs with hab
    · by_contra w713276
      have := w795580 a b w713276
      omega
    · rfl
  rw [w162874]
  refine ⟨fun a b hab => ?_, fun v _ => ?_⟩
  · by_contra w713276
    have := w795580 a b w713276
    omega
  · rw [hm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]
    exact s.zero_mem

end

theorem w497584 : w631695 := by
  intro n L l _ h Z 𝔰 T lam e he hfx w605702 hT hTs w512847 w104329
  obtain ⟨v, w, hw⟩ := w064027 L h hfx
  have w573381 : ∀ b, ad L ℚ_[l] h *ᵥ v b = (w b : ℚ_[l]) • v b := fun b => Module.End.mem_eigenspace_iff.1 (hw b)
  obtain ⟨Q, w786328, hQ, hQ', hcol⟩ := w800845 v
  have hD : w786328 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]) :=
    w951925 hQ' _ _ fun b => by rw [hcol]; exact w573381 b
  have hlv : ∀ b, lam *ᵥ v b = ((l : ℚ_[l]) ^ e) ^ (w b) • v b := fun b => w605702 (w b) (v b) (hw b)
  have hL : w786328 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b) :=
    w951925 hQ' _ _ fun b => by rw [hcol]; exact hlv b
  have w739639 : w920443 L lam :=
    w431607 L v w h w573381 _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) lam hlv
  have w112154 : T *ᵥ h = h := hTs h (Set.mem_insert _ _)
  have w258480 : ∀ a ∈ 𝔰, T *ᵥ a = a := fun a ha => hTs a (Set.mem_insert_of_mem _ ha)
  obtain ⟨C, hC⟩ := w300484 L h Z 𝔰 T lam e he hQ hQ' w hD hL w739639 hT w112154 w258480 w512847 w104329
  have hS : (wt L h 0 ⊓ w831843 L 𝔰 ⊔ ⨆ i > 0, wt L h i) ≤
      (Subalgebra.toSubmodule (w316516 hQ hQ' w 𝔰)).comap (w581521.L.w447472 L ℚ_[l]) := by
    refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · intro x hx
      rw [Submodule.mem_inf] at hx
      have hx0 : ad L ℚ_[l] h *ᵥ x = ((0 : ℤ) : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx.1
      have hxn : ∀ b ∈ 𝔰, ad L ℚ_[l] b *ᵥ x ∈ 𝔰 := by
        intro b hb
        have h2 := hx.2
        simp only [w831843, Submodule.mem_iInf] at h2
        exact h2 b hb
      show w581521.L.w447472 L ℚ_[l] x ∈ w316516 hQ hQ' w 𝔰
      rw [← w581521.L.w945512]
      exact w320340 L hQ hQ' w h hD 𝔰 x hx0 hxn
    · intro x hx
      have hxi : ad L ℚ_[l] h *ᵥ x = (i : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx
      show w581521.L.w447472 L ℚ_[l] x ∈ w316516 hQ hQ' w 𝔰
      rw [← w581521.L.w945512]
      exact w920949 L hQ hQ' w h hD 𝔰 i hi x hxi
  have hsub : Algebra.adjoin ℚ_[l] (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ w831843 L 𝔰 ⊔ ⨆ i > 0, wt L h i)) ≤
      w316516 hQ hQ' w 𝔰 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h3 := hS hx
    rw [Submodule.mem_comap, ← w581521.L.w945512] at h3
    exact h3
  refine ⟨C, fun ϑ hK hadj B s hs => ?_⟩
  exact hC ϑ hK.1 hK.2.1 hK.2.2 (hsub (hadj ϑ (Set.mem_insert _ _)))
    (hsub (hadj ϑ⁻¹ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) B s (by exact_mod_cast hs)

end w581521.E7
