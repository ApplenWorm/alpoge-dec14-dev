import P.M31849
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w753068
open Matrix NumberField
open L (w954675 w605519 w891079 w003932 w804354 w846479)
open E (w870640)
open w926680 (w871141)

section
variable {n m : ℕ} {L : w148367 n} {L₁ : w148367 m} {K K' : Type} [Field K] [Field K'] {v : Val K} {r s : ℝ} {ι κ μ : Type}
theorem w231635 [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
section
variable {F : Type} [FunLike F K K'] [RingHomClass F K K'] (f : F)
theorem w471523 [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ μ K) : (A * B).map f = A.map f * B.map f :=
  Matrix.ext fun i j => by simp [mul_apply, map_sum]
theorem w828134 [Fintype κ] (A : Matrix ι κ K) (x : κ → K) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem w547636 (A B : Matrix ι κ K) : (A - B).map f = A.map f - B.map f := Matrix.ext fun i j => by simp
theorem w387720 [DecidableEq κ] : (1 : Matrix κ κ K).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem w496204 (t : Finset μ) (A : μ → Matrix ι κ K) : (∑ i ∈ t, A i).map f = ∑ i ∈ t, (A i).map f :=
  Matrix.ext fun i j => by simp [Matrix.sum_apply, map_sum]
theorem v767815 [Fintype κ] (A : Matrix κ κ K) : f A.trace = (A.map f).trace := by simp [trace, map_sum]
theorem w600122 (x : w295602 n K) : (ad L K x).map f = ad L K' (f ∘ x) := Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
end
theorem v249343 [Fintype κ] (f : K →+* K') {A : Matrix ι κ K} {C : Matrix μ κ K} (h : ∀ y, A *ᵥ y = 0 → C *ᵥ y = 0) {y : κ → K'}
    (a : A.map f *ᵥ y = 0) : C.map f *ᵥ y = 0 := by
  let _ := f.toAlgebra
  have e : ∀ (φ : K' →ₗ[K] K) (x : κ → K), φ ((f ∘ x) ⬝ᵥ y) = x ⬝ᵥ (φ ∘ y) := fun φ x => by
    rw [dotProduct, map_sum]; exact Finset.sum_congr rfl fun j _ => φ.map_smul (x j) (y j)
  exact funext fun i => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => (e φ (C i)).trans
    (congrFun (h (φ ∘ y) (funext fun k => (e φ (A k)).symm.trans ((congrArg φ (congrFun a k)).trans φ.map_zero))) i)
variable {h y : w295602 n K} {i j : ℤ}
theorem w719129 : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by simp [wt, Module.End.mem_eigenspace_iff]
theorem w535509 (l : j ≤ i) (a : y ∈ wt L h j) : y ∈ lo L h i := le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j l a
theorem v164742 (V : Submodule K (w295602 n K)) (a : ∀ j ≤ i, ∀ y ∈ wt L h j, y ∈ V) : lo L h i ≤ V := iSup₂_le a
theorem w666560 {c : ℕ} (z : w873665 L c h) (V : Submodule K (w295602 n K)) (a : ∀ j, ∀ y ∈ wt L h j, y ∈ V) (y : w295602 n K) : y ∈ V :=
  (z.ge.trans (iSup₂_le fun j _ => a j)) trivial
theorem w396320 {h₁ : w295602 m K} {M : Matrix (Fin m) (Fin n) K} (e : M * ad L K h = ad L₁ K h₁ * M) (a : y ∈ lo L h i) :
    M *ᵥ y ∈ lo L₁ h₁ i := v164742 ((lo L₁ h₁ i).comap M.mulVecLin) (fun j l y b => w535509 l (w719129.2 (by
  rw [mulVecLin_apply, mulVec_mulVec, ← e, ← mulVec_mulVec, w719129.1 b, mulVec_smul]))) a
theorem w783559 (f : K →+* K') (a : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i := by
  let V : Submodule K (w295602 n K) := ⟨⟨⟨{y | f ∘ y ∈ lo L (f ∘ h) i}, fun {x y} a b =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_add (x k) (y k))).mpr (add_mem a b)⟩,
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_zero)).mpr (zero_mem _)⟩, fun c x a =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_mul c (x k))).mpr (Submodule.smul_mem _ (f c) a)⟩
  refine v164742 V (fun j l y b => w535509 l (w719129.2 ?_)) a
  rw [← w600122, ← w828134, w719129.1 b]; exact funext fun k => by simp
theorem w061318 {z : w427199 n K} (hz : z ∈ w481399 L K) (a : w295602 n K) : ad L K (z *ᵥ a) = z * ad L K a := w231635 fun y => by
  rw [w605519, mulVec_mulVec, ← hz, ← mulVec_mulVec, ← mulVec_mulVec, w605519 a, mulVec_neg]
theorem w543918 (σ : K ≃+* K) {z : w427199 n K} (hz : z ∈ w481399 L K) : z.map σ ∈ w481399 L K := fun x => by
  rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← w600122, ← w471523, ← w471523, hz]
theorem spec {c : ℕ} (z : w873665 L c h) {a : K} (m : a ∈ spectrum K (ad L K h)) : ∃ i : ℤ, a = i := by
  by_contra! e
  refine m (mulVec_surjective_iff_isUnit.1 (w666560 z (LinearMap.range (mulVecLin _)) fun j y b => ⟨(a - j)⁻¹ • y, ?_⟩))
  rw [mulVecLin_apply, mulVec_smul, sub_mulVec, w719129.1 b, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 (e j))]

structure w275744 (L : w148367 n) (L₁ : w148367 m) (J : Matrix (Fin m) (Fin n) K) (J' : Matrix (Fin n) (Fin m) K) (ε : w427199 n K) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ w481399 L₁ K
  e : ε ∈ w481399 L K
  f : ∀ a, ad L₁ K (J *ᵥ a) = J * ad L K a * J'
variable {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {ε : w427199 n K} (p : w275744 L L₁ J J' ε)
include p
theorem w275744.w039569 (y : w295602 m K) : J * ad L K (J' *ᵥ y) = ad L₁ K y * J := by
  have := congrArg (· * J) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, w061318 p.d, p.d y] at this
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, p.a, p.b, Matrix.mul_assoc, p.a, Matrix.mul_assoc, ← p.e, ← Matrix.mul_assoc, p.b,
    eq_comm] at this
theorem w275744.w905064 (y : w295602 m K) : J' * ad L₁ K y = ad L K (J' *ᵥ y) * J' := by
  have := congrArg (J' * ·) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, w061318 p.d, ← Matrix.mul_assoc, p.a, p.c] at this
  rwa [p.e, Matrix.mul_assoc, p.c] at this
theorem w275744.w825663 : Jᵀ * w825663 L₁ K = w825663 L K * J' := w231635 fun y => funext fun k => by
  have : ∀ a, a ⬝ᵥ (Jᵀ * w581521.w825663 L₁ K) *ᵥ y = a ⬝ᵥ (w581521.w825663 L K * J') *ᵥ y := fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w891079, w891079, p.f, Matrix.mul_assoc, p.w905064,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, p.a, ← p.e, ← w061318 p.e, mulVec_mulVec, p.c]
  simpa using this (Pi.single k 1)
theorem w275744.map (σ : K ≃+* K) : w275744 L L₁ (J.map σ) (J'.map σ) (ε.map σ) :=
  ⟨by rw [← w471523, p.a], by rw [← w471523, p.b], by rw [← w471523, p.c], w471523 σ J J' ▸ w543918 σ p.d, w543918 σ p.e, fun x => by
    rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← w828134, ← w600122, ← w600122, ← w471523, ← w471523, p.f]⟩
omit p

variable {T : Submodule K (w295602 n K)} (R : w288919 L T) {a : w295602 n K} (k : Fin R.m)
theorem w217106 (y : w295602 n K) : ∃ c : K, c • R.z k = R.π k *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
theorem w325698 {A B : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A *ᵥ a = B *ᵥ a) (q : ∀ k, A *ᵥ R.z k = B *ᵥ R.z k) : A = B :=
  w231635 fun y => by
    rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_add, p _ (R.dec y).1, mulVec_sum, mulVec_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => let ⟨c, e⟩ := w217106 R k y; by rw [← e, mulVec_smul, mulVec_smul, q])
theorem w138806 (m : a ∈ T) : ad L K a * R.π k = R.α k a • R.π k := w231635 fun y => by
  obtain ⟨c, e⟩ := w217106 R k y
  rw [← mulVec_mulVec, smul_mulVec, ← e, mulVec_smul, ((R.w648953 a m).2 k).1, smul_comm]
theorem w025120 (m : a ∈ T) : R.π k * ad L K a = R.α k a • R.π k := w325698 R
  (fun b q => by rw [← mulVec_mulVec, smul_mulVec, (R.w648953 a m).1 b q, (R.w314679 k).2.2.2 b q, mulVec_zero, smul_zero]) fun j => by
    rw [← mulVec_mulVec, smul_mulVec, ((R.w648953 a m).2 j).1, mulVec_smul]
    obtain rfl | e := eq_or_ne k j
    exacts [rfl, by rw [(R.w314679 j).2.2.1 k e, smul_zero, smul_zero]]
theorem v956924 : R.π k * R.π k = R.π k := w231635 fun y => by
  obtain ⟨c, e⟩ := w217106 R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, (R.w314679 k).2.1]
theorem w894294 (y : w295602 n K) : (1 - ∑ k, R.π k) *ᵥ y ∈ T := by
  rw [sub_mulVec, one_mulVec, sum_mulVec]; exact (R.dec y).1
theorem w226395 (m : a ∈ T) : (1 - ∑ k, R.π k) *ᵥ a = a := by
  rw [sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_zero fun k _ => (R.w314679 k).2.2.2 a m, sub_zero]
theorem w504481 : (1 - ∑ k, R.π k) * R.π k = 0 := w231635 fun y => by
  obtain ⟨c, e⟩ := w217106 R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single k
    (fun j _ q => (R.w314679 k).2.2.1 j q) (by simp), (R.w314679 k).2.1, sub_self, smul_zero, zero_mulVec]
theorem w420254 (m : a ∈ T) (b : y ∈ wt L a i) (e : R.α k a ≠ i) : R.π k *ᵥ y = 0 := by
  have := congrArg (· *ᵥ y) (w025120 R k m)
  simp only [← mulVec_mulVec, w719129.1 b, mulVec_smul, smul_mulVec] at this
  exact (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this.symm))).resolve_left (sub_ne_zero.2 e)
theorem w511838 {c : ℕ} (m : a ∈ T) (z : w873665 L c a) : ∃ i : ℤ, R.α k a = i := by
  by_contra! e
  exact (R.w314679 k).1 ((R.w314679 k).2.1.symm.trans (w666560 z (LinearMap.ker (R.π k).mulVecLin) (fun j y b => w420254 R k m b (e j)) _))
theorem w893947 : R.w571971 (R.w571971 k) = k := R.inj _ _ fun a m => by rw [((R.w648953 a m).2 (R.w571971 k)).2, ((R.w648953 a m).2 k).2, neg_neg]
variable [CharZero K]
theorem w460438 (m : a ∈ T) (z : R.z k ∈ lo L (-a) (-1)) (b : y ∈ lo L a 0) : R.π k *ᵥ y = 0 :=
  v164742 (LinearMap.ker (R.π k).mulVecLin) (fun i l y b => w420254 R k m b fun e => (R.w314679 k).1 ((R.w314679 k).2.1.symm.trans
    (v164742 (LinearMap.ker (R.π k).mulVecLin) (fun j l' y b => w420254 R k (neg_mem m) b fun e' => by
      rw [map_neg, e] at e'; norm_cast at e'; omega) z))) b
theorem v407508 {A : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A * ad L K a = R.α k a • A) : A = A * R.π k := by
  have q : ∀ a ∈ T, ∀ y, A *ᵥ ad L K a *ᵥ y = R.α k a • A *ᵥ y := fun a m y => by rw [mulVec_mulVec, p a m, smul_mulVec]
  refine w325698 R (fun b m => ?_) fun j => ?_
  · have := q _ (R.co k).1 b
    rw [(R.w648953 _ (R.co k).1).1 b m, ((R.co k).2.2 k).1, (R.co k).2.1, mulVec_zero, eq_comm, smul_eq_zero] at this
    rw [← mulVec_mulVec, (R.w314679 k).2.2.2 b m, mulVec_zero, this.resolve_left (by norm_num)]
  · obtain rfl | e := eq_or_ne k j
    · rw [← mulVec_mulVec, (R.w314679 k).2.1]
    · obtain ⟨a, m, w⟩ : ∃ a ∈ T, R.α j a - R.α k a ≠ 0 := by
        by_contra! w
        exact e (R.inj _ _ fun a m => (sub_eq_zero.1 (w a m)).symm)
      have := q a m (R.z j)
      rw [((R.w648953 a m).2 j).1, mulVec_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
      rw [← mulVec_mulVec, (R.w314679 j).2.2.1 k e, mulVec_zero, this.resolve_left w]
theorem w006948 : (R.π (R.w571971 k))ᵀ * w825663 L K = w825663 L K * R.π k := by
  have p : ∀ k, (R.π (R.w571971 k))ᵀ * w825663 L K = (R.π (R.w571971 k))ᵀ * w825663 L K * R.π k := fun k => v407508 R k fun a m => by
    rw [Matrix.mul_assoc, ← neg_neg (w825663 L K * _), ← w003932, mul_neg, ← Matrix.mul_assoc, ← transpose_mul, w138806 R _ m,
      ((R.w648953 a m).2 k).2, transpose_smul, smul_mul_assoc, neg_smul, neg_neg]
  have := congrArg transpose (p (R.w571971 k))
  simp only [w893947, transpose_mul, transpose_transpose, w804354] at this
  rw [this, p k, Matrix.mul_assoc]
theorem w371712 (z : ε ∈ w481399 L K) : R.π k * ε * R.π k = R.π k * ε := (v407508 R k fun a m => by
  rw [Matrix.mul_assoc, z, ← Matrix.mul_assoc, w025120 R k m, smul_mul_assoc]).symm
include R in
theorem w607510 (z : ε ∈ w481399 L K) (m : a ∈ T) : ε *ᵥ a ∈ T := by
  have := (R.dec (ε *ᵥ a)).1
  rwa [Finset.sum_eq_zero fun k _ => by
    rw [mulVec_mulVec, ← w371712 R k z, ← mulVec_mulVec, (R.w314679 k).2.2.2 a m, mulVec_zero], sub_zero] at this

omit [CharZero K]
theorem w502688 {x : ι → K} (a : v080436 v r x) (l : r ≤ s) : v080436 v s x := fun i => (a i).trans l
theorem w277820 {A : Matrix ι κ K} (a : w779333 v r A) (l : r ≤ s) : w779333 v s A := fun i j => (a i j).trans l
theorem w548899 {x y : ι → K} (a : v080436 v r x) (b : v080436 v r y) : v080436 v r (x - y) := by
  rw [sub_eq_add_neg]; exact v080436.add a fun i => by simpa using b i
theorem w137032 [Fintype ι] {π : ι → w427199 n K} (l : 1 ≤ r) (a : ∀ i, w779333 v r (π i)) : w779333 v r (1 - ∑ i, π i) := fun i =>
  w548899 (w277820 w770000 l i) fun j => by
    rw [Matrix.sum_apply]; exact v660036 _ (one_pos.le.trans l) fun k _ => a k i j
theorem w225939 {A : w427199 n K} (a : w779333 v r A) (l : 0 ≤ r) : v.ν A.trace ≤ r := v660036 _ l fun i _ => a i i
end
theorem w225675 (l : w682678) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem v596482 (l : w682678) : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.one_le
variable {ι κ : Type} {l : ℕ} [Fact l.Prime] (v : v921748 l) (σ : ℂ ≃+* ℂ)
theorem w378530 (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem w786225 {r : ℝ} {A : Matrix ι κ ℚ_[l]} (a : w779333 (w972854 l) r A) : w779333 v.toVal r (A.map v.κ) := fun i j => (v.nm _).trans_le (a i j)
theorem w106470 {n : ℕ} (g : w476069 n) : (w733344 l g).1.map v.κ = w871141 g.1 := Matrix.ext fun i j => map_ratCast v.κ _
theorem w085679 (A : Matrix ι κ ℚ) : (w871141 A).map σ = w871141 A := Matrix.ext fun i j => map_ratCast σ _
theorem w915113 {F : w870640} {A : Matrix ι κ ℂ} (a : w650035 F A) (e : w822690 F σ (.refl ℂ)) : A.map σ = A := Matrix.ext fun i j => e _ (a i j)
theorem w614080 (w075365 : w210422) (w : Val ℂ) {q q₁ : ℕ} {A : Matrix ι κ ℂ} (a : w789840 q A) (d : q ∣ q₁) (p : 0 < q₁) :
    w779333 w (w.ν q₁)⁻¹ (A.map σ) := fun i j => by
  obtain ⟨k, rfl⟩ := d
  have := (w075365 2).2.1 w _ (((a i j).nsmul k).map σ.toRingHom.toIntAlgHom)
  rw [inv_eq_one_div, le_div_iff₀ (w.ν.pos (Nat.cast_ne_zero.2 p.ne')), ← map_mul]
  convert this using 2
  simp; ring
theorem w210872 {n : ℕ} {U : w508236 n} {a : w295602 n ℂ} (h : a ∈ v015092 U) : σ ∘ a ∈ v015092 U :=
  L.w101330.2 fun φ => L.w101330.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
theorem w254877 {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q) (z : ε ∈ w481399 D.L ℂ) : w275744 D.L D₁.L b.J b.J' ε :=
  ⟨b.w403562.1, b.w403562.2.1, b.w403562.2.2.1, b.w403562.2.2.2.2.1, z, b.w403562.2.2.2.2.2.2⟩
theorem w936343 {D : w063846} {x : w295602 D.n ℝ} {𝔱 : w508236 D.n} {δ : w427199 D.n ℚ} {R : w288919 D.L (v015092 𝔱)} {F : w870640} {q : ℕ} (r : w816339 x δ R F q) :
    (1 - ∑ k, R.π k).map σ = 1 - ∑ k, R.π k := by
  have : (1 - ∑ k, R.π k) * (1 - ∑ k, R.π k).map σ = (1 - ∑ k, R.π k).map σ := w231635 fun y => by
    rw [show y = σ ∘ σ.symm ∘ y from funext fun k => by simp, ← mulVec_mulVec, ← w828134, w226395 R (w210872 σ (w894294 R _))]
  rw [← this, w547636, w387720, w496204, mul_sub, mul_one, Finset.mul_sum, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ => let ⟨j, e⟩ := (r.pr k).2.2.2.2.2 σ; by rw [e, w504481]
end w581521.w608183.w753068
