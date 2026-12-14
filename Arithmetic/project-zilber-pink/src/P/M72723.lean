import P.M45588
import P.M56325
import P.M17013

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w581521.L w581521.w260135 Polynomial
open Lie (w059037)
open scoped ComplexOrder
def w219439 (c c' : ℕ) (t : ℂ) : Prop := ∃ a : ℕ, a ≤ c' ∧ c * t = a
theorem w445323 {c c' d e : ℕ} {t : ℂ} (h : w219439 c c' (t * d)) (d0 : 0 < d) (d1 : d ≤ e) : w219439 (c * e.factorial) (c' * e.factorial) t := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨j, k⟩ := Nat.dvd_factorial d0 d1
  exact ⟨a * j, Nat.mul_le_mul a1 (k ▸ Nat.le_mul_of_pos_left j d0), by rw [k]; push_cast; linear_combination j * a2⟩
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c c' : ℕ}
theorem w369969 {s : Matrix ι ι ℂ} (h : ∀ (t : ℂ) v, v ≠ 0 → s *ᵥ v = t • v → w219439 c c' t) (c0 : 0 < c) :
    w219439 c (Fintype.card ι * c') s.trace := by
  have k : ∀ (t : ℂ) v, v ≠ 0 → ((c : ℂ) • s) *ᵥ v = t • v → ∃ a : ℕ, a ≤ c' ∧ (a : ℂ) = t := fun t v v0 e => by
    have w085608 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    obtain ⟨l, rfl⟩ : ∃ l, t = c * l := ⟨_, (mul_inv_cancel_left₀ w085608 t).symm⟩
    rw [smul_mulVec, mul_smul] at e
    exact (h l v v0 (smul_right_injective _ w085608 e)).imp fun a b => ⟨b.1, b.2.symm⟩
  obtain ⟨a, e⟩ := w888166 (Nat.castRingHom ℂ).rangeS.toAddSubmonoid fun t v a b => (k t v a b).imp fun _ c => c.2
  have := w345936 (r := c') fun t v a b => by obtain ⟨a', b', rfl⟩ := k t v a b; simpa using b'
  replace e : (a : ℂ) = _ := e
  rw [← e, Complex.norm_natCast] at this
  exact ⟨a, by exact_mod_cast this, by rw [e, trace_smul, smul_eq_mul]⟩
theorem w891789 {x : Matrix ι ι ℚ} (h : ∀ (t : ℂ) v, v ≠ 0 → w693447 ℂ x *ᵥ v = t • v → w219439 c c' t) (c0 : 0 < c)
    (n : ∀ w : Matrix ι ι ℚ, x * (x * w) = 0 → x * w = 0) (Γ : Subring ℚ) (m : x ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ c' → (a : ℚ)⁻¹ ∈ Γ) : ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ x * (1 - y * x) = 0 := by
  let S : Submonoid ℚ[X] :=
    { carrier := {p | ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ aeval x p = 1 - y * x}
      one_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
      mul_mem' := fun ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨y + y' - y * x * y', sub_mem (add_mem a a') (mul_mem (mul_mem a m) a'),
        sub_mem (add_mem b b') (mul_mem (mul_mem b (Algebra.self_mem_adjoin_singleton _ _)) b'), by
          rw [map_mul, e, e']; noncomm_ring⟩ }
  obtain ⟨p, p1, p2⟩ : ∃ p ∈ S, ∀ t, w219439 c c' t → aeval t (X * p) = 0 := by
    refine ⟨∏ a ∈ Finset.range (c' + 1), (1 - C ((c : ℚ) * (a : ℚ)⁻¹) * X), S.prod_mem fun a k =>
      ⟨algebraMap ℚ _ ((c : ℚ) * (a : ℚ)⁻¹), fun i j => ?_, algebraMap_mem _ _, by rw [map_sub, map_mul, aeval_C, aeval_X, map_one]⟩,
      fun t ⟨a, a1, a2⟩ => ?_⟩
    · rw [algebraMap_matrix_apply]; split_ifs
      exacts [Γ.mul_mem (natCast_mem Γ c) (u a (Nat.le_of_lt_succ (Finset.mem_range.1 k))), zero_mem _]
    rw [map_mul, aeval_X, map_prod]
    by_cases z : t = 0
    · rw [z, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le a1)) ?_)
    have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, map_inv₀, map_natCast, ← a2]; field_simp; ring
  obtain ⟨y, a, b, e⟩ := S.pow_mem p1 (Fintype.card ι)
  refine ⟨y, a, b, ?_⟩
  have := w482187 (X := w693447 ℂ x) (p := (X * p).map (algebraMap ℚ ℂ)) fun t v v0 k => by rw [eval_map_algebraMap, p2 t (h t v v0 k)]
  rw [← Polynomial.map_pow, aeval_map_algebraMap] at this
  replace this := (map_eq_zero_iff _ (Matrix.map_injective (algebraMap ℚ ℂ).injective)).1
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix x _).symm.trans this)
  rw [mul_pow, map_mul, e, aeval_X_pow] at this
  generalize 1 - y * x = w, Fintype.card ι = k at this
  induction k generalizing w with
  | zero => rw [pow_zero, one_mul] at this; rw [this, mul_zero]
  | succ k ih => exact n w (ih _ (by rw [← mul_assoc, ← pow_succ, this]))
end
variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n}
structure w239205 (U : w508236 D.n) {κ : Type} [Fintype κ] (x x' : κ → w295602 D.n ℂ) : Prop where
  m : ∀ j, x j ∈ v015092 U ∧ x' j ∈ v015092 U
  e : ∀ a ∈ v015092 U, ∑ j, (a ⬝ᵥ w825663 D.L ℂ *ᵥ x' j) • x j = a ∧ ∑ j, (a ⬝ᵥ w825663 D.L ℂ *ᵥ x j) • x' j = a
theorem w239205.w169351 {κ κ' N : Type} [Fintype κ] [Fintype κ'] [AddCommGroup N] [Module ℂ N] {x x' : κ → w295602 D.n ℂ} {u u' : κ' → w295602 D.n ℂ}
    (f : w239205 U x x') (g : w239205 U u u') (φ : w295602 D.n ℂ →ₗ[ℂ] w295602 D.n ℂ →ₗ[ℂ] N) {A B : w295602 D.n ℂ → w295602 D.n ℂ}
    (h : ∀ a ∈ v015092 U, A a ∈ v015092 U ∧ B a ∈ v015092 U) (k : ∀ a b, A a ⬝ᵥ w825663 D.L ℂ *ᵥ b = B b ⬝ᵥ w825663 D.L ℂ *ᵥ a) :
    ∑ j, φ (A (x j)) (x' j) = ∑ j, φ (u j) (B (u' j)) := by
  have h1 : ∀ j, φ (A (x j)) (x' j) = ∑ l, (A (x j) ⬝ᵥ w825663 D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun j => by
    conv_lhs => rw [← (g.e _ (h _ (f.m j).1).1).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ l, φ (u l) (B (u' l)) = ∑ j, (A (x j) ⬝ᵥ w825663 D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun l => by
    conv_lhs => rw [← (f.e _ (h _ (g.m l).2).2).2]
    simp only [map_sum, map_smul, k]
  simp only [h1, h2]; exact Finset.sum_comm
theorem w308451 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.v970510 U y) {W : Submodule ℂ (w295602 D.n ℂ)}
    (w : Lie.Sub D.L W) (s : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ W, τ ∘ x ∈ W) (p : ∀ x ∈ w398963 U ⊓ D.pp y, v337716 x ∈ W) : v015092 U ≤ W := by
  obtain ⟨U', u⟩ : ∃ U' : w508236 D.n, ∀ x, x ∈ U' ↔ v337716 (w729349 x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [w572096]; rfl⟩
  have d : W ≤ v015092 U' := v467982 fx s fun q a => by rw [← w572096] at a ⊢; exact w318149.2 (w663332 ((u q).2 a))
  refine w121806 fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => w318149.1 (d (p x a))) a)
  rw [← w412362, w807479]; exact w _ ((u x).1 a) _ ((u z).1 b)
def w228811 (n : ℕ) : w295602 n ℝ →ₗ[ℝ] w295602 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem w825843 (d : D.w107538 U = U) {M : Type} [AddCommGroup M] [Module ℂ M] (f : w295602 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M}
    (h : ∀ x ∈ v015092 U, ∀ z ∈ v015092 U, f (w059037 D.L ℂ x z) ∈ W) : ∀ x ∈ v015092 U, f x ∈ W := fun _ a =>
  w121806 (W := W.comap f) (fun x b => w910817 d (w228811 _) (W := W.comap f)
    (fun x b z c => (congrArg (f · ∈ W) (w807479 x z)).mpr (h _ (w318149.2 b) _ (w318149.2 c))) _ (w663332 b)) a
theorem w045160 (t : D.w496948 U y) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (R : w295602 D.n ℂ →ₗ[ℂ] Matrix ι κ ℂ)
    (R' : w295602 D.n ℂ →ₗ[ℂ] Matrix κ ι ℂ) {H : Matrix ι ι ℂ}
    (h : ∀ x ∈ w398963 U, (R (v337716 x))ᴴ * H = R' (v337716 (w178655 D.L y *ᵥ x))) : ∀ x ∈ v015092 U, ∃ z ∈ v015092 U, (R x)ᴴ * H = R' z := fun x b => by
  induction b using Submodule.span_induction with
  | mem _ b => obtain ⟨x, b, rfl⟩ := b; exact ⟨_, w318149.2 (w310131 t _ (w663332 b)), h _ (w663332 b)⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨Y, p, p'⟩ := p
    obtain ⟨Z, q, q'⟩ := q
    exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, Matrix.add_mul, p', q', map_add]⟩
  | smul c _ _ p =>
    obtain ⟨Y, p, p'⟩ := p
    exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, Matrix.smul_mul, p', map_smul]⟩
theorem w474397 (h : y ∈ D.X) (x : w295602 D.n ℝ) : (ad D.L ℝ x)ᵀ * D.w569409 y = -(D.w569409 y * ad D.L ℝ (w178655 D.L y *ᵥ x)) := by
  have w501625 := (w929834 h).1
  change _ * -(_ * w178655 D.L y) = -(-(_ * w178655 D.L y) * _)
  rw [mul_neg, ← mul_assoc, w003932, neg_mul, neg_mul, mul_assoc, mul_assoc, w582246 w501625, mulVec_mulVec, w310680 w501625, one_mulVec]
section
variable (t : D.w496948 U y) (d : D.w107538 U = U) {κ : Type} [Fintype κ] {x x' : κ → w295602 D.n ℂ} (f : w239205 U x x')
include f
theorem w239205.v253188 {a b : w295602 D.n ℂ} (m : a ∈ v015092 U) (m' : b ∈ v015092 U) (h : ∀ z ∈ v015092 U, a ⬝ᵥ w825663 D.L ℂ *ᵥ z = b ⬝ᵥ w825663 D.L ℂ *ᵥ z) :
    a = b := by
  rw [← (f.e a m).1, ← (f.e b m').1]; simp only [(f.e b m').1, h _ (f.m _).2]
include t d
theorem w282763 {I : Set (w295602 D.n ℂ)} (w674330 : I ⊆ v015092 U) (w399631 : ∀ z ∈ v015092 U, ∀ a ∈ I, ad D.L ℂ z *ᵥ a ∈ I)
    (w514551 : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0) {a : w295602 D.n ℂ} (m : a ∈ I) : a = 0 := by
  have p := w027060 (w929834 t.1).2
  obtain ⟨b, w747348, w583709⟩ := w045160 t (w447472 D.L ℂ) (-LinearMap.mulLeft ℂ (w499812 (D.w569409 y)) ∘ₗ w447472 D.L ℂ) (H := w499812 (D.w569409 y)) (fun x _ => by
    change (ad D.L ℂ _)ᴴ * _ = -(_ * ad D.L ℂ _)
    rw [w108612, w108612]
    exact (congrArg (· * _) (w903339 (ad D.L ℝ x))).trans (by rw [← map_mul, w474397 t.1, map_neg, map_mul]; rfl)) a (w674330 m)
  change (ad D.L ℂ a)ᴴ * _ = -(_ * ad D.L ℂ b) at w583709
  change (w499812 (D.w569409 y)).PosDef at p
  generalize w499812 (D.w569409 y) = H at p w583709
  have k : ∀ {A B : w427199 D.n ℂ} {u}, Aᴴ * H = -(H * B) → B *ᵥ A *ᵥ u = 0 → A *ᵥ u = 0 := fun e z => by_contra fun n =>
    (p.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, z]; simp)
  have w462446 : (ad D.L ℂ b)ᴴ * H = -(H * ad D.L ℂ a) := by
    simpa [p.1.eq, neg_eq_iff_eq_neg] using (congrArg conjTranspose w583709).symm
  refine f.v253188 (w674330 m) (zero_mem _) fun z c => ?_
  rw [zero_dotProduct]
  refine w825843 d ((dotProductBilin ℂ ℂ a) ∘ₗ (w825663 D.L ℂ).mulVecLin) (W := ⊥) (fun z c w _ => ?_) z c
  have : ad D.L ℂ a *ᵥ z = 0 := k w583709 (k w462446 (by
    rw [w605519 a z, mulVec_neg, mulVec_neg, w514551 a m _ (w399631 b w747348 _ (w399631 z c a m)), neg_zero]))
  change a ⬝ᵥ w825663 D.L ℂ *ᵥ ad D.L ℂ z *ᵥ w = 0
  rw [← neg_eq_zero, ← w519622, w605519, this]; simp
end
variable (U) in
def w688233 : Subalgebra ℂ (w427199 D.n ℂ) where
  carrier := {s | ∀ x ∈ v015092 U, s *ᵥ x ∈ v015092 U ∧ ∀ z ∈ v015092 U, s *ᵥ ad D.L ℂ z *ᵥ x = ad D.L ℂ z *ᵥ s *ᵥ x}
  mul_mem' a b x m := by
    simp only [← mulVec_mulVec]; exact ⟨(a _ (b x m).1).1, fun z c => by rw [(b x m).2 z c, (a _ (b x m).1).2 z c]⟩
  add_mem' a b x m := by
    simp only [add_mulVec, mulVec_add]; exact ⟨add_mem (a x m).1 (b x m).1, fun z c => by rw [(b x m).2 z c, (a x m).2 z c]⟩
  algebraMap_mem' c x m := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
    exact ⟨Submodule.smul_mem _ _ m, fun _ _ => trivial⟩
theorem w448881 {s : w427199 D.n ℂ} (h : s ∈ w688233 U) {x z : w295602 D.n ℂ} (a : x ∈ v015092 U) (b : z ∈ v015092 U) :
    ad D.L ℂ (s *ᵥ x) *ᵥ z = s *ᵥ ad D.L ℂ x *ᵥ z := by rw [w605519, ← (h x a).2 z b, w605519 x, mulVec_neg]
def v122270 (n : ℕ) := n ^ 5 * n.factorial ^ 2

variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.v970510 U y) (d : D.w107538 U = U) {a : w295602 D.n ℝ}
  (a1 : a ∈ w398963 U) (a2 : ∀ x ∈ w398963 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {x x' : κ → w295602 D.n ℂ} (f : w239205 U x x') {R : w295602 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  (r : ∀ x ∈ v015092 U, ∀ z ∈ v015092 U, R (w059037 D.L ℂ x z) = R x * R z - R z * R x)
include d t r in
theorem w069397 {ν : w295602 D.n ℂ} (m : ν ∈ v015092 U) (h : ∀ x ∈ v015092 U, w059037 D.L ℂ ν (w059037 D.L ℂ ν (w059037 D.L ℂ ν x)) = w059037 D.L ℂ ν x) :
    ∃ k : ℕ, k ≤ v122270 (Fintype.card ι) ∧ (Fintype.card ι).factorial ^ 2 * (R ν * R ν).trace = k ∧
      (k = 0 → ∀ (l : ℂ) v, v ≠ 0 → R ν *ᵥ v = l • v → l = 0) := by
  have s := w181186 t.1.2.1 ν m
  refine w417561 (𝒴 := R '' v015092 U) (w825843 d R (fun x b z c => Submodule.subset_span ?_) ν m) ?_
  · exact ⟨_, ⟨x, b, rfl⟩, _, ⟨z, c, rfl⟩, (r x b z c).symm⟩
  · rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
    rw [← r ν m x b, ← r ν m _ (s x b), ← r ν m _ (s _ (s x b)), h x b]
include fx t a1 a2 in
theorem v885041 {e : w427199 D.n ℂ} (e1 : e ∈ w688233 U) (e2 : e * e = e) {v : w295602 D.n ℂ} (v1 : v ∈ v015092 U) (v0 : e *ᵥ v ≠ 0) :
    ∃ ν ∈ v015092 U, e *ᵥ ν = ν ∧ (∀ x ∈ v015092 U, w059037 D.L ℂ ν (w059037 D.L ℂ ν (w059037 D.L ℂ ν x)) = w059037 D.L ℂ ν x) ∧
      ∃ x ∈ v015092 U, w059037 D.L ℂ ν x ≠ 0 := by
  have s := w181186 t.1.2.1
  have w032096 := Submodule.smul_mem _ I (w318149.2 a1)
  have a3 : ∀ z ∈ v015092 U, w059037 D.L ℂ (I • v337716 a) z = I • D.w046811 y *ᵥ z := fun z b => by
    rw [w059037, w758509, smul_mulVec]
    exact congrArg _ (w121806 (W := LinearMap.eqLocus (ad D.L ℂ (v337716 a)).mulVecLin (D.w046811 y).mulVecLin)
      (fun x b => (w807479 _ _).symm.trans ((congrArg v337716 (a2 _ (w663332 b))).trans (w807479 _ _))) b)
  have w915672 : ∀ x ∈ v015092 U, w059037 D.L ℂ (I • v337716 a) (w059037 D.L ℂ (I • v337716 a) (w059037 D.L ℂ (I • v337716 a) x)) = w059037 D.L ℂ (I • v337716 a) x := fun x b => by
    rw [a3 _ (s _ w032096 _ (s _ w032096 x b)), a3 _ (s _ w032096 x b), a3 x b, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, ← pow_three', w063846.w046811, w178239 (w929834 t.1.1), neg_mulVec]
    match_scalars; linear_combination -I * I_mul_I
  generalize I • v337716 a = μ at w032096 a3 w915672
  by_contra! z
  replace z : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ v015092 U, e *ᵥ (τ ∘ w059037 D.L ℂ μ x) = 0 := fun τ x b => by
    have m := w125576 τ w032096
    rw [w638486, w059037, ← w448881 e1 m (w125576 τ b)]
    refine z _ (e1 _ m).1 (by rw [mulVec_mulVec, e2]) (fun x b => ?_) _ (w125576 τ b)
    have := congrArg (τ ∘ ·) (w915672 _ (w125576 τ.symm b))
    simp only [w638486, show τ ∘ τ.symm ∘ x = x from funext fun _ => τ.apply_symm_apply _] at this
    have k : ∀ x ∈ v015092 U, w059037 D.L ℂ (e *ᵥ (τ ∘ μ)) (e *ᵥ x) = e *ᵥ w059037 D.L ℂ (τ ∘ μ) x := fun x b => by
      rw [w059037, w059037, w448881 e1 m (e1 x b).1, ← (e1 x b).2 _ m, mulVec_mulVec, e2]
    rw [show w059037 D.L ℂ _ x = e *ᵥ w059037 D.L ℂ (τ ∘ μ) x from w448881 e1 m b, k _ (s _ m x b), k _ (s _ m _ (s _ m x b)), this]
  let K : Submodule ℂ (w295602 D.n ℂ) :=
    { carrier := {x | x ∈ v015092 U ∧ ∀ τ : ℂ ≃+* ℂ, e *ᵥ (τ ∘ x) = 0}
      zero_mem' := ⟨zero_mem _, fun τ => by rw [show τ ∘ (0 : w295602 D.n ℂ) = 0 from funext fun _ => map_zero τ, mulVec_zero]⟩
      add_mem' := fun {x z} a b => ⟨add_mem a.1 b.1, fun τ => by
        rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, mulVec_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun c x a => ⟨Submodule.smul_mem _ _ a.1, fun τ => by
        rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, mulVec_smul, a.2, smul_zero]⟩ }
  refine v0 ((w308451 fx t (W := K) (fun x b w c => ⟨s x b.1 w c.1, fun τ => ?_⟩)
    (fun τ x b => ⟨w125576 τ b.1, fun τ' => b.2 (τ.trans τ')⟩) (fun x b => ⟨w318149.2 b.1, fun τ => ?_⟩) v1).2 (.refl ℂ))
  · rw [w638486, w059037, (e1 _ (w125576 τ c.1)).2 _ (w125576 τ b.1), c.2, mulVec_zero]
  · have o := Submodule.smul_mem _ I (w318149.2 (w922871 t.1.2.2 x b.1))
    rw [← z τ _ o, a3 _ o, mulVec_smul, w063846.w046811, w108612, ← w801708, w769347 t.1.1 b.2, smul_smul, I_mul_I,
      show v337716 (-x) = -v337716 x from funext fun _ => ofReal_neg _, neg_smul_neg, one_smul]
include fx t d a1 a2 f r
theorem w066701 : w219439 ((Fintype.card ι).factorial ^ 2 * (v122270 D.n).factorial)
    (D.n * (v122270 (Fintype.card ι) * D.n.factorial ^ 2 * (v122270 D.n).factorial)) (∑ j, R (x j) * R (x' j)).trace := by
  have w582664 := w181186 t.1.2.1
  obtain ⟨s, s1, s2⟩ : ∃ s : w427199 D.n ℂ, (∀ v, s *ᵥ v = ∑ j, (R (x j) * R v).trace • x' j) ∧
      s.trace = (∑ j, R (x j) * R (x' j)).trace := ⟨LinearMap.toMatrix' (∑ j, (traceLinearMap ι ℂ ℂ ∘ₗ
        LinearMap.mulLeft ℂ (R (x j)) ∘ₗ R).smulRight (x' j)), fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; simp, by
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']; simp [LinearMap.trace_smulRight]⟩
  have w942729 : ∀ v, s *ᵥ v ∈ v015092 U := fun v => s1 v ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (f.m j).2
  have sk : ∀ v, ∀ z ∈ v015092 U, (s *ᵥ v) ⬝ᵥ w825663 D.L ℂ *ᵥ z = (R z * R v).trace := fun v z c => by
    conv_rhs => rw [← (f.e z c).1]
    simp only [s1, sum_dotProduct, smul_dotProduct, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul,
      smul_eq_mul, w198395 z, mul_comm (trace _)]
  have sc : s ∈ w688233 U := fun v b => ⟨w942729 v, fun z c => f.v253188 (w942729 _) (w582664 z c _ (w942729 v)) fun w e => by
    rw [sk _ w e, w519622, sk v (ad D.L ℂ z *ᵥ w) (w582664 z c w e), show R (_ *ᵥ v) = _ from r z c v b, show R (_ *ᵥ w) = _ from r z c w e,
      ← w058865, ← trace_neg, ← neg_mul, neg_sub]⟩
  rw [← s2]
  simpa only [Fintype.card_fin] using w369969 (s := s) (c := (Fintype.card ι).factorial ^ 2 * (v122270 D.n).factorial)
    (c' := v122270 (Fintype.card ι) * D.n.factorial ^ 2 * (v122270 D.n).factorial) (fun l v v0 h => by
    by_cases w702372 : l = 0
    · exact ⟨0, Nat.zero_le _, by simp [w702372]⟩
    have v1 : v ∈ v015092 U := (Submodule.smul_mem_iff _ w702372).1 (h ▸ w942729 v)
    have n1 := sub_mem sc ((w688233 U).smul_mem (one_mem _) l)
    have w570428 : ∀ v, (s - l • 1) *ᵥ v = 0 ↔ s *ᵥ v = l • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    generalize s - l • 1 = n at n1 w570428
    obtain ⟨e, e1, e2, w694113, w, -, w033666⟩ := w104601 n
    replace e1 : e ∈ w688233 U := Algebra.adjoin_le (Set.singleton_subset_iff.2 n1) e1
    obtain ⟨ν, m, w456038, w475049, u, u1, w780697⟩ := v885041 fx t a1 a2 e1 e2 v1 (by
      rwa [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 w033666), sub_mulVec, one_mulVec, ← mulVec_mulVec, (w570428 v).2 h, mulVec_zero, sub_zero])
    have w074350 : ∀ k, (∀ v ∈ v015092 U, (n ^ (k + 1) * e) *ᵥ v = 0) → n *ᵥ ν = 0 := fun k => by
      induction k with
      | zero => exact fun z => by rw [← w456038, mulVec_mulVec, ← z ν m, zero_add, pow_one]
      | succ k ih =>
        have o := mul_mem (pow_mem n1 (k + 1)) e1
        refine fun z => ih fun v b => w282763 t.1 d f (I := (n ^ (k + 1) * e).mulVec '' v015092 U) ?_ ?_ ?_ ⟨v, b, rfl⟩
        · rintro _ ⟨v, b, rfl⟩; exact (o v b).1
        · rintro w c _ ⟨v, b, rfl⟩; exact ⟨_, w582664 w c v b, (o v b).2 w c⟩
        · rintro _ ⟨v, b, rfl⟩ _ ⟨w, c, rfl⟩
          have o' := (mul_mem (pow_mem n1 k) e1 v b).1
          nth_rw 1 [pow_succ']
          rw [mul_assoc, ← mulVec_mulVec v n, w448881 n1 o' (o w c).1, (n1 _ (o w c).1).2 _ o', mulVec_mulVec w n, ← mul_assoc,
            ← pow_succ', z w c, mulVec_zero]
    obtain ⟨i, w674330, w399631, -⟩ := w069397 t d r m w475049
    obtain ⟨j, w630743, w367541, w030712⟩ := w069397 t d (R := w447472 D.L ℂ) (fun x _ z _ => w343292 x z) m w475049
    rw [Fintype.card_fin] at w630743 w367541
    refine w445323 ⟨i * D.n.factorial ^ 2, Nat.mul_le_mul_right _ w674330, ?_⟩ (Nat.pos_of_ne_zero fun w271445 => w780697 ?_) w630743
    · rw [← sk ν ν m, (w570428 ν).1 (w074350 _ fun v _ => by rw [pow_succ', mul_assoc, w694113, mul_zero, zero_mulVec]), smul_dotProduct, w891079,
        smul_eq_mul] at w399631
      rw [← w945512] at w367541
      push_cast; linear_combination (D.n.factorial : ℂ) ^ 2 * w399631 - (Fintype.card ι).factorial ^ 2 * l * w367541
    · have q := w475049 u u1
      generalize w059037 D.L ℂ ν u = Y at q
      have w087246 : w059037 D.L ℂ ν Y + Y = 0 := by_contra fun o => one_ne_zero (w030712 w271445 1 _ o (by
        rw [mulVec_add, one_smul, add_comm]; exact congrArg _ q))
      exact by_contra fun o => neg_ne_zero.2 one_ne_zero (w030712 w271445 (-1) Y o (by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left w087246))) (by positivity)

end w581521.w418758
