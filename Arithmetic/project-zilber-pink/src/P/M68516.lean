import P.M72723
import P.M07810

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace w581521.w260135.v413950
open Matrix Complex w581521.L w581521.w418758 Polynomial Submodule
open Lie (w059037)
open scoped ComplexOrder
variable {D : w063846} {y : w295602 D.n ℝ} {T U V A B : w508236 D.n} {v : w295602 D.n ℚ}

theorem w330584 (u v : w295602 D.n ℚ) : w729349 u ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 v = ((u ⬝ᵥ w825663 D.L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [w729349, w825663, dotProduct, mulVec]
theorem w839531 {u : w295602 D.n ℝ} (o : ∀ v ∈ V, u ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 v = 0) : ∀ w ∈ w398963 V, u ⬝ᵥ w825663 D.L ℝ *ᵥ w = 0 :=
  (w934931 (W := LinearMap.ker (dotProductBilin ℝ ℝ u ∘ₗ (w825663 D.L ℝ).mulVecLin))).2 o
theorem v253188 (h : D.w496948 V y) {u : w295602 D.n ℝ} (m : u ∈ w398963 V) (o : ∀ v ∈ V, u ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 v = 0) : u = 0 :=
  by_contra fun n => (w702100 h.1 n).ne (w839531 o _ (w310131 h u m))
theorem w873858 (h : D.w496948 V y) (m : v ∈ V) (o : ∀ w ∈ V, v ⬝ᵥ w825663 D.L ℚ *ᵥ w = 0) : v = 0 :=
  funext fun i => (Rat.cast_eq_zero (α := ℝ)).1 (congrFun (v253188 h (w663332 m) fun w b => by rw [w330584, o w b, Rat.cast_zero]) i)
theorem w775305 (l : A ≤ V) (h : ∀ v ∈ V, (∀ a ∈ A, v ⬝ᵥ w825663 D.L ℚ *ᵥ a = 0) → v = 0) : A = V :=
  eq_of_le_of_finrank_le l ((LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.domRestrict₁₂ (Matrix.toBilin' (w825663 D.L ℚ)) V A) ((injective_iff_map_eq_zero _).2 fun v e =>
      Subtype.ext (h v v.2 fun a m => (Matrix.toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩)))).trans
    Subspace.dual_finrank_eq.le)
theorem w006465 (l : A ≤ V) (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ V, ad D.L ℚ (φ ∘ y) *ᵥ v ∈ A) :
    ∀ x ∈ D.v804134 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A := by
  obtain ⟨N, n⟩ : ∃ N : w508236 D.n, ∀ x, x ∈ N ↔ ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A :=
    ⟨⨅ v ∈ V, A.comap (ad D.L ℚ v).mulVecLin, fun x => by
      simp only [mem_iInf, mem_comap, mulVecLin_apply, w605519 x, neg_mem_iff]⟩
  refine fun x m => (n x).1 (sInf_le (s := {U | D.Sub U ∧ y ∈ w398963 U}) (a := N)
    ⟨fun a p b q => (n _).2 fun v c => ?_, w990276.2 fun φ => (n _).2 (h φ)⟩ m)
  rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((n a).1 p _ (l ((n b).1 q v c))) ((n b).1 q _ (l ((n a).1 p v c)))
theorem v062926 (h : ad D.L ℝ y *ᵥ w729349 v = 0) : v ∈ D.w481399 (D.v804134 y) := w860166.2 fun x m =>
  w006465 (A := ⊥) (V := ⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (ad D.L ℚ (φ ∘ y)).mulVecLin) bot_le
    (fun φ _ c => (mem_iInf _).1 c φ) x m v
    ((mem_iInf _).2 fun φ => (w194913 φ y v).symm.trans (by rw [h]; exact funext fun _ => map_zero φ))
theorem w001567 (h : D.w496948 V y) : ∀ x ∈ D.v804134 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V :=
  w006465 le_rfl fun φ v c => w194913 φ y v ▸ w990276.1 (h.2.2 v c) φ
theorem w662519 (h : D.w496948 V y) : ∀ x ∈ D.v804134 y, ∀ v ∈ V, ad D.L ℚ v *ᵥ x ∈ V := fun x a v c => by
  rw [w605519]; exact neg_mem (w001567 h x a v c)
theorem w831843 (hy : y ∈ D.X) (l : V ≤ D.v804134 y) (h : ∀ x ∈ D.v804134 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : D.w496948 V y :=
  ⟨hy, fun x a => h x (l a), fun v c => w990276.2 fun φ => by
    rw [w194913]; exact h _ (w990276.1 (w958473 hy).2.2 φ) v c⟩
theorem w341699 {x : w295602 D.n ℚ} (a : x ∈ V) (b : v ∈ V) : ad D.L ℚ x *ᵥ v ∈ D.w107538 V := subset_span ⟨x, a, v, b, rfl⟩
theorem w312250 (s : ∀ x ∈ V, ∀ z ∈ V, ad D.L ℚ x *ᵥ z ∈ A) : D.w107538 V ≤ A :=
  span_le.2 (by rintro _ ⟨x, a, z, b, rfl⟩; exact s x a z b)
theorem w293545 (hy : y ∈ D.X) : D.w107538 (D.v804134 y) ≤ D.v804134 y := w312250 (w958473 hy).2.1
theorem w213634 (hy : y ∈ D.X) : D.w496948 (D.w107538 (D.v804134 y)) y := w831843 hy (w293545 hy) fun _ a _ c => w341699 a (w293545 hy c)
theorem w298035 (hy : y ∈ D.X) (a : v ∈ D.w107538 (D.v804134 y)) (c : v ∈ D.w481399 (D.v804134 y)) : v = 0 :=
  w873858 (w213634 hy) a (w312250 (A := LinearMap.ker (dotProductBilin ℚ ℚ v ∘ₗ (w825663 D.L ℚ).mulVecLin)) fun x m z _ => by
    change v ⬝ᵥ w825663 D.L ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0
    rw [← neg_eq_zero, ← w519622, w860166.1 c x m, zero_dotProduct])
theorem w883085 (t : D.w496948 T y) (l : T ≤ D.v804134 y) (h : D.w496948 V y) : D.w496948 (T ⊓ D.w481399 V) y :=
  w831843 h.1 (inf_le_left.trans l) fun x a v c => ⟨w001567 t x a v c.1, w860166.2 fun u b => by
    rw [v511422, w860166.1 c.2 u b, w860166.1 c.2 _ (w662519 h x a u b), mulVec_zero, add_zero]⟩
theorem split (t : D.w496948 T y) (l : T ≤ D.v804134 y) (h : D.w496948 V y) (w : D.w107538 V ≤ A) (w' : A ≤ T) : T ⊓ D.w481399 V ⊔ A = T :=
  w775305 (sup_le inf_le_left w') fun v m o => w873858 (w883085 t l h) ⟨m, w860166.2 fun u a => w873858 h (w662519 h v (l m) u a) fun z b => by
    rw [w519622, o _ (mem_sup_right (w (w341699 a b))), neg_zero]⟩ fun w c => o w (mem_sup_left c)
theorem v040221 (hy : y ∈ D.X) : w476996 y ⊔ D.w107538 (D.v804134 y) = D.v804134 y :=
  split (w115923 (w958473 hy)) le_rfl (w115923 (w958473 hy)) le_rfl (w293545 hy)
theorem w983705 (h : D.w496948 V y) (l : V ≤ D.w107538 (D.v804134 y)) : D.v970510 V y :=
  ⟨h, fun U' _ p => inf_eq_left.1 (w775305 inf_le_left fun v m o => w298035 h.1 (l m) (v062926 (v253188 h (h.2.2 v m) fun w b => by
    rw [w519622, w839531 (V := V ⊓ U') (fun z c => by rw [w330584, o z c, Rat.cast_zero]) _
      (w442435.ge ⟨h.2.2 w b, p ⟨h.2.2 w b, _, rfl⟩⟩), neg_zero])))⟩
theorem w231040 (h : D.w496948 V y) (l : V ≤ D.w107538 (D.v804134 y)) (a : v ∈ V) (c : v ∈ D.w481399 V) : v = 0 :=
  w298035 h.1 (l a) (w860166.2 fun x m => w873858 h (w001567 h x m v a) fun u b => by
    rw [w605519, neg_dotProduct, w519622, w605519 v, w860166.1 c u b]; simp)

theorem w747341 {M : Type} [AddCommGroup M] [Module ℂ M] (Φ : w295602 D.n ℂ →ₗ[ℂ] w295602 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ A, ∀ z ∈ B, Φ (v337716 (w729349 x)) (v337716 (w729349 z)) = 0) : ∀ x ∈ v015092 A, ∀ z ∈ v015092 B, Φ x z = 0 := fun _ a z b =>
  w121806 (W := LinearMap.ker (Φ.flip z)) (fun x a => w121806 (W := LinearMap.ker (Φ _)) (h x a) b) a
theorem w529678 (x z : w295602 D.n ℚ) : ad D.L ℂ (v337716 (w729349 x)) *ᵥ v337716 (w729349 z) = v337716 (w729349 (ad D.L ℚ x *ᵥ z)) := by
  rw [← w412362, w807479]; rfl
theorem v130047 {n : ℕ} : v337716 (w729349 (0 : w295602 n ℚ)) = 0 := funext fun _ => by simp [v337716, w729349]
theorem w067924 (h : B ≤ D.w481399 A) : ∀ x ∈ v015092 A, ∀ z ∈ v015092 B, ad D.L ℂ x *ᵥ z = 0 :=
  w747341 (toLin'.toLinearMap ∘ₗ w447472 D.L ℂ) fun x a z b => (w529678 x z).trans (by rw [w860166.1 (h b) x a, v130047])
theorem v343061 (W : w943200 D.n ℂ) : ∃ U : w508236 D.n, ∀ x, x ∈ U ↔ v337716 (w729349 x) ∈ W :=
  ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [w572096]; rfl⟩
theorem v888293 (m : v ∈ U) : v337716 (w729349 v) ∈ v015092 U := w318149.2 (w663332 m)
theorem w722376 {x : w295602 D.n ℂ} (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 :=
  w121806 (U := ⊥) (W := ⊥) (fun x a => by rw [(mem_bot ℚ).1 a, v130047]; rfl) (w101330.2 h)

theorem w735293 {ι : Type} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} (p : H.PosDef) (e : Xᴴ * H = H * X) {c : ℕ}
    (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → ‖t‖ ≤ c ∧ ∃ k : ℤ, t = k) : w873665 c X := by
  unfold w873665
  generalize hq : (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - C i : ℤ[X])) = q
  have k := w482187 (X := X) (p := q.map (algebraMap ℤ ℂ)) fun t v n a => by
    obtain ⟨w456038, k, rfl⟩ := h t v n a
    rw [← hq, Polynomial.map_prod, eval_prod]
    rw [Complex.norm_intCast] at w456038
    exact Finset.prod_eq_zero (i := k) (Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast w456038))) (by simp)
  rw [map_pow, aeval_map_algebraMap] at k
  have e' : (aeval X q)ᴴ * H = H * aeval X q := by
    clear hq k
    induction q using Polynomial.induction_on with
    | C a => rw [aeval_C, eq_intCast, conjTranspose_intCast, Int.cast_comm]
    | add p q a b => rw [map_add, conjTranspose_add, add_mul, mul_add, a, b]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * Polynomial.X ^ n = r at h
      conv_rhs => rw [mul_comm r]
      rw [map_mul, map_mul, aeval_X, conjTranspose_mul, mul_assoc, h, ← mul_assoc, e, mul_assoc]
  generalize aeval X q = N at k e'
  have z : ∀ j u, N ^ j *ᵥ N *ᵥ u = 0 → N *ᵥ u = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun u h => by_contra fun n => (p.dotProduct_mulVec_pos n).ne' (by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e', ← mulVec_mulVec,
          ih _ (by rwa [pow_succ, ← mulVec_mulVec] at h)]; simp)
  exact toLin'.map_eq_zero_iff.1 (LinearMap.ext fun u => z _ u (by rw [k, zero_mulVec]))
theorem w692346 (hy : y ∈ D.X) {a b : w295602 D.n ℝ} (w845128 : a ∈ w398963 (w476996 y)) (w841755 : b ∈ w398963 (D.w107538 (D.v804134 y))) (e : a + b = y) :
    w873665 (D.n.factorial * (1 + D.n ^ 2)) (ad D.L ℂ ((D.n.factorial : ℂ) • I • v337716 a)) := by
  have w258636 := (w958473 hy).2.2
  refine w735293 (H := w499812 (D.w569409 y)) (w027060 (w929834 hy).2) ?_ fun t v n h => ?_
  · have := w474397 hy a
    rw [w076155, w796401.1 (w156905.2 inf_le_right w845128) y w258636, mulVec_zero, smul_zero, add_zero] at this
    have := congrArg w499812 this
    rw [map_mul, map_neg, map_mul, ← w903339, show w499812 (ad D.L ℝ a) = ad D.L ℂ (v337716 a) from (w108612 a).symm] at this
    generalize w499812 (D.w569409 y) = H at this
    simp [w758509, this]
  have c : ∀ x ∈ v015092 (D.v804134 y), ad D.L ℂ x *ᵥ (I • v337716 a) = 0 := fun x m =>
    w067924 (B := w476996 y) inf_le_right x m _ (smul_mem _ _ (w318149.2 w845128))
  have m : I • v337716 y ∈ v015092 (D.v804134 y) := smul_mem _ _ (w318149.2 w258636)
  have w501625 : ∀ x, ad D.L ℂ (I • v337716 y) *ᵥ ad D.L ℂ (I • v337716 y) *ᵥ ad D.L ℂ (I • v337716 y) *ᵥ x = ad D.L ℂ (I • v337716 y) *ᵥ x := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', w758509, _root_.smul_pow, w178239 (w929834 hy), I_pow_three, neg_smul_neg]
  have e' : I • v337716 b = I • v337716 y - I • v337716 a := by rw [← e]; ext i; simp [v337716, mul_add]
  have st : ∀ x ∈ v015092 (D.v804134 y), ad D.L ℂ (I • v337716 y) *ᵥ x ∈ v015092 (D.v804134 y) := w181186 (w958473 hy).2.1 _ m
  have k : ∀ x ∈ v015092 (D.v804134 y), ad D.L ℂ (I • v337716 b) * ad D.L ℂ x - ad D.L ℂ x * ad D.L ℂ (I • v337716 b) =
      ad D.L ℂ (ad D.L ℂ (I • v337716 y) *ᵥ x) := fun x m => by
    rw [← w343292, e', w550753, sub_mulVec, w605519 (I • v337716 a), c x m, neg_zero, sub_zero]
  obtain ⟨Q, q⟩ := v343061 ((span ℂ {Z | ∃ Y ∈ ad D.L ℂ '' v015092 (D.v804134 y), ∃ Y' ∈ ad D.L ℂ '' v015092 (D.v804134 y),
    Y * Y' - Y' * Y = Z}).comap (w447472 D.L ℂ))
  have g := fun (l : ℂ) w => w966537 (X := ad D.L ℂ (I • v337716 b)) (w121806 (fun x a => (q x).1 (w312250 (fun x a z b => (q _).2
    (subset_span ⟨_, ⟨_, v888293 a, rfl⟩, _, ⟨_, v888293 b, rfl⟩, by rw [← w343292, w529678]; rfl⟩)) a)) (smul_mem _ I (w318149.2 w841755)))
    (by
      rintro _ ⟨x, m, rfl⟩ _ _ rfl rfl
      rw [k x m, k _ (st x m), k _ (st _ (st x m)), w501625]) (l := l) (v := w)
  have w093081 := w343292 (L := D.L) (I • v337716 y) (I • v337716 a)
  rw [c _ m, w611040, eq_comm, sub_eq_zero] at w093081
  rw [e', w550753, Fintype.card_fin] at g
  rw [w758509, smul_mulVec] at h
  have w085608 : (D.n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.n.factorial_ne_zero
  obtain ⟨l, rfl⟩ : ∃ l, t = D.n.factorial * l := ⟨_, (mul_div_cancel₀ t w085608).symm⟩
  rw [mul_smul] at h
  replace h := smul_right_injective _ w085608 h
  generalize ad D.L ℂ (I • v337716 y) = Y at g w093081 w501625
  generalize ad D.L ℂ (I • v337716 a) = A at g w093081 h
  have u : ∀ w, A *ᵥ w = l • w → A *ᵥ Y *ᵥ w = l • Y *ᵥ w := fun w h => by
    rw [mulVec_mulVec, ← w093081, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨s, s1, w, w579066, w247127, w187560⟩ : ∃ s : ℤ, ‖(s : ℂ)‖ ≤ 1 ∧ ∃ w ≠ 0, Y *ᵥ w = (s : ℂ) • w ∧ A *ᵥ w = l • w := by
    by_cases h1 : Y *ᵥ v = 0
    · exact ⟨0, by simp, v, n, by simpa, h⟩
    by_cases h2 : Y *ᵥ Y *ᵥ v = Y *ᵥ v
    · exact ⟨1, by simp, _, h1, by rw [h2, Int.cast_one, one_smul], u _ h⟩
    exact ⟨-1, by simp, _, sub_ne_zero.2 h2, by rw [mulVec_sub, w501625, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub],
      by rw [mulVec_sub, u _ h, u _ (u _ h), smul_sub]⟩
  obtain ⟨g1, j, g2⟩ := g (s - l) w w579066 (by rw [sub_mulVec, w247127, w187560, sub_smul])
  refine ⟨?_, D.n.factorial * s - j, by push_cast; linear_combination -g2⟩
  rw [norm_mul, Complex.norm_natCast]; push_cast
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub _ _).trans (add_le_add s1 g1)) (Nat.cast_nonneg _)
theorem w084346 (a2 : w810138.F.w410957) (D : w063846) : ∃ c : ℕ, ∀ y ∈ D.X, v015092 (w476996 y) ≤ span ℂ {z ∈ v015092 (w476996 y) | w873665 c (ad D.L ℂ z)} := by
  refine ⟨D.n.factorial * (1 + D.n ^ 2), fun y hy => ?_⟩
  obtain ⟨a, w845128, b, w841755, e⟩ := mem_sup.1 (w384980.le (w156905.2 (v040221 hy).ge (w958473 hy).2.2))
  have k := w692346 hy w845128 w841755 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := v343061 (span ℂ {z ∈ v015092 (w476996 y) | w873665 c (ad D.L ℂ z)})
  have l : Q ≤ w476996 y := fun x m => w619814.1 (w318149.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ v015092 Q := v467982 (fun _ => w581521.w240050.w769822.w223935 a2) (W := span ℂ {z ∈ v015092 (w476996 y) | w873665 c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨w125576 τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], w873665,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : w295602 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← w572096] at m ⊢; exact v888293 ((q x).2 m)
  have l' : Q ⊔ D.w107538 (D.v804134 y) ≤ D.v804134 y := sup_le (l.trans inf_le_left) (w293545 hy)
  have s : D.v804134 y ≤ Q ⊔ D.w107538 (D.v804134 y) := sInf_le ⟨fun _ a _ b => mem_sup_right (w341699 (l' a) (l' b)),
    w384980.ge (mem_sup.2 ⟨a, w318149.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (w318149.2 w845128)), k⟩)))), b, w841755, e⟩)⟩
  refine w121806 fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, w247127, rfl⟩ := mem_sup.1 (s m.1)
  rwa [w298035 hy w247127 ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]

theorem w187657 {g : ℕ} {τ : w810138.w300491 g} (h : τ ∈ w810138.w499241 g) : w810138.w040329 τ * w810138.w040329 τ = -1 := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := mul_nonsing_inv _ u
  have b := nonsing_inv_mul _ u
  unfold w810138.w040329
  generalize (τ.map im)⁻¹ = R at a b
  generalize τ.map im = Q at a b
  generalize τ.map re = P
  have c : Q * (R * P) = P := by rw [← mul_assoc, a, one_mul]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_assoc, a, b, c, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
section
variable {E : Type} [Ring E] [Algebra ℂ E] {σ : w295602 D.n ℂ →ₗ[ℂ] E}
variable (y U σ) in
def w467740 : Prop := ∀ x ∈ v015092 U, (∀ x' ∈ v015092 U, σ (w059037 D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.v132842 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
theorem w467740.v152324 [FiniteDimensional ℂ E] (s : w467740 y U σ) (i : ∀ x ∈ v015092 U, σ x = 0 → x = 0) :
    ∃ (m : ℕ) (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ), w060384 y U σ ∧ Set.InjOn σ (v015092 U) :=
  ⟨_, (Algebra.leftMulMatrix (Module.finBasis ℂ E)).toLinearMap ∘ₗ σ, fun x a =>
    ⟨fun z b => by simp [(s x a).1 z b], fun p τ => (map_pow (Algebra.leftMulMatrix (Module.finBasis ℂ E)) _ _).symm.trans
      (by rw [(s x a).2 p τ, map_zero])⟩,
    fun x a z b e => sub_eq_zero.1 (i _ (sub_mem a b) ((map_sub σ x z).trans
      (sub_eq_zero.2 (Algebra.leftMulMatrix_injective (Module.finBasis ℂ E) e))))⟩
theorem w908449 : v015092 (A ⊔ B) ≤ v015092 A ⊔ v015092 B := by
  obtain ⟨Q, q⟩ := v343061 (v015092 A ⊔ v015092 B)
  exact w121806 fun x a => (q x).1 (sup_le (c := Q) (fun x a => (q x).2 (mem_sup_left (v888293 a)))
    (fun x a => (q x).2 (mem_sup_right (v888293 a))) a)
theorem w045181 (h : D.w496948 A y) {x : w295602 D.n ℂ} (a : x ∈ v015092 A) : D.v132842 y *ᵥ x ∈ v015092 A ∧ D.pm y *ᵥ x ∈ v015092 A := by
  have k : ∀ x ∈ v015092 A, D.w046811 y *ᵥ x ∈ v015092 A := w121806 (W := (v015092 A).comap (D.w046811 y).mulVecLin) fun x a =>
    (congrArg (· ∈ v015092 A) (w807479 y (w729349 x))).mp (w318149.2 (h.2.2 x a))
  simp only [w063846.v132842, w063846.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec]
  exact ⟨neg_mem (smul_mem _ _ (add_mem (smul_mem _ _ (k x a)) (k _ (k x a)))),
    smul_mem _ _ (sub_mem (smul_mem _ _ (k x a)) (k _ (k x a)))⟩
theorem w467740.ext (s : w467740 y A σ) (h : D.w496948 A y) (h' : D.w496948 B y) (c : B ≤ D.w481399 A) {π : w295602 D.n ℂ →ₗ[ℂ] w295602 D.n ℂ}
    (p : ∀ a ∈ v015092 A, ∀ b ∈ v015092 B, π (a + b) = a) : w467740 y (A ⊔ B) (σ ∘ₗ π) := fun x m => by
  obtain ⟨a, w845128, b, w841755, rfl⟩ := mem_sup.1 (w908449 m)
  refine ⟨fun z m => ?_, fun e τ => ?_⟩
  · obtain ⟨a', ma', b', mb', rfl⟩ := mem_sup.1 (w908449 m)
    simp only [LinearMap.comp_apply]
    rw [p a w845128 b w841755, p a' ma' b' mb', ← (s a w845128).1 a' ma', ← p _ (w181186 h.2.1 a w845128 a' ma') _ (w181186 h'.2.1 b w841755 b' mb')]
    simp only [w059037, w512220, add_mulVec, mulVec_add, w067924 c a w845128 b' mb', w605519 b a', w067924 c a' ma' b w841755, neg_zero, add_zero,
      zero_add]
  rw [LinearMap.comp_apply, show τ ∘ (a + b) = τ ∘ a + τ ∘ b from funext fun _ => map_add τ _ _,
    p _ (w125576 τ w845128) _ (w125576 τ w841755)]
  exact (s a w845128).2 (e.imp (fun e => by rw [← p _ (w045181 h w845128).1 _ (w045181 h' w841755).1, ← mulVec_add, e, p a w845128 b w841755])
    fun e => by rw [← p _ (w045181 h w845128).2 _ (w045181 h' w841755).2, ← mulVec_add, e, p a w845128 b w841755]) τ
theorem w658416 {J X : E} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0) (h : J * X - X * J = s • X) : X ^ 2 = 0 := by
  have a : J * X = -(X * J) := smul_right_injective _ s0 (by
    change s • _ = s • _
    rw [smul_neg, ← mul_smul_comm, ← smul_mul_assoc, ← h, mul_sub, sub_mul, ← mul_assoc, mul_assoc X, j]; noncomm_ring)
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : J * X * X = X * X * J := by rw [a, neg_mul, mul_assoc, a, mul_neg, neg_neg, mul_assoc]
  rw [mul_smul, two_smul, pow_two]
  nth_rewrite 1 [← smul_mul_assoc]
  rw [← mul_smul_comm, ← h, sub_mul, b]; noncomm_ring
end
theorem v029958 {g : ℕ} {ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ} {τ : w810138.w300491 g} (h : Real D U ρ y τ) :
    w467740 y U (w541791 ρ ℂ) ∧ ∀ x ∈ v015092 U, w541791 ρ ℂ x = 0 → x = 0 := by
  obtain ⟨t, s, i, b, r, r1, r2⟩ := h
  have q : ∀ x, w541791 ρ ℂ (v337716 (w729349 x)) = (Rat.castHom ℂ).mapMatrix (ρ x) := fun x => by rw [w572096, w356792]; rfl
  refine ⟨fun x m => ⟨fun z m' => sub_eq_zero.1 (w747341 ((toLin'.toLinearMap ∘ₗ w447472 D.L ℂ).compr₂ (w541791 ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (w541791 ρ ℂ) (w541791 ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (w541791 ρ ℂ) (w541791 ρ ℂ)).flip))
    (fun x a z c => ?_) x m z m'), fun e τ' => ?_⟩, fun x m e => w722376 fun φ => i (w101330.1 m φ) (zero_mem U) ?_⟩
  · change w541791 ρ ℂ (ad D.L ℂ _ *ᵥ _) - (w541791 ρ ℂ _ * w541791 ρ ℂ _ - w541791 ρ ℂ _ * w541791 ρ ℂ _) = 0
    rw [w529678, q, q, q, (b x a).2 z c, map_sub, map_mul, map_mul, sub_self]
  · have w080042 : ∀ x, w499812 (r x) = w541791 ρ ℂ (v337716 x) := fun x => (congrArg w499812 ((w934931 (U := ⊤) (W := LinearMap.eqLocus r (w541791 ρ ℝ))).2
      (fun x _ => (r1 x).trans (w691505 ρ x).symm) w889875)).trans (w509512 ρ x).symm
    have k : w499812 (w810138.w040329 τ) * w541791 ρ ℂ x - w541791 ρ ℂ x * w499812 (w810138.w040329 τ) = (2 : ℂ) • w541791 ρ ℂ (D.w046811 y *ᵥ x) :=
      w121806 (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ (w499812 (w810138.w040329 τ)) - LinearMap.mulRight ℂ (w499812 (w810138.w040329 τ))) ∘ₗ w541791 ρ ℂ)
        ((2 : ℂ) • w541791 ρ ℂ ∘ₗ (D.w046811 y).mulVecLin)) (fun x a => by
          have := congrArg w499812 (r2 _ (w663332 a))
          rw [two_smul, map_sub, map_mul, map_mul, map_add, w080042, w080042, w807479, ← two_smul ℂ] at this
          exact this) m
    have w501625 : D.w046811 y * D.w046811 y ^ 2 = -D.w046811 y := (pow_succ' _ 2).symm.trans (w178239 (w929834 t.1.1))
    obtain ⟨c, c0, c1⟩ : ∃ c : ℂ, c ≠ 0 ∧ D.w046811 y *ᵥ x = c • x := by
      refine e.elim (fun e => ⟨I, I_ne_zero, ?_⟩) fun e => ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩ <;>
        rw [← e, mulVec_mulVec, ← smul_mulVec] <;> congr 1 <;>
        simp only [w063846.v132842, w063846.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, w501625, ← pow_two] <;>
        match_scalars <;> ring_nf <;> norm_num
    rw [c1, map_smul, smul_smul] at k
    rw [show w541791 ρ ℂ (τ' ∘ x) = τ'.toRingHom.mapMatrix (w541791 ρ ℂ x) by
      ext; simp [w541791, Fintype.linearCombination_apply, Matrix.sum_apply], ← map_pow,
      w658416 (by rw [← map_mul, w187657 s, map_neg, map_one]) (mul_ne_zero two_ne_zero c0) k, map_zero]
  rw [map_zero, pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext i j
  have := congrArg φ (congrFun (congrFun e i) j)
  simp only [w541791, Fintype.linearCombination_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, smul_eq_mul,
    mul_comm (x _), ← Rat.smul_def, map_smul, Matrix.zero_apply, map_zero] at this
  simpa [Matrix.sum_apply, mul_comm] using this
theorem ex (D : w063846) (y : w295602 D.n ℝ) (hy : y ∈ D.X) : ∃ 𝔢 U, w070497 (D := D) y U 𝔢 := by
  obtain ⟨U, ⟨n, l, m, σ, s, i⟩, w382937⟩ := wellFounded_gt.has_min {U : w508236 D.n | D.w496948 U y ∧ U ≤ D.w107538 (D.v804134 y) ∧
    ∃ (m : ℕ) (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ), w060384 y U σ ∧ Set.InjOn σ (v015092 U)} ⟨⊥, w831843 hy bot_le (by simp), bot_le,
      w467740.v152324 (E := ℂ) (σ := 0) (fun _ _ => by simp) fun _ a _ => w722376 (w101330.1 a)⟩
  refine ⟨_, U, ⟨w983705 (w883085 (w213634 hy) (w293545 hy) n) inf_le_left, inf_le_left.trans (w293545 hy), fun V l' n0 g ρ τ r => ?_⟩,
    w983705 n l, split (w213634 hy) (w293545 hy) n (w312250 n.2.1) l, inf_le_right, m, σ, s, i⟩
  have d : ∀ v ∈ U, v ∈ V → v = 0 := fun v a b => w231040 n l a (l' b).2
  have w079641 := sup_le l (l'.trans inf_le_left)
  obtain ⟨f, f1⟩ := LinearMap.exists_leftInverse_of_injective ((v015092 V).mkQ ∘ₗ (v015092 U).subtype) (LinearMap.ker_eq_bot'.2
    fun x e => Subtype.ext (w722376 fun φ => d _ (w101330.1 x.2 φ) (w101330.1 ((Quotient.mk_eq_zero _).1 e) φ)))
  obtain ⟨π, p⟩ : ∃ π : w295602 D.n ℂ →ₗ[ℂ] w295602 D.n ℂ, ∀ a ∈ v015092 U, ∀ b ∈ v015092 V, π (a + b) = a :=
    ⟨(v015092 U).subtype ∘ₗ f ∘ₗ (v015092 V).mkQ, fun a c b e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_add, mkQ_apply _ b, (Quotient.mk_eq_zero _).2 e, add_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun f1 ⟨a, c⟩)⟩
  have p' : ∀ b ∈ v015092 V, ∀ a ∈ v015092 U, (1 - π) (b + a) = b := fun b e a c => by
    rw [add_comm, LinearMap.sub_apply, p a c b e]; exact add_sub_cancel_left a b
  have s1 := w467740.ext (σ := σ) s n r.1.1 (l'.trans inf_le_right) p
  have s2 := (v029958 r).1.ext r.1.1 n (fun u a => w860166.2 fun v b => by rw [w605519, w860166.1 (l' b).2 u a, neg_zero]) p'
  rw [sup_comm] at s2
  refine w382937 (U ⊔ V) ⟨w831843 hy (w079641.trans (w293545 hy)) fun x a => sup_le (c := (U ⊔ V).comap (ad D.L ℚ x).mulVecLin)
    (fun v c => mem_sup_left (w001567 n x a v c)) fun v c => mem_sup_right (w001567 r.1.1 x a v c), w079641,
    w467740.v152324 (σ := (σ ∘ₗ π).prod (w541791 ρ ℂ ∘ₗ (1 - π))) (fun x a => ⟨fun z b => Prod.ext ((s1 x a).1 z b) ((s2 x a).1 z b),
      fun e τ => Prod.ext ((s1 x a).2 e τ) ((s2 x a).2 e τ)⟩) fun x c e => ?_⟩
    (left_lt_sup.2 fun c => n0 (eq_bot_iff.2 fun v a => d v (c a) a))
  obtain ⟨a, w845128, b, w841755, rfl⟩ := mem_sup.1 (w908449 c)
  have e1 : σ (π (a + b)) = σ 0 := (congrArg Prod.fst e).trans σ.map_zero.symm
  have e2 : w541791 ρ ℂ ((1 - π) (a + b)) = 0 := congrArg Prod.snd e
  rw [p a w845128 b w841755] at e1
  rw [add_comm, p' b w841755 a w845128] at e2
  rw [i w845128 (zero_mem _) e1, (v029958 r).2 b w841755 e2, add_zero]

end w581521.w260135.v413950
