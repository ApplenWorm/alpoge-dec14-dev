import P.M03930
import P.M30289
import P.M84421
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w708367
open Matrix w581521.L w581521.w240050.w620167 w581521.w926680 w581521.w926680.A
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740)

section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
theorem w773418 : w921278 N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ i j, (q : ℚ) * α i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem w278755 (h : w921278 N α) (l : N ≤ M) : w921278 M α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem v481606 (h : w921278 N α) (k : w921278 M β) : w921278 (N * M) (α * β) := by
  obtain ⟨q, q0, w087246, h⟩ := w773418.1 h
  obtain ⟨p, p0, p1, k⟩ := w773418.1 k
  refine w773418.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul w087246 p1, fun i j => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem (h i l) (k l j)
theorem w063517 (h : w921278 N α) (k : w921278 M α') : w921278 (N * M) (α + α') := by
  obtain ⟨q, q0, w087246, h⟩ := w773418.1 h
  obtain ⟨p, p0, p1, k⟩ := w773418.1 k
  refine w773418.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul w087246 p1, fun i j => ?_⟩
  convert add_mem (mul_mem (natCast_mem _ p) (h i j)) (mul_mem (natCast_mem _ q) (k i j)) using 1
  rw [Matrix.add_apply]; push_cast; ring
theorem w328507 (A : Matrix (Fin a) (Fin b) ℤ) : w921278 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨1, one_pos, le_rfl, fun _ _ => by simp⟩
theorem w019606 (h : w921278 N α) : w921278 N αᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem w528726 (h : w921278 N α) : ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ x, ∃ y, w684624 y = (q : ℚ) • α *ᵥ w684624 x := by
  obtain ⟨q, q0, w087246, h⟩ := w773418.1 h
  choose A hA using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨q, q0, w087246, fun x => ⟨of A *ᵥ x, funext fun i => by simp [w684624, mulVec, dotProduct, hA, Finset.mul_sum, mul_assoc]⟩⟩
theorem w962675 (K X : ℕ) : K ≤ (X + 2) ^ K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)
end
variable {D₀ D : w063846} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem v276023 {ω : w427199 D.n ℚ} (h : ω ∈ w137743 D) : w823596 D ω := fun z => (h z).symm
theorem w433707 (D : w063846) : w825663 D.L ℚ = (w825663 D.L ℤ).map (Int.cast : ℤ → ℚ) := rfl
theorem gen (b : w748115 D₀ D ι N X) {P : w508236 D.n} (h : ∀ ω ∈ w137743 D, ∀ x, ω *ᵥ ι *ᵥ x ∈ P) (v : w295602 D.n ℚ) : v ∈ P :=
  (b.2.2.2.2.2.trans (Submodule.span_le.2 (by rintro _ ⟨ω, x, w, rfl⟩; exact h ω w x))) trivial
theorem v584265 (b : w748115 D₀ D ι N X) {s t : w427199 D.n ℚ} (hs : ∀ ω ∈ w137743 D, ω * s = s * ω) (ht : ∀ ω ∈ w137743 D, ω * t = t * ω)
    (e : s * ι = t * ι) : s = t := mulVec_injective (funext (gen b (P := LinearMap.eqLocus s.mulVecLin t.mulVecLin) fun ω w x => by
  change s *ᵥ _ = t *ᵥ _
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← hs ω w, ← ht ω w]
  rw [Matrix.mul_assoc, e, Matrix.mul_assoc]))
theorem ext (s₀ : v699051 D₀) {s : w427199 D₀.n ℚ} (h : ∀ ω ∈ w137743 D₀, ω * s = s * ω) : ∃ c : ℕ, ∀ D ι N X, w748115 D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ w137743 D, ω * t = t * ω) ∧ w921278 ((N + 2) ^ c) t := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (w295602 D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (w295602 D₀.n ℚ) := 
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  clear e h
  induction hr using Algebra.adjoin_induction with
  | mem r m =>
    obtain ⟨x, rfl⟩ := m
    refine ⟨1 + ∏ k, (x k).den, fun D ι N X b => ⟨ad D.L ℚ (ι *ᵥ x), by rw [AlgEquiv.symm_apply_apply, b.2.2.1], fun ω w => w _, ?_⟩⟩
    obtain ⟨q, q0, w087246, k⟩ := w773418.1 (v481606 b.1 (β := of fun k (_ : Fin 1) => x k)
      ⟨_, Finset.prod_pos fun k _ => (x k).pos, le_rfl, fun i _ => Finset.dvd_prod_of_mem (fun k => (x k).den) (Finset.mem_univ i)⟩)
    refine w773418.2 ⟨q, q0, w087246.trans (by rw [pow_add, pow_one]; exact Nat.mul_le_mul (by omega) (w962675 _ _)), fun i j => ?_⟩
    rw [ad, Matrix.sum_apply, Finset.mul_sum]
    exact sum_mem fun l _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (k l 0) (intCast_mem _ _)
  | algebraMap q => exact ⟨q.den, fun D ι N X b => ⟨q • 1, by simp [Algebra.algebraMap_eq_smul_one], fun ω _ => by simp,
      q.den, q.pos, w962675 _ _, fun i j => by rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp⟩⟩
  | add r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, w042049⟩, t', w087246, w105579, w358612⟩ := p D ι N X b, q D ι N X b
    exact ⟨t + t', by rw [map_add, Matrix.add_mul, Matrix.mul_add, p1, w087246], fun ω w => by rw [mul_add, add_mul, p2 ω w, w105579 ω w],
      pow_add (N + 2) c d ▸ w063517 w042049 w358612⟩
  | mul r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, w042049⟩, t', w087246, w105579, w358612⟩ := p D ι N X b, q D ι N X b
    exact ⟨t * t', by rw [map_mul, Matrix.mul_assoc, w087246, ← Matrix.mul_assoc, p1, Matrix.mul_assoc],
      fun ω w => by rw [← mul_assoc, p2 ω w, mul_assoc, w105579 ω w, mul_assoc], pow_add (N + 2) c d ▸ v481606 w042049 w358612⟩
theorem w287569 : w819281 := fun D₀ D ι N X t₀ s₀ _ b h => by
  choose c hc using fun i => ext s₀ (h i)
  choose t h1 h2 _ using fun i => hc i D ι N X b
  exact ⟨t, fun i => ⟨h1 i, h2 i⟩⟩
theorem w810760 (s₀ : v699051 D₀) (b : w748115 D₀ D ι N X) {w644953 : w427199 D₀.n ℚ} (h : w644953 ∈ w137743 D₀) : ∃ ω ∈ w137743 D, ι * w644953 = ω * ι := by
  obtain ⟨c, k⟩ := ext s₀ fun ω w => (v276023 w).v473848 (v276023 h)
  obtain ⟨t, h1, h2, -⟩ := k D ι N X b
  refine ⟨t, gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ t ∘ₗ w447472 D.L ℚ) (LinearMap.mulRight ℚ t ∘ₗ w447472 D.L ℚ))
    fun ω w x => ?_, h1.symm⟩
  change t * ad D.L ℚ _ = ad D.L ℚ _ * t
  rw [(v276023 w).ad, ← mul_assoc, ← h2 ω w, mul_assoc, mul_assoc]
  refine congrArg _ (v584265 b (fun ω w => by rw [← mul_assoc, h2 ω w, mul_assoc, w, mul_assoc])
    (fun ω w => by rw [← mul_assoc, w, mul_assoc, h2 ω w, mul_assoc]) ?_)
  rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, b.2.2.1]
theorem v791575 {α : w427199 D.n ℚ} : α.rank = D.n ↔ IsUnit α := ⟨fun e => mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range α.mulVecLin)
    (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit α u).trans (Fintype.card_fin _)⟩
theorem w846888 {α β : w427199 D.n ℚ} (a : D.v463352 D α) (b : D.v463352 D β) : D.v463352 D (α * β) :=
  ⟨v791575.2 ((v791575.1 a.1).mul (v791575.1 b.1)), rfl, w954675.mul a.2.2.1 b.2.2.1, fun y h =>
    ((congrArg (· *ᵥ y) (w932100 α β)).trans (mulVec_mulVec y _ _).symm).symm ▸ a.2.2.2 _ (b.2.2.2 y h)⟩
theorem w439204 {α : w427199 D.n ℚ} (a : D.v463352 D α) : α * α⁻¹ = 1 := mul_nonsing_inv α ((isUnit_iff_isUnit_det α).1 (v791575.1 a.1))
theorem v258651 {α : w427199 D.n ℚ} (a : D.v463352 D α) : Is D.L D.L (w343542 α) (w343542 α⁻¹) := ⟨by rw [← w932100, w439204 a, w261683], w381899 a.2.2⟩
theorem w886663 {α : w427199 D.n ℚ} (a : D.v463352 D α) : D.v463352 D α⁻¹ := ⟨v791575.2 (isUnit_nonsing_inv_iff.2 (v791575.1 a.1)), rfl,
  w954675.v308409 a.2.2.1 (w439204 a), fun y h => by
    obtain ⟨x, m, rfl⟩ := (w984431 a).2 h
    exact ((v258651 a).v153197 x).symm ▸ m⟩
theorem v532646 {α : w427199 D.n ℚ} (a : D.v463352 D α) (k : |(w825663 D.L ℤ).det| ≤ X) (h : w921278 N α) : w921278 (X * N) α⁻¹ := by
  have u := w084195 (R := ℚ) D.mem
  have e : (w825663 D.L ℚ).det = ((w825663 D.L ℤ).det : ℤ) := ((Int.castRingHom ℚ).map_det _).symm
  have : w921278 X (w825663 D.L ℚ)⁻¹ := w773418.2 ⟨(w825663 D.L ℤ).det.natAbs, Int.natAbs_pos.2 fun z => u (by rw [e, z, Int.cast_zero]),
    by rwa [← Int.ofNat_le, Int.natCast_natAbs], fun i j => by
      have w630743 : adjugate (w825663 D.L ℚ) i j = ((adjugate (w825663 D.L ℤ) i j : ℤ) : ℚ) :=
        (congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate (w825663 D.L ℤ)) i) j).symm
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc, w630743, Nat.cast_natAbs, Int.cast_abs, ← e]
      refine mul_mem ?_ (intCast_mem _ _)
      rcases abs_choice (w825663 D.L ℚ).det with c | c <;> simp [c, u]⟩
  rw [inv_eq_left_inv (show (w825663 D.L ℚ)⁻¹ * αᵀ * w825663 D.L ℚ * α = 1 by
    rw [mul_assoc, mul_assoc, ← mul_assoc αᵀ, w954675.w825663 a.2.2.1 (w439204 a), nonsing_inv_mul _ u.isUnit])]
  exact mul_one (X * N) ▸ v481606 (v481606 this (w019606 h)) (w328507 (w825663 D.L ℤ))
theorem w210580 {n : ℕ} (c : ℚ) (x : w295602 n ℚ) : w729349 (c • x) = (c : ℝ) • w729349 x := funext fun _ => Rat.cast_mul _ _
theorem w842308 {y : w295602 D.n ℝ} (h : y ∈ D.X) (v : w295602 D.n ℝ) : 0 ≤ w770535 D y v := (w396750 (w915505 h)).posSemidef.dotProduct_mulVec_nonneg v
theorem w526998 {T T' : ℕ} {y : w295602 D.n ℝ} (h : w739545 D T y) (l : T ≤ T') : w739545 D T' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (w842308 h.1 _))⟩
theorem w871686 {T T' : ℕ} {y : w295602 D.n ℝ} (h : w467740 D T y) (l : T ≤ T') : w467740 D T' y :=
  ⟨w526998 h.1 l, h.2.1, h.2.2.imp fun _ k => ⟨k.1.trans l, k.2⟩⟩
theorem w561233 {α : w427199 D.n ℚ} {T : ℕ} {y : w295602 D.n ℝ} (a : D.v463352 D α) (k : w921278 N α⁻¹) (h : w739545 D T y) :
    w739545 D (T * N ^ 2) (w039537 α y) := by
  obtain ⟨q, q0, w087246, k⟩ := w528726 k
  refine w526998 ⟨a.2.2.2 y h.1, fun x n => ?_⟩ (Nat.mul_le_mul_left T (Nat.pow_le_pow_left w087246 2))
  obtain ⟨z, e⟩ := k x
  have e' : α *ᵥ w684624 z = (q : ℚ) • w684624 x := by rw [e, mulVec_smul, mulVec_mulVec, w439204 a, one_mulVec]
  have := h.2 z fun o => n (funext fun i => by simpa [o, w684624, q0.ne', mulVec, dotProduct] using congrFun e' i)
  change 1 ≤ T * w770535 D y _ at this
  rw [← (v258651 a).w770535 (m' := D.mem), w506176, e', w210580] at this
  refine this.trans_eq ?_
  simp only [w770535, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [pow_two, mul_assoc, mul_assoc]
  rfl
theorem w626678 {α : w427199 D.n ℚ} {T M : ℕ} {y : w295602 D.n ℝ} (a : D.v463352 D α) (k' : w921278 M α) (k : w921278 N α⁻¹) (h : w467740 D T y) :
    w467740 D (T * N ^ 2 * M) (w039537 α y) := by
  obtain ⟨h1, h2, T', l, U, u1, w780697, w991243, u4⟩ := h
  obtain ⟨p, p0, p1, k'⟩ := w528726 k'
  obtain ⟨-, -, m1, w066881, -⟩ := w748808 D D α _ y a (w115923 (w958473 h1.1))
  have n := (w748808 D D α U y a (w115923 u1)).1
  refine ⟨w526998 (w561233 a k h1) (Nat.le_mul_of_pos_right _ (by omega)), (congrArg (D.w457948 · _) w066881).trans (m1.trans h2), ?_⟩
  obtain ⟨q, q0, w087246, k⟩ := w528726 k
  refine ⟨T' * q * p, Nat.mul_le_mul (Nat.mul_le_mul l (w087246.trans (Nat.le_self_pow two_ne_zero N))) p1, U.map α.mulVecLin,
    ⟨n.1, n.2.1, w211200 α ▸ Submodule.mem_map_of_mem u1.2.2⟩, ?_, by positivity, fun x => ?_⟩
  · rintro _ ⟨x, m, rfl⟩ _ ⟨x', m', rfl⟩
    exact w066881.ge ⟨_, w780697 x m x' m', w954675.w059037 a.2.2.1 x x'⟩
  obtain ⟨z, e⟩ := k x
  obtain ⟨w, w247127, w187560⟩ := u4 z
  obtain ⟨v, e'⟩ := k' w
  refine ⟨v, e' ▸ Submodule.smul_mem _ _ ⟨_, w247127, rfl⟩, ?_⟩
  rintro _ ⟨u, m, rfl⟩
  have : ((T' * q * p : ℕ) : ℚ) • w684624 x - w684624 v = (p : ℚ) • α *ᵥ ((T' : ℚ) • w684624 z - w684624 w) := by
    rw [e', e, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, w439204 a, one_mulVec]; push_cast; module
  rw [this, smul_dotProduct, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    w954675.w825663 a.2.2.1 (w439204 a), w187560 u m, smul_zero]
theorem w099518 : w342847 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := v532646 a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have w858269 : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (v258651 a).e), (v258651 a).h⟩, a.2.2.2⟩, w886663 a, w278755 i ?_,
    fun t => w526998 (w561233 a i t) ((Nat.le_mul_of_pos_right _ w858269).trans l), fun t => w871686 (w626678 a h i t) l,
    fun e j => ⟨fun t => by simpa using w561233 a j t, fun t => by simpa [e] using w626678 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end w581521.w569026.w708367
