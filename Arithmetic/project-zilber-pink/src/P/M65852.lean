import P.M34855
import P.M34072
import P.M89282
import P.M50216

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.Ab
open Matrix w581521.L w581521.w063846 w581521.w234091.w006108 Filter
open w581521.v286093 (w680328)
open w810138 (w163463)
open w810138.w527224 (w488775 w385141)
open w810138.w527224.G (w006661 w267958 w129098 w418729 w292773 w001993 w021302 w953059 w777029 w379283 w811561 w283160 w402807 w899084
  w307545)
variable {n : ℕ} {D : w063846}

section
variable {X R : Type} [NormedField R] (w : X → ℝ → Prop) (m : X → ℝ)
def w924499 (A : X → w427199 n R) : Prop := ∃ c : ℕ, ∀ x B, 2 ≤ B → w x B → w488775 (B ^ c * |m x|) (A x)
variable {w m} {A A' : X → w427199 n R}
theorem w924499.v376620 (K : ℝ) (c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → w488775 (K * B ^ c * |m x|) (A x)) : w924499 w m A :=
  (w021302 K c).imp fun _ k x B b p => w006661 (h x B b p) (mul_le_mul_of_nonneg_right (k B b) (abs_nonneg _))
theorem w924499.ev : w924499 w m A → ∀ᶠ c : ℕ in atTop, ∀ x B, 2 ≤ B → w x B → w488775 (B ^ c * |m x|) (A x) := fun ⟨c, h⟩ =>
  (eventually_ge_atTop c).mono fun _ l x B b p => w006661 (h x B b p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem w924499.v153197 : w924499 w 1 A → w924499 w m A' → w924499 w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .v376620 (Fintype.card (Fin n)) (c + c') fun x B b p => w006661 (w267958 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem w924499.r : w924499 w m A → w924499 w 1 A' → w924499 w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .v376620 (Fintype.card (Fin n)) (c + c') fun x B b p => w006661 (w267958 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem w924499.add (h : w924499 w m A) (k : w924499 w m A') : w924499 w m fun x => A x + A' x := (h.ev.and k.ev).exists.elim fun c e =>
  .v376620 2 c fun x B b p => w006661 (w129098 (e.1 x B b p) (e.2 x B b p)) (le_of_eq (by ring))
theorem w924499.v480196 (h : w924499 w m A) : w924499 w m fun x => -A x := h.imp fun _ e x B b p => w418729 (e x B b p)
theorem w924499.v159054 (h : w924499 w m A) : w924499 w m fun x => (A x)ᵀ := h.imp fun _ e x B b p => w292773 (e x B b p)
theorem w924499.v121055 (h : w924499 w m A) (k : w924499 w m A') : w924499 w m fun x => A x - A' x := by
  simpa only [sub_eq_add_neg] using h.add k.v480196
theorem w924499.smul (r : R) : w924499 w m A → w924499 w m fun x => r • A x := fun ⟨c, h⟩ => .v376620 ‖r‖ c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul_of_nonneg_left (h x B b p i j) (norm_nonneg r)).trans_eq (mul_assoc _ _ _).symm)
theorem w924499.const (C : w427199 n R) : w924499 w 1 fun _ => C := (Finite.exists_le fun p : Fin n × Fin n => ‖C p.1 p.2‖).elim fun K h =>
  .v376620 K 0 fun _ _ _ _ i j => (h (i, j)).trans_eq (by simp)
theorem w924499.v910903 (h : ∀ x B, w x B → w488775 B (A x)) : w924499 w 1 A := ⟨1, fun x B _ p => w006661 (h x B p) (by simp)⟩
theorem w924499.wt (h : ∀ x B, w x B → w488775 (m x) (A x)) : w924499 w m A :=
  ⟨0, fun x B _ p => w006661 (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)⟩
theorem w924499.v179057 {v : X → w295602 D.n R} (K : ℝ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ K * B) : w924499 w 1 fun x => ad D.L R (v x) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => ‖(D.L.c p.1 p.2.1 p.2.2 : R)‖
  refine .v376620 (D.n * (K * C)) 1 fun x B b p i j => ?_
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * B * C) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC (l, i, j)) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  ring
end

theorem w064635 (a b : w427199 n ℤ) : w678029 (a * b) = w678029 a * w678029 b := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem w902903 (a b : w427199 n ℤ) : w678029 (a - b) = w678029 a - w678029 b := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem w957317 : w678029 (1 : w427199 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w696644 {Λ : Set (w427199 n ℤ)} {y : w427199 n ℤ} (h : y ∈ Λ) : w678029 y ∈ w869456 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem w237358 {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (w427199 n ℤ)} (f : w427199 n ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (w678029 y) ∈ U) : ∀ y ∈ w869456 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem w869499 {Λ : Set (w427199 n ℤ)} {P Q : w427199 n ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ) : ∀ y ∈ w869456 Λ, w678029 P * y * w678029 Q ∈ w869456 Λ :=
  w237358 (LinearMap.mulRight ℝ (w678029 Q) ∘ₗ LinearMap.mulLeft ℝ (w678029 P)) _ fun y hy => by
    have := w696644 (h y hy)
    rwa [w064635, w064635] at this
theorem w074442 {ι : Type} (x : ι → w427199 n ℤ) : w869456 (Set.range x) = Submodule.span ℝ (Set.range fun i => w678029 (x i)) := by
  rw [w869456, ← Set.range_comp]; rfl
theorem w775884 (a b : w295602 D.n ℝ) (z : w427199 D.n ℝ) : w387423 a b z = ad D.L ℝ a * z - z * ad D.L ℝ b := rfl
theorem w769228 (a b a' b' : w295602 D.n ℝ) (z : w427199 D.n ℝ) : w387423 (a - a') (b - b') z + w387423 a' b' z = w387423 a b z := by
  simp only [w775884, w550753]; noncomm_ring

variable {U : w508236 D.n} {y : w295602 D.n ℝ} {N : ℕ} {v : w427199 D.n ℤ} {γ : w473129 D.n}
theorem w450018 : IsUnit (w825663 D.L ℝ).det := (w084195 D.mem).isUnit
theorem w401940 (h : y ∈ D.X) : (D.w569409 y)⁻¹ = -(w178655 D.L y * (w825663 D.L ℝ)⁻¹) := inv_eq_right_inv (by
  change -(w825663 D.L ℝ * w178655 D.L y) * _ = 1
  rw [neg_mul_neg, mul_assoc, ← mul_assoc (w178655 D.L y), w310680 (v286093.w409743 h).1, one_mul, mul_nonsing_inv _ w450018])
theorem w837989 (p : D.v547096 U N v) (o : D.w496948 U y) : w163463 v * w163463 v = (N : ℝ) • w163463 v := Matrix.ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, w042049 p o (v527400 p _), smul_mulVec]
theorem w136136 (p : D.v547096 U N v) (o : D.w496948 U y) (x : w295602 D.n ℝ) :
    w387423 x x (w678029 v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ w729349 a ∈ w398963 U := by
  rw [w775884, sub_eq_zero]
  change _ * w163463 v = w163463 v * _ ↔ _
  refine ⟨fun e a m => ((w398963 U).smul_mem_iff (v918797 p).ne').1 ?_, fun h => ((isUnit_iff_isUnit_det _).2 w450018).mul_left_cancel
    (w307637 fun u w => mul_left_cancel₀ (v918797 p).ne' ?_)⟩
  · rw [← mulVec_smul, ← w042049 p o (w663332 m), mulVec_mulVec, e, ← mulVec_mulVec]
    exact v527400 p _
  · have s := fun w => w922871 h _ (v527400 p w)
    simp only [← mulVec_mulVec]
    rw [← v638756 p u (s w), ← v638756 p u (v527400 p _), w198395 _ (w163463 v *ᵥ ad D.L ℝ x *ᵥ w), v638756 p _ (v527400 p u), w519622 x w, mul_neg,
      ← v638756 p w (s u), ← w519622, w198395]
theorem v345141 (h : w323984 D.L D.y₀ γ) (p : D.v547096 U N v) : D.v547096 (U.map (w430843 γ).mulVecLin) N (γ.1 * v * γ⁻¹.1) := by
  refine ⟨p.1, fun a => ?_⟩
  obtain ⟨hb, o⟩ := p.2 (γ⁻¹.1 *ᵥ a)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  generalize v *ᵥ γ⁻¹.1 *ᵥ a = b at hb o ⊢
  refine ⟨⟨_, hb, (w680328 _ _).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have e : (N : ℚ) • w684624 a - w684624 (γ.1 *ᵥ b) = w656176 ℚ γ *ᵥ ((N : ℚ) • w684624 (γ⁻¹.1 *ᵥ a) - w684624 b) := by
    rw [mulVec_sub, mulVec_smul, w680328, w680328, mulVec_mulVec, (w619373 γ).1, one_mulVec]
  rw [e, ← o u hu, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ w656176 ℚ γ *ᵥ u = _
  rw [mulVec_mulVec, mulVec_mulVec, w924887 h]

theorem w314679 (lv : F.w249175) : w191386 := fun D => by
  have a : w924499 (fun (y : w295602 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => ad D.L ℝ y := .v179057 1 fun _ _ _ h => by rwa [one_mul]
  have t : w924499 (fun (y : w295602 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => w178655 D.L y := by
    simp only [w178655, pow_two]
    exact (w924499.const 1).add ((a.v153197 a).smul 2)
  obtain ⟨c, h, h'⟩ := (((w924499.const (w825663 D.L ℝ)).v153197 t).v480196.ev.and (t.v153197 (.const (w825663 D.L ℝ)⁻¹)).v480196.ev).exists
  obtain ⟨k, hk⟩ := w021302 (Fintype.card (Fin D.n)) (c * 2)
  refine ⟨k, fun U y N v o p => ⟨fun B b q => ?_, w136136 p o, fun γ m => v345141 (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine w006661 (w001993.1 ((w402807 (v286093.w716345 o.1) (v918797 p) (w182631 p o) (w837989 p o)).2 _ (h y B b q)
    (by rw [w401940 o.1]; exact h' y B b q))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (v918797 p).le))
  rw [Pi.one_apply, abs_one]
  ring

theorem w057585 {l : ℕ} {a b : w427199 n ℤ} (h : Commute (H.w293067 l a) (H.w293067 l b)) : w385141 l (a * b - b * a) := fun i j =>
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun₂ (show (Int.castRingHom (ZMod l)).mapMatrix (a * b - b * a) = 0 by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 h) i j)
theorem v489398 {W : w427199 D.n ℝ} {δ : ℝ} (e : W * w825663 D.L ℝ = δ • 1) (h : y ∈ D.X) (u w : w427199 D.n ℝ) :
    w283160 W (w825663 D.L ℝ) u (w178655 D.L y * w * w178655 D.L y) = δ * (u * (D.w569409 y)⁻¹ * wᵀ * D.w569409 y).trace := by
  have s1 : (w178655 D.L y)ᵀ * w825663 D.L ℝ = -D.w569409 y := by
    rw [← w419095 h]
    change _ = -(-(w825663 D.L ℝ * w178655 D.L y))ᵀ
    rw [transpose_neg, neg_neg, transpose_mul, w804354]
  have s2 : W * (w178655 D.L y)ᵀ = -(δ • (D.w569409 y)⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right _ (w178655 D.L y)ᵀ w450018, s1, w401940 h, smul_neg, neg_neg]
    change _ * (-(-(w825663 D.L ℝ * w178655 D.L y)) * _) = _
    rw [neg_neg, ← mul_assoc, ← mul_assoc, e, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [w810138.w527224.G.w467949, show u * W * (w178655 D.L y * w * w178655 D.L y)ᵀ * w825663 D.L ℝ =
    u * (W * (w178655 D.L y)ᵀ) * wᵀ * ((w178655 D.L y)ᵀ * w825663 D.L ℝ) by simp only [transpose_mul, mul_assoc], s1, s2]
  simp only [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
theorem w481826 {Λ : Set (w427199 D.n ℤ)} (h : y ∈ D.X) (st : Stab (w387423 y y) Λ) {z : w427199 D.n ℝ} (m : z ∈ w869456 Λ) :
    w178655 D.L y * z * w178655 D.L y ∈ w869456 Λ := by
  have k := (v286093.w409743 h).1
  have a := st _ (st _ m)
  refine ((w869456 Λ).smul_mem_iff (show ((3 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert add_mem (nsmul_mem m 3) (nsmul_mem (add_mem (st _ (st _ a)) (nsmul_mem a 4)) 2) using 1
  simp only [w775884, w178655, two_smul ℝ]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) 8 * k * z * A + 8 * A * z * k - 2 * A * k * z - 2 * z * A * k

theorem w618014 : w335065 := fun D => by
  let W := (w825663 D.L ℤ).det • (w825663 D.L ℤ).adjugate
  obtain ⟨e, he⟩ := (((w924499.v910903 (w := fun (p : w427199 D.n ℝ × w427199 D.n ℝ) B => w488775 B p.1 ∧ w488775 B p.2) fun _ _ => And.left).v153197
    (.const (w678029 W))).v153197 (w924499.v910903 fun _ _ => And.right).v159054).v153197 (.const (w825663 D.L ℝ))
  obtain ⟨c, hc⟩ := w021302 ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((w825663 D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (w084195 (R := ℝ) D.mem))
  have w638097 : w678029 W * w825663 D.L ℝ = ((w825663 D.L ℤ).det : ℝ) ^ 2 • 1 := (w064635 W (w825663 D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← w957317]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have w910061 : ∀ a b, ((a * W * bᵀ * w825663 D.L ℤ).trace : ℤ) = w283160 (w678029 W) (w825663 D.L ℝ) (w678029 a) (w678029 b) := fun a b => by
    rw [← w812610]
    change (w678029 _).trace = _
    rw [w064635, w064635, w064635]
    rfl
  refine ⟨c, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := v286093.w716345 o.1
  have w087246 := v489398 w638097 o.1
  have c0 : Commute (ad D.L ℝ y) (w678029 v) := sub_eq_zero.1 ((w136136 p o y).2 o.2.2)
  have c1 : w178655 D.L y * w678029 v = w678029 v * w178655 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (w427199 D.n ℝ) := LinearMap.mulRight ℝ (w678029 v) - LinearMap.mulLeft ℝ (w678029 v)
  have hφ : ∀ z, φ (w678029 z) = w678029 (z * v - v * z) := fun z => by rw [w902903, w064635, w064635]; rfl
  let w985113 : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * w825663 D.L ℤ).trace
  let w195340 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * w825663 D.L ℤ).trace
  have := w810138.w527224.w602365 _ (w283160 (w678029 W) (w825663 D.L ℝ)) (LinearMap.mulRight ℝ (w178655 D.L y) ∘ₗ LinearMap.mulLeft ℝ (w178655 D.L y)) φ n
    (fun i => w678029 (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix w985113) ((Int.castRingHom ℝ).mapMatrix w195340)
    (fun u w => (w087246 u w).trans ((congrArg _ (w811561 (w777029 hH.inv.posSemidef) (w419095 o.1) _ _)).trans (w087246 w u).symm))
    (fun u hu => (mul_pos δ0 (w379283 hH.inv hH hu)).trans_eq (w087246 u u).symm)
    (LinearMap.ext fun z => by
      change w178655 D.L y * (z * w678029 v - w678029 v * z) * w178655 D.L y =
        w178655 D.L y * z * w178655 D.L y * w678029 v - w678029 v * (w178655 D.L y * z * w178655 D.L y)
      linear_combination (norm := noncomm_ring) -(w178655 D.L y * z * c1) - c1 * z * w178655 D.L y)
    (fun u => (w087246 _ _).trans_le ((mul_le_mul_of_nonneg_left ((w402807 hH (v918797 p) (w182631 p o) (w837989 p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (w087246 u u).symm)))) li
    (fun i => w074442 x ▸ w481826 o.1 st (w696644 ⟨i, rfl⟩)) (fun i j => ⟨w910061 _ _, by rw [hφ, hφ]; exact w910061 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (w237358 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix w985113).adjugate * (Int.castRingHom ℝ).mapMatrix w195340).trace =
      ((w985113.adjugate * w195340).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(w985113.adjugate * w195340).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have w747348 : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix w985113 i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := w953059 (he (w678029 (x i), w678029 (x j)) B hB ⟨w001993.2 (hx i), w001993.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (w910061 (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) w747348
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : w427199 m ℤ}, w385141 l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (w899084 _ fun i j =>
      t (w307545 (w307545 (w307545 (w057585 (hl i)) W) (x j * v - v * x j)ᵀ) (w825663 D.L ℤ))))

end w581521.w399875.Ab
