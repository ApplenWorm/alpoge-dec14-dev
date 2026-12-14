import P.M38144
import P.M62028
import P.M73942
set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G
open Matrix Complex Filter Topology Metric
open w581521.L NormedSpace
theorem w688729 {a : Type} [Fintype a] [DecidableEq a] {M x : Matrix a a ℝ} (hM : M.PosDef) (h : xᵀ * M = M * x)
    {v : a → ℝ} (e : exp x *ᵥ v = v) : x *ᵥ v = 0 := by
  by_contra h0
  have hd := w634777 x (M *ᵥ x *ᵥ v) v
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (f := fun s : ℝ => (M *ᵥ x *ᵥ v) ⬝ᵥ exp (s • x) *ᵥ v) one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, one_smul, e]) fun t _ => hd t
  have h1 : exp (t • x) = exp ((t / 2) • x) * exp ((t / 2) • x) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have h2 : (exp ((t / 2) • x))ᵀ * M = M * exp ((t / 2) • x) := by
    rw [← Matrix.exp_transpose, show ((t / 2) • x)ᵀ = M * ((t / 2) • x) * M⁻¹ by
      rw [Matrix.mul_smul, ← h, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ hM.det_pos.ne'.isUnit, transpose_smul],
      Matrix.exp_conj _ _ hM.isUnit, nonsing_inv_mul_cancel_right _ _ hM.det_pos.ne'.isUnit]
  have h4 := mulVec_injective_iff_isUnit.2 (Matrix.isUnit_exp ((t / 2) • x))
  rw [h1] at ht
  clear hd h1 e
  generalize exp ((t / 2) • x) = g at h2 h4 ht
  generalize x *ᵥ v = w at h0 ht
  have h3 := hM.dotProduct_mulVec_pos (x := g *ᵥ w) fun h5 => h0 (h4 (h5.trans (mulVec_zero _).symm))
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, ← mulVec_mulVec, dotProduct_comm] at ht
  exact h3.ne' ht
variable {n : ℕ} {L : w148367 n} {x y h u v : Fin n → ℝ} {a b : ℝ}
variable (L) in
abbrev w654877 (h : Fin n → ℝ) (a : ℝ) : Submodule ℝ (Fin n → ℝ) := Module.End.eigenspace (ad L ℝ h).mulVecLin a
theorem w719129 : v ∈ w654877 L h a ↔ ad L ℝ h *ᵥ v = a • v := Module.End.mem_eigenspace_iff
theorem w497292 (hu : u ∈ w654877 L h a) (w573381 : v ∈ w654877 L h b) : ad L ℝ u *ᵥ v ∈ w654877 L h (a + b) := by
  rw [w719129] at *
  rw [v511422, hu, w573381, w758509, smul_mulVec, mulVec_smul, add_smul]
theorem w412036 (hu : u ∈ w654877 L h a) (w573381 : v ∈ w654877 L h b) (e : a + b ≠ 0) : u ⬝ᵥ w825663 L ℝ *ᵥ v = 0 := by
  have := w519622 (L := L) h u v
  rw [w719129.1 hu, w719129.1 w573381, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left e
theorem w371773 (hy : y ∈ w715738 L) (e : v ⬝ᵥ w825663 L ℝ *ᵥ w178655 L y *ᵥ v = 0) : v = 0 := by_contra fun h0 => by
  have := hy.2.dotProduct_mulVec_pos h0
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at this
  exact this.ne' (neg_eq_zero.2 e)
theorem w314679 (hy : y ∈ w715738 L) (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    ∃ w ∈ W, ∀ u ∈ W, u ⬝ᵥ w825663 L ℝ *ᵥ w178655 L y *ᵥ (v - w) = 0 := by
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := (Matrix.toLinearMap₂' ℝ (w825663 L ℝ * w178655 L y)).flip
  have hB : ∀ w u, B w u = u ⬝ᵥ w825663 L ℝ *ᵥ w178655 L y *ᵥ w := fun w u => by
    rw [mulVec_mulVec]; exact Matrix.toLinearMap₂'_apply' (w825663 L ℝ * w178655 L y) u w
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.domRestrict₁₂ W W)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w hw =>
      Subtype.ext (w371773 hy ((hB _ _).symm.trans (LinearMap.congr_fun hw w)))) ((B v).domRestrict W)
  exact ⟨w, w.2, fun u hu => by
    rw [← hB, map_sub, LinearMap.sub_apply, sub_eq_zero]; exact (LinearMap.congr_fun hw ⟨u, hu⟩).symm⟩
theorem w439072 (hy : y ∈ w715738 L) (v : Fin n → ℝ) : w178655 L y *ᵥ w178655 L y *ᵥ v = v := by
  rw [mulVec_mulVec, w310680 hy.1, one_mulVec]
theorem w319779 (hy : y ∈ w715738 L) (e : w178655 L y *ᵥ h = -h) :
    (ad L ℝ h)ᵀ * -(w825663 L ℝ * w178655 L y) = -(w825663 L ℝ * w178655 L y) * ad L ℝ h := by
  rw [mul_neg, neg_mul, ← mul_assoc, w003932, mul_assoc (w825663 L ℝ) (w178655 L y), w582246 hy.1 h, e, w846479]
  simp only [neg_mul, mul_neg, mul_assoc]
theorem w187082 (hy : y ∈ w715738 L) (e : w178655 L y *ᵥ h = -h) (w573381 : v ∈ w654877 L h a) : w178655 L y *ᵥ v ∈ w654877 L h (-a) := by
  have := (w582246 hy.1).w059037 h v
  rw [w719129.1 w573381, e, w846479, neg_mulVec, mulVec_smul] at this
  rw [w719129, neg_smul, this, neg_neg]

theorem w789034 (hy : y ∈ w715738 L) (e : w178655 L y *ᵥ v = -v) : w178655 L y * exp (-ad L ℝ v) * w178655 L y = exp (ad L ℝ v) := by
  have h2 := w310680 hy.1
  have := Matrix.exp_conj (w178655 L y) (-ad L ℝ v) (IsUnit.of_mul_eq_one _ h2)
  rw [inv_eq_right_inv h2] at this
  rw [← this, ← w846479, ← (w582246 hy.1).w819044 h2, mulVec_neg, e, neg_neg]

variable (L) in
structure w279396 (x h : Fin n → ℝ) : Prop where
  mem : x ∈ w715738 L
  p : w178655 L x *ᵥ h = -h
  w881442 : ad L ℝ h ^ 3 *ᵥ x = ad L ℝ h *ᵥ x
  w692204 : ad L ℝ h * (ad L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad L ℝ h ^ 2 - 1) = 0
variable (L) in
def w476996 (h : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {w | ∃ u ∈ w654877 L h 1, ∃ z, w = ad L ℝ u *ᵥ z}
namespace w279396
variable (t : w279396 L x h)
include t
theorem up (w573381 : v ∈ w654877 L h a) (ha : 0 < a) : v = 0 ∨ a = 1 ∨ a = 2⁻¹ := by
  have h1 := congrArg (· *ᵥ v) t.w692204
  have h2 : (a * (a + 1) * (2 * a + 1) * ((a - 1) * (2 * a - 1))) • v = 0 := by
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, sq, one_mulVec, w719129.1 w573381, mulVec_smul, mulVec_sub,
      zero_mulVec] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Or.inr ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))).imp (fun h => by linarith)
      fun h => by linarith)
  · exact Or.inl h3
theorem w641148 (w573381 : v ∈ w654877 L h a) (ha : 1 < a) : v = 0 :=
  (t.up w573381 (by linarith)).resolve_right (by rintro (h | h) <;> linarith)
theorem w695145 (w573381 : v ∈ w654877 L h a) (ha : 0 < a) : v ∈ w654877 L h 1 ⊔ w654877 L h 2⁻¹ := by
  rcases t.up w573381 ha with rfl | rfl | rfl
  exacts [zero_mem _, Submodule.mem_sup_left w573381, Submodule.mem_sup_right w573381]
theorem v728589 : ad L ℝ x *ᵥ ad L ℝ h *ᵥ x = h := by
  have := t.p
  rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w605519 x h, mulVec_neg] at this
  linear_combination (norm := module) (-2⁻¹ : ℝ) • this
theorem v153280 : ∃ p ∈ w654877 L h 1, ∃ m ∈ w654877 L h (-1), ad L ℝ h *ᵥ x = p + m ∧ h = (2 : ℝ) • ad L ℝ p *ᵥ m := by
  have h1 := t.w881442
  have h2 := t.v728589
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  set r := ad L ℝ h *ᵥ x with hr
  have hp : (2⁻¹ : ℝ) • (r + ad L ℝ h *ᵥ r) ∈ w654877 L h 1 := by
    rw [w719129, mulVec_smul, mulVec_add, h1]; module
  have hm : (2⁻¹ : ℝ) • (r - ad L ℝ h *ᵥ r) ∈ w654877 L h (-1) := by
    rw [w719129, mulVec_smul, mulVec_sub, h1]; module
  refine ⟨_, hp, _, hm, by module, ?_⟩
  have h3 := v511422 (L := L) h x r
  rw [h2, ← hr, w567354, w567354, zero_add] at h3
  have h4 := v511422 (L := L) h x (ad L ℝ h *ᵥ r)
  rw [← h3, mulVec_zero, h1, h2, ← hr] at h4
  simp only [w758509, w512220, smul_mulVec, add_mulVec, mulVec_smul, mulVec_sub, w567354, w605519 (ad L ℝ h *ᵥ r) r]
  linear_combination (norm := module) (-1 : ℝ) • h4
theorem w755921 (w573381 : v ∈ w654877 L h 2⁻¹) : v ∈ w476996 L h := by
  obtain ⟨p, hp, m, hm, -, e⟩ := t.v153280
  have h1 := v511422 (L := L) p m v
  have h2 := w719129.1 w573381
  rw [t.w641148 (w497292 hp w573381) (by norm_num), mulVec_zero, add_zero] at h1
  rw [e, w758509, smul_mulVec, ← h1] at h2
  exact (Submodule.smul_mem_iff _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)).1
    (h2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, _, rfl⟩))
theorem w225675 (hy : y ∈ w715738 L) (e : ad L ℝ h *ᵥ w178655 L y *ᵥ h = 0) : w178655 L y *ᵥ h = -h := by
  obtain ⟨c⟩ := w240553 t.mem.2 (w319779 t.mem t.p)
  refine w304938 hy ((c.ext' fun a _ v w573381 => ?_).trans (w846479 h).symm)
  rw [neg_mulVec, w573381, ← add_eq_zero_iff_eq_neg]
  have h1 : ad L ℝ (w178655 L y *ᵥ h) *ᵥ v + a • v ∈ w654877 L h a := add_mem
    (by simpa using w497292 (w719129.2 (e.trans (zero_smul ℝ _).symm)) (w719129.2 w573381)) (Submodule.smul_mem _ _ (w719129.2 w573381))
  refine w371773 hy ?_
  have h2 := w519622 (L := L) h (ad L ℝ (w178655 L y *ᵥ h) *ᵥ v + a • v) (w178655 L y *ᵥ v)
  rw [w719129.1 h1, smul_dotProduct] at h2
  rw [mulVec_add, (w582246 hy.1).w059037, w439072 hy, mulVec_smul, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h2,
    add_neg_cancel]
theorem w754151 (hy : y ∈ v202846 L x) : ∃ b ∈ w476996 L h, ∃ a ∈ w476996 L h, ∃ y' ∈ v202846 L x, w178655 L y' *ᵥ h = -h ∧
    y = exp (ad L ℝ b) *ᵥ exp (ad L ℝ a) *ᵥ y' := by
  have hy0 : y ∈ w715738 L := connectedComponentIn_subset _ _ hy
  obtain ⟨c⟩ := w240553 t.mem.2 (w319779 t.mem t.p)
  obtain ⟨_, hw, hk⟩ := w314679 hy0 (w654877 L h 1 ⊔ w654877 L h 2⁻¹) h
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  set k := w178655 L y *ᵥ (h - (b + a)) with hk'
  have h1 : ∀ s, s < 0 → c.E s *ᵥ k = 0 := fun s hs => w371773 t.mem (by
    have h2 := w187082 t.mem t.p (w719129.2 (c.w335017 s k))
    have h3 := hk _ (t.w695145 h2 (neg_pos.2 hs))
    rw [← c.w086473 k, mulVec_sum (w825663 L ℝ), dotProduct_sum, c.w086473, Finset.sum_eq_single s
      (fun s' _ e => w412036 h2 (w719129.2 (c.w335017 s' k)) fun h => e (by linarith))
      fun e => by rw [c.w258110 e, zero_mulVec, mulVec_zero (w825663 L ℝ), dotProduct_zero]] at h3
    rwa [w198395])
  have h2 : ad L ℝ (h - (b + a)) *ᵥ k ∈ w654877 L h 1 ⊔ w654877 L h 2⁻¹ := by
    rw [← c.w086473 k, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h3 := w719129.2 (c.w335017 s k)
    rcases lt_or_ge s 0 with hs | hs
    · rw [h1 s hs, mulVec_zero]
      exact zero_mem _
    rw [w550753, w512220, sub_mulVec, add_mulVec, c.w335017]
    refine sub_mem ?_ (add_mem (t.w695145 (w497292 hb h3) (by linarith)) (t.w695145 (w497292 ha h3) (by linarith)))
    rcases hs.eq_or_lt with rfl | hs
    exacts [by rw [zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (t.w695145 h3 hs)]
  have h3 : ad L ℝ (h - (b + a)) *ᵥ k = 0 := w371773 hy0 (by
    rw [(w582246 hy0.1).w059037, ← hk', show w178655 L y *ᵥ k = _ from w439072 hy0 _, w605519 k]
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h2
    rw [← e]
    simp only [mulVec_neg, dotProduct_neg, mulVec_add, add_dotProduct, dotProduct_add, w412036 hp hp (by norm_num),
      w412036 hp hq (by norm_num), w412036 hq hp (by norm_num), w412036 hq hq (by norm_num), add_zero, neg_zero])
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [w605519, mulVec_smul, w719129.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.w641148 (w497292 hb ha) (by norm_num), w605519, w719129.1 hb]; module
  have w694113 : (exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a))) *ᵥ h = h - (b + a) := by
    rw [← mulVec_mulVec, w422105 (v := h) (by rw [e1, mulVec_neg, w758509, smul_mulVec, w567354]; simp), e1,
      w422105 (by rw [e2, mulVec_neg, w567354, neg_zero]), e2]
    abel
  have hν := (w206903 (L := L) b).mul (w206903 ((2 : ℝ) • a))
  have w033666 : exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a)) * (exp (ad L ℝ (-((2 : ℝ) • a))) * exp (ad L ℝ (-b))) = 1 := by
    rw [w846479, w846479, mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), w755093, one_mul, w755093]
  have hy' := w421469 (-((2 : ℝ) • a)) (w421469 (-b) hy)
  have hy1 := connectedComponentIn_subset _ _ hy'
  refine ⟨b, Submodule.subset_span ⟨b, hb, -h, by rw [mulVec_neg, w605519, w719129.1 hb]; module⟩, _,
    Submodule.smul_mem _ 2 (t.w755921 ha), _, hy', t.w225675 hy1 ?_, by simp only [mulVec_mulVec, ← mul_assoc] at w033666 ⊢; rw [w033666, one_mulVec]⟩
  have w574061 := mul_eq_one_comm.1 w033666
  have w727708 := (hν.v308409 w033666).w059037 (h - (b + a)) k
  rw [h3, mulVec_zero, ← w694113, mulVec_mulVec h, w574061, one_mulVec] at w727708
  rw [mulVec_mulVec y, (hν.v308409 w033666).w178655 w574061, ← mulVec_mulVec h, ← mulVec_mulVec, w694113, ← hk', ← w727708]
theorem w451289 (hc : ∀ y ∈ v202846 L x, ∃ Y, w178655 L x *ᵥ Y = -Y ∧ y = exp (ad L ℝ Y) *ᵥ x) (hy : y ∈ v202846 L x) :
    ∃ b ∈ w476996 L h, ∃ a ∈ w476996 L h, ∃ l ∈ w476996 L h, ∃ Y, w178655 L x *ᵥ Y = -Y ∧ (∀ u ∈ w654877 L h 1, ad L ℝ Y *ᵥ u = 0) ∧
      ad L ℝ Y *ᵥ h = 0 ∧ ad L ℝ Y *ᵥ ad L ℝ h *ᵥ x = 0 ∧
      y = (exp (ad L ℝ b) * exp (ad L ℝ a) * exp (ad L ℝ l) * exp (ad L ℝ Y)) *ᵥ x := by
  obtain ⟨b, hb, a, ha, y', hy', e, rfl⟩ := t.w754151 hy
  obtain ⟨Z, w512847, rfl⟩ := hc y' hy'
  have hθ := w582246 t.mem.1
  have w258792 := w310680 t.mem.1
  have h1 := w789034 t.mem w512847
  have h2 : Z ∈ w654877 L h 0 := by
    have h3 := w688729 t.mem.2 (x := ad L ℝ (Z + Z)) (v := h) (w319779 t.mem (by rw [mulVec_add, w512847, neg_add])) (by
      rw [w512220, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
      nth_rw 2 [← h1]
      rw [← mul_assoc, ← mul_assoc, ← (w206903 Z).w178655 (w755093 _), ← mulVec_mulVec, t.p, mulVec_neg, e, neg_neg])
    rw [w605519, mulVec_add] at h3
    rw [w719129]
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h3
  let 𝔩 := Submodule.span ℝ {w | ∃ u ∈ w654877 L h 1, ∃ z ∈ w654877 L h 1, w = ad L ℝ u *ᵥ w178655 L x *ᵥ z}
  have l1 : 𝔩 ≤ 𝔩.comap (w178655 L x).mulVecLin ⊓ (w654877 L h 0 ⊓ w476996 L h) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    refine ⟨?_, by simpa using w497292 hu (w187082 t.mem t.p hz), Submodule.subset_span ⟨u, hu, _, rfl⟩⟩
    show w178655 L x *ᵥ _ ∈ 𝔩
    rw [hθ.w059037, w439072 t.mem, w605519]
    exact neg_mem (Submodule.subset_span ⟨z, hz, u, hu, rfl⟩))
  obtain ⟨l, hl, h3⟩ := w314679 t.mem 𝔩 Z
  have w249717 : ∀ u v, (w178655 L x *ᵥ u) ⬝ᵥ w825663 L ℝ *ᵥ w178655 L x *ᵥ v = u ⬝ᵥ w825663 L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hθ.w825663 w258792]
  have h4 : ∀ u ∈ 𝔩, u ⬝ᵥ w825663 L ℝ *ᵥ (Z - l) = 0 := fun u hu => (w249717 _ _).symm.trans (h3 _ (l1 hu).1)
  have h5 : w178655 L x *ᵥ (Z - l) = -(Z - l) := eq_neg_of_add_eq_zero_left (w371773 t.mem (by
    have hm : w178655 L x *ᵥ (Z - l) + (Z - l) ∈ 𝔩 := by
      rw [mulVec_sub, w512847, show -Z - w178655 L x *ᵥ l + (Z - l) = -(w178655 L x *ᵥ l + l) by abel]
      exact neg_mem (add_mem (l1 hl).1 hl)
    rw [mulVec_add, w439072 t.mem, mulVec_add, dotProduct_add, h4 _ hm, h3 _ hm, add_zero]))
  have w911673 : ∀ u ∈ w654877 L h 1, ad L ℝ (Z - l) *ᵥ u = 0 := fun u hu => w371773 t.mem (by
    have h7 := h4 _ (Submodule.subset_span ⟨u, hu, _, zero_add (1 : ℝ) ▸ w497292 (sub_mem h2 (l1 hl).2.1) hu, rfl⟩)
    rw [w519622, w198395, w605519 u, neg_dotProduct, neg_neg] at h7
    exact h7)
  have h7 : ∀ u ∈ w654877 L h 1, ad L ℝ (Z - l) *ᵥ w178655 L x *ᵥ u = 0 := fun u hu => by
    have := hθ.w059037 (Z - l) u
    rwa [w911673 u hu, mulVec_zero, h5, w846479, neg_mulVec, eq_comm, neg_eq_zero] at this
  have w376869 : ad L ℝ (Z - l) *ᵥ l = 0 := Submodule.span_le (p := LinearMap.ker (ad L ℝ (Z - l)).mulVecLin) |>.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    show ad L ℝ (Z - l) *ᵥ _ = 0
    rw [v511422, w911673 u hu, h7 z hz, w611040, zero_mulVec, mulVec_zero, add_zero]) hl
  obtain ⟨p, hp, m, hm, e1, -⟩ := t.v153280
  refine ⟨b, hb, a, ha, l, (l1 hl).2.2, Z - l, h5, w911673, ?_, ?_, ?_⟩
  · rw [w605519, w719129.1 (sub_mem h2 (l1 hl).2.1), zero_smul, neg_zero]
  · rw [e1, mulVec_add, w911673 p hp, ← w439072 t.mem m, h7 _ (neg_neg (1 : ℝ) ▸ w187082 t.mem t.p hm), add_zero]
  · rw [mul_assoc _ (exp (ad L ℝ l)), ← Matrix.exp_add_of_commute _ _
      (sub_eq_zero.1 ((w343292 (Z - l) l).symm.trans (by rw [w376869, w611040]))).symm, ← w512220, add_sub_cancel, mulVec_mulVec,
      mulVec_mulVec]
end w279396

end w581521.w964983.G
