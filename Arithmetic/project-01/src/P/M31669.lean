import P.M32929
import P.M73942

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Finset
variable {n : ℕ} {L : w148367 n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def w814766 (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(w825663 L ℝ * w178655 L y)
variable (L) in
def w728383 (y H : Fin n → ℝ) : Prop := w178655 L y *ᵥ H = -H
theorem w533350 (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [v511422, a, c, w758509, smul_mulVec, mulVec_smul, add_smul]
theorem w755921 {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
theorem w936305 : w728383 L y H ↔ ad L ℝ y *ᵥ ad L ℝ y *ᵥ H = -H := by
  rw [w728383, w178655, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec]
  exact ⟨fun h => by linear_combination (norm := module) (2 : ℝ)⁻¹ • h, fun h => by rw [h]; module⟩
variable (h : y ∈ w715738 L)
include h
theorem w396750 : (w814766 L y).PosDef := h.2
theorem v594492 (v : Fin n → ℝ) : w178655 L y *ᵥ w178655 L y *ᵥ v = v := by rw [mulVec_mulVec, w310680 h.1, one_mulVec]
theorem w220697 : (w178655 L y)ᵀ * w825663 L ℝ = w825663 L ℝ * w178655 L y := by
  linear_combination (norm := noncomm_ring) (w582246 h.1).w825663 (w310680 h.1) * w178655 L y - (w178655 L y)ᵀ * w825663 L ℝ * w310680 h.1
theorem w203036 (e : w178655 L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := w755921 (by rw [← neg_mulVec, ← w950197 h.1, ← mulVec_mulVec, e])
theorem w383314 (w : Fin n → ℝ) : w728383 L y (ad L ℝ y *ᵥ w) := by rw [w728383, mulVec_mulVec, w606677 h.1, neg_mulVec]
theorem w728383.v034485 (p : w728383 L y H) : w178655 L y * ad L ℝ H = -(ad L ℝ H * w178655 L y) := by rw [w582246 h.1, p, w846479, neg_mul]
theorem w728383.sym (p : w728383 L y H) : (ad L ℝ H)ᵀ * w814766 L y = w814766 L y * ad L ℝ H := by
  rw [w814766]
  linear_combination (norm := noncomm_ring) w825663 L ℝ * p.v034485 h - w003932 (L := L) H * w178655 L y
theorem w728383.w648953 (p : w728383 L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ w178655 L y *ᵥ v = -m • w178655 L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.v034485 h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem w728383.le (p : w728383 L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ w447472 L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', w747348, w583709⟩, rfl⟩
      exact ⟨_, add_le_add a1 w747348, w533350 a2 w583709⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.w122294 a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.w859079 (p.w648953 h e)
  nth_rw 1 [w178655] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.w122294 e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← v594492 h v, ← r, mulVec_zero])

omit h
variable (L) in
def v054026 (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ w178655 L y *ᵥ e
variable (L) in
structure w835098 (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  w067924 : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ w178655 L y *ᵥ e j = 0)
  w433116 : ∀ i, ad L ℝ (y - ∑ j, (e j + w178655 L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ w178655 L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem w811835 (e : Fin n → ℝ) : w728383 L y (v054026 L y e) := by
  rw [w728383, v054026, mulVec_smul, (w582246 h.1).w059037, v594492 h, w605519, smul_neg]

theorem spec (p : w728383 L y H) (c : w609625 (w814766 L y) (ad L ℝ H)) : ∃ t : Finset ℝ, (∀ a ∈ t, 0 < a ∧ c.E a *ᵥ y ≠ 0) ∧
    w835098 L y (fun a : t => c.E a *ᵥ y) ∧ H = ∑ a : t, a.1 • v054026 L y (c.E a *ᵥ y) := by
  classical
  obtain ⟨J, w513829⟩ : ∃ J : ℝ → Fin n → ℝ, ∀ a, c.E a *ᵥ y = J a := ⟨_, fun _ => rfl⟩
  simp only [w513829]
  have f1 : ∀ a, ad L ℝ H *ᵥ J a = a • J a := fun a => w513829 a ▸ c.w335017 a y
  have f2 : ∀ a, w178655 L y *ᵥ J a = J (-a) := fun a => by
    have := congrArg (· *ᵥ y) (c.w731930 c (φ := Neg.neg) (fun _ _ _ e => p.w648953 h e) fun x => if x = -a then 1 else 0)
    simp only [← mulVec_mulVec, w805931, Function.comp_def, neg_inj] at this
    rw [← w513829, ← w513829]; exact this.symm
  have w816711 : ∀ w β ν, ad L ℝ H *ᵥ w = β • w → c.E ν *ᵥ ad L ℝ w *ᵥ y = ad L ℝ w *ᵥ J (ν - β) := fun w β ν e => by
    have := congrArg (· *ᵥ y) (c.w731930 c (φ := (β + ·)) (fun _ _ _ e' => w533350 e e') fun x => if x = ν then 1 else 0)
    simp only [← mulVec_mulVec, Function.comp_def, ← eq_sub_iff_add_eq'] at this
    rw [← w513829]; exact this
  have w085608 : ∀ a, a ∉ c.s → J a = 0 := fun a m => by rw [← w513829, c.w258110 m, zero_mulVec]
  have g : ∀ a a', a + a' ≠ 0 → ad L ℝ (J a) *ᵥ J a' = 0 := fun a a' z => by
    obtain ⟨ν, rfl⟩ : ∃ ν, a' = ν - a := ⟨a + a', by ring⟩
    replace z : ν ≠ 0 := by simpa using z
    have k : ∀ i : ℕ, ad L ℝ (J a) *ᵥ J (ν - a) = ad L ℝ (J (a + i * ν)) *ᵥ J (ν - (a + i * ν)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have := congrArg (c.E ν *ᵥ ·) (w203036 h (w := J (a + i * ν) + J (-(a + i * ν))) (by rw [mulVec_add, f2, f2, neg_neg, add_comm]))
        simp only [w605519 y, w512220, add_mulVec, mulVec_neg, mulVec_add, w816711 _ _ _ (f1 _), mulVec_zero] at this
        rw [ih, show a + (i + 1 : ℕ) * ν = ν - -(a + i * ν) by push_cast; ring, sub_sub_cancel, w605519 (J (ν - _))]
        linear_combination (norm := module) -this
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (Set.infinite_range_of_injective (f := fun i : ℕ => a + i * ν) fun i j e =>
      Nat.cast_injective (mul_right_cancel₀ z (add_left_cancel e))).exists_notMem_finset c.s
    rw [k i, w085608 _ m, w611040, zero_mulVec]
  have w182488 : ∀ a, ad L ℝ (J a) *ᵥ y = ad L ℝ (J a) *ᵥ J (-a) := fun a => by
    rw [← c.w086473 y, mulVec_sum]
    simp only [w513829]
    exact sum_eq_single _ (fun a' _ e => g _ _ fun z => e (eq_neg_of_add_eq_zero_right z)) fun m => by rw [w085608 _ m, mulVec_zero]
  have w544219 : ∀ a, ad L ℝ y *ᵥ (J a - J (-a)) = v054026 L y (J a) := fun a => by
    rw [v054026, f2, mulVec_sub, w605519 y, w605519 y, w182488, w182488, neg_neg a, w605519 (J (-a))]; module
  let t := c.s.filter fun a => 0 < a ∧ J a ≠ 0
  have dec : ∀ f : ℝ → ℝ, c.F f *ᵥ y = f 0 • J 0 + ∑ a : t, (f a • J a + f (-a) • J (-a)) := fun f => by
    have n0 : ∀ a, J a ≠ 0 → J (-a) ≠ 0 := fun a z e => z (by rw [← neg_neg a, ← f2, e, mulVec_zero])
    rw [sum_coe_sort t fun a => f a • J a + f (-a) • J (-a), sum_add_distrib, ← sum_image (s := t) (g := Neg.neg)
      (f := fun a => f a • J a) neg_injective.injOn, ← sum_union, ← sum_insert (f := fun a => f a • J a),
      ← congrArg (c.F f).mulVec (c.w086473 y), mulVec_sum]
    · simp only [w513829, c.v987712 (f1 _)]
      refine sum_congr_of_eq_on_inter (fun a m q => smul_eq_zero_of_right _ (by_contra fun z => q ?_))
        (fun a _ m => smul_eq_zero_of_right _ (w085608 a m)) fun _ _ _ => rfl
      rcases lt_trichotomy a 0 with l | rfl | l
      exacts [mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨-a, mem_filter.2 ⟨by_contra fun m => n0 a z (w085608 _ m), neg_pos.2 l,
        n0 a z⟩, neg_neg a⟩)), mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨m, l, z⟩))]
    · simp [t]
    · refine disjoint_left.2 fun a m q => ?_
      obtain ⟨a', q', rfl⟩ := mem_image.1 q
      linarith [(mem_filter.1 m).2.1, (mem_filter.1 q').2.1]
  have w603763 : ∀ a : t, 0 < a.1 := fun a => (mem_filter.1 a.2).2.1
  refine ⟨t, fun a m => (mem_filter.1 m).2, ⟨fun i j => ⟨g _ _ (add_pos (w603763 i) (w603763 j)).ne', fun z => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [f2]; exact g _ _ fun e => z (Subtype.ext (add_neg_eq_zero.1 e))
  · have := dec 1
    simp only [map_one, one_mulVec, Pi.one_apply, one_smul] at this
    simp only [f2, sub_eq_of_eq_add this]
    exact g _ _ (by rw [zero_add]; exact (w603763 i).ne')
  · have k := w816711 (v054026 L y (J i)) 0 i (by rw [v054026, f2, mulVec_smul, w533350 (f1 _) (f1 _), add_neg_cancel, smul_comm])
    rw [w605519, ← w544219, w936305.1 (show w728383 L y (J i - J (-i)) by rw [w728383, mulVec_sub, f2, f2, neg_neg, neg_sub]), neg_neg, mulVec_sub,
      c.w859079 (f1 _), c.w122294 (f1 _) (by linarith [w603763 i] : -i.1 < i.1).ne, sub_zero, sub_zero, w544219, v054026, w758509, smul_mulVec] at k
    linear_combination (norm := module) (2 : ℝ)⁻¹ • k
  · have := congrArg (ad L ℝ y *ᵥ ·) (dec id)
    simp only [c.id, w605519 H, mulVec_neg, w936305.1 p, neg_neg, id, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mulVec_sum, mulVec_smul, w544219] at this
    exact this

end w581521.L
