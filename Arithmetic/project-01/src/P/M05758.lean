import P.M73811

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : w148367 n} {y y' z Y b : Fin n → ℝ}

variable (L) in
def w283160 (y : Fin n → ℝ) : Set (Fin n → ℝ) := {b | w728383 L y b ∧ (w814766 L y * (1 - ad L ℝ b)).PosDef}
variable (L) in
def w353116 (y b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ y
@[fun_prop] theorem w370994 {R : Type} [RCLike R] : Continuous (ad L R) := (w447472 L R).continuous_of_finiteDimensional
theorem w581412 (m : b ∈ w283160 L y) : IsUnit (1 - ad L ℝ b).det :=
  (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne m.2.det_pos.ne')).isUnit
theorem w392670 (m : b ∈ w283160 L y) : y' = w353116 L z b ↔ (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z :=
  ⟨fun e => by rw [e, w353116, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (w581412 m)],
    fun e => by rw [w353116, ← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (w581412 m), one_mulVec]⟩
theorem w762531 (m : b ∈ w283160 L y) : ContinuousAt (w353116 L y) b := by
  have a : ContinuousAt (fun b => (1 - ad L ℝ b)⁻¹) b := ContinuousAt.comp (f := fun b => 1 - ad L ℝ b)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (w581412 m).unit)) (by fun_prop)
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp (a.mul (by fun_prop))
theorem w498614 : Convex ℝ (w283160 L y) := convex_iff_forall_pos.2 fun a p b q s t hs ht e => ⟨by
  rw [w728383, mulVec_add, mulVec_smul, mulVec_smul, p.1, q.1]; module, by
  convert (p.2.smul hs).add (q.2.smul ht) using 1
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, w512220, w758509, w758509]
  congr 1
  linear_combination (norm := module) e.symm • (1 : Matrix (Fin n) (Fin n) ℝ)⟩
variable (h : y ∈ w715738 L)
include h
theorem w328778 : 0 ∈ w283160 L y ∧ y = w353116 L y 0 := by
  have : 0 ∈ w283160 L y := ⟨by simp [w728383], by simpa [w611040] using w396750 h⟩
  exact ⟨this, (w392670 this).2 (by simp [w611040])⟩
theorem v815630 {a : ℝ} {v : Fin n → ℝ} (s : ∀ v, 0 ≤ v ⬝ᵥ (w814766 L y * (1 - ad L ℝ b)) *ᵥ v) (e : ad L ℝ b *ᵥ v = a • v) (d : v ≠ 0) :
    a ≤ 1 := by
  have := s v
  rw [← mulVec_mulVec, show (1 - ad L ℝ b) *ᵥ v = (1 - a) • v by rw [sub_mulVec, e, one_mulVec]; module, mulVec_smul,
    dotProduct_smul] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this ((w396750 h).dotProduct_mulVec_pos d))
theorem w078212 (p : w728383 L y b) (s : ∀ v, 0 ≤ v ⬝ᵥ (w814766 L y * (1 - ad L ℝ b)) *ᵥ v)
    (e : (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ y) :
    b ∈ w283160 L y ∧ ∃ Y, w728383 L y Y ∧ y' = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  replace k : b = w357067 L y _ _ := k
  have lt : ∀ a : t, |a.1| < 1 := fun ⟨a, m⟩ => abs_lt.2 ⟨neg_one_lt_zero.trans (t1 a m).1,
    (v815630 h s (c.w335017 a y) (t1 a m).2).lt_of_ne (by
      rintro rfl
      have w : c.E 1 * ad L ℝ b = c.E 1 := (congrArg _ c.id.symm).trans ((map_mul _ _ _).symm.trans
        (c.ext _ _ fun x _ => by by_cases q : x = 1 <;> simp [q]))
      have := congrArg (c.E 1).mulVec e
      rw [mulVec_mulVec, mulVec_mulVec, mul_sub, mul_add, w, mul_one, sub_self, zero_mulVec, add_mulVec] at this
      exact (t1 1 m).2 (w755921 (eq_neg_of_add_eq_zero_left this.symm)))⟩
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear t1 c
  subst k
  have m : _ ∈ w283160 L y := ⟨p, o.w836540 h _ lt⟩
  exact ⟨m, _, w434698 h _, ((w392670 m).2 e).trans ((w392670 m).2 (o.v233583 h _ (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := abs_lt.1 (lt a)
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), mul_div_cancel₀ _ (by linarith)])).symm, o.v674267 h _ _⟩
theorem w858976 (m : b ∈ w283160 L y) : ∃ Y, w728383 L y Y ∧ w353116 L y b = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 :=
  (w078212 h m.1 m.2.posSemidef.dotProduct_mulVec_nonneg ((w392670 m).1 rfl)).2
theorem w524476 (p : w728383 L y Y) : ∃ b ∈ w283160 L y, exp (ad L ℝ Y) *ᵥ y = w353116 L y b := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  obtain ⟨t, -, o, k⟩ := spec h p c
  replace k : Y = w357067 L y _ _ := k
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear c
  subst k
  have m : _ ∈ w283160 L y := ⟨w434698 h _, o.w836540 h (fun a => (Real.exp a - 1) / (Real.exp a + 1)) fun a => by
    have := Real.exp_pos a
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩
  exact ⟨_, m, (w392670 m).2 (o.v233583 h _ _ fun a => by
    have := Real.exp_pos a
    field_simp
    ring)⟩
theorem w051491 : IsCompact {b | w728383 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (w814766 L y * (1 - ad L ℝ b)) *ᵥ v} := by
  refine w115587 (w396750 h) n ((isClosed_eq (by fun_prop) continuous_neg).inter (by
    change IsClosed {b | ∀ v, 0 ≤ v ⬝ᵥ (w814766 L y * (1 - ad L ℝ b)) *ᵥ v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))) fun b ⟨p, s⟩ => ?_
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  have := c.tr (1 - id * id) fun a m => by
    obtain ⟨v, d, k⟩ := c.w648953 a m
    have := v815630 h s k d
    have := v815630 h s (p.w648953 h k) fun q => d (by rw [← v594492 h v, q, mulVec_zero])
    change 0 ≤ 1 - a * a
    nlinarith
  rw [map_sub, map_mul, map_one, c.id, trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at this
  rwa [w814766, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg, w891079]
variable (L) in
def w355979 (y : Fin n → ℝ) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y' | ∃ b, (w728383 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (w814766 L y * (1 - ad L ℝ b)) *ᵥ v) ∧ ∃ z ∈ W, (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z}
theorem w382142 {W : Set (Fin n → ℝ)} (w : IsCompact W) : IsClosed (w355979 L y W) := by
  have := isCompact_iff_compactSpace.1 ((w051491 h).prod w)
  convert isClosedMap_snd_of_compactSpace (X := ↥({b | w728383 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (w814766 L y * (1 - ad L ℝ b)) *ᵥ v} ×ˢ W))
    {q | (1 - ad L ℝ q.1.1.1) *ᵥ q.2 = (1 + ad L ℝ q.1.1.1) *ᵥ q.1.1.2} (isClosed_eq (by fun_prop) (by fun_prop))
  exact Set.ext fun x => ⟨fun ⟨b, p, z, m, e⟩ => ⟨(⟨(b, z), p, m⟩, x), e, rfl⟩, fun ⟨⟨⟨_, p⟩, _⟩, e, r⟩ => ⟨_, p.1, _, p.2, r ▸ e⟩⟩
theorem w496040 : w355979 L y {y} = w353116 L y '' w283160 L y := Set.ext fun x =>
  ⟨fun ⟨b, p, z, m, e⟩ => by
    subst m
    exact ⟨b, (w078212 h p.1 p.2 e).1, ((w392670 (w078212 h p.1 p.2 e).1).2 e).symm⟩,
  fun ⟨b, m, e⟩ => ⟨b, ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, y, rfl, (w392670 m).1 e.symm⟩⟩
theorem w118672 (k : z ∈ w715738 L) (t : w178655 L z = w178655 L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := w343292 (L := L) y z
  rw [w203036 h (t ▸ w805931), w611040] at c
  have s : ad L ℝ z ^ 2 = ad L ℝ y ^ 2 := smul_right_injective _ two_ne_zero (add_left_cancel t)
  have a := h.1
  have a' := k.1
  have : (ad L ℝ y - ad L ℝ z) ^ 2 = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    generalize ad L ℝ y = A at *
    generalize ad L ℝ z = B at *
    rw [show (A - B) ^ 2 = 2 * (A ^ 2 - A * B) by linear_combination (norm := noncomm_ring) s - c]
    linear_combination (norm := noncomm_ring) 8 * (A * a) - 4 * (a * B) + 4 * (A * B * s) - 4 * (A * a') + 4 * (A * c * B) +
      4 * (A ^ 2 * s))
  by_contra q
  have r := (w396750 h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [w814766, neg_mulVec, ← mulVec_mulVec, mulVec_sub (w178655 L y), w805931, ← t, w805931, dotProduct_neg, star_trivial, w891079, w550753,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
theorem w062206 : v202846 L y = w353116 L y '' w283160 L y ∧ IsClosed (v202846 L y) := by
  suffices v202846 L y = w353116 L y '' w283160 L y from ⟨this, this ▸ w496040 h ▸ w382142 h isCompact_singleton⟩
  refine Set.Subset.antisymm ?_ ((w498614.isPreconnected.image _ fun b m => (w762531 m).continuousWithinAt).subset_connectedComponentIn
    ⟨0, (w328778 h).1, (w328778 h).2.symm⟩ (by
      rintro _ ⟨b, m, rfl⟩
      obtain ⟨Y, p, e, -⟩ := w858976 h m
      exact e ▸ p.w877376 h))
  let W := {z | w178655 L z = w178655 L y} ∩ ({z | ad L ℝ z ^ 3 = -ad L ℝ z} ∩ {z | (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0})
  have w : IsCompact W := w115587 (w396750 h) (-(ad L ℝ y ^ 2).trace) ((isClosed_eq (by unfold w178655; fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))) fun z m => by
      rw [w814766, neg_mulVec, ← mulVec_mulVec, ← show w178655 L z = w178655 L y from m.1, w805931, dotProduct_neg, w891079, ← pow_two,
        show ad L ℝ z ^ 2 = ad L ℝ y ^ 2 from smul_right_injective _ two_ne_zero (add_left_cancel m.1)]
  have w732350 : ∀ x ∈ w353116 L y '' w283160 L y, x ∉ w355979 L y W := by
    rintro _ ⟨b, m, rfl⟩ ⟨b', p, z, ⟨t, c, d⟩, e⟩
    replace t : w178655 L z = w178655 L y := t
    obtain ⟨Y, q, r, -⟩ := w858976 h m
    obtain ⟨-, Y', q', r', -⟩ := w078212 (y := z) ⟨c, show (w814766 L z).PosDef by rw [w814766, t]; exact h.2⟩ (by rw [w728383, t]; exact p.1)
      (by rw [w814766, t]; exact p.2) e
    obtain rfl := w460387 h q (by rw [w728383, ← t]; exact q') t (r.symm.trans r')
    replace d : (4 + (ad L ℝ z - ad L ℝ z) ^ 2).det = 0 := d
    rw [sub_self, zero_pow two_ne_zero, add_zero] at d
    exact (PosDef.ofNat 4).det_pos.ne' d
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (w496040 h ▸ w382142 h isCompact_singleton) (w382142 h w) (fun x m => ?_) (Set.eq_empty_of_forall_notMem fun x m =>
      w732350 x m.2.1 m.2.2)).resolve_right fun s => w732350 y ⟨0, (w328778 h).1, (w328778 h).2.symm⟩ (s (mem_connectedComponentIn h))
  obtain ⟨Y, p, z, k, t, rfl⟩ := w133764 h (connectedComponentIn_subset _ _ m)
  obtain ⟨b, q, e⟩ := w524476 k (Y := Y) (by rw [w728383, t]; exact p)
  by_cases d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0
  · exact .inr ⟨b, ⟨by rw [w728383, ← t]; exact q.1, by rw [w814766, ← t]; exact q.2.posSemidef.dotProduct_mulVec_nonneg⟩, z, ⟨t, k.1, d⟩,
      (w392670 q).1 e⟩
  · obtain rfl := w118672 h k t d
    exact .inl ⟨b, q, e.symm⟩

end w581521.L
