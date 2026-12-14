module
public import P.M09545

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [w523590 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [w523590 k'' G]

omit [w523590 k F] [w523590 k' E] in
theorem w518548 (m : v838904 k F k' E) {t : F} (h : Transcendental k t) : Transcendental k' (m.φ t) :=
  w148549.2 fun ⟨a, ha⟩ => w148549.1 h ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [w523590 k F] in
theorem w856254 {t : F} (h : Transcendental k t) : t ≠ 0 := fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [w523590 k F] [IsAlgClosed k'] [w523590 k' E] in
theorem w014092 (m : v838904 k F k' E) (t : F) : k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp, show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from
      funext m.comm, m.σ.surjective.range_comp]

omit [IsAlgClosed k] [w523590 k F] [IsAlgClosed k'] [w523590 k' E] in
theorem w670178 (m : v838904 k F k' E) (A : Subfield F) : finrank (A.map m.φ) E = finrank A F * m.v957260 := by
  rw [v838904.v957260, m.φ.fieldRange_eq_map, ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem w399969 (m : v838904 k F k' E) (Q : v921748 k' E) : m.Over Q (m.v163401 Q) := by
  obtain ⟨t, ht, -⟩ := w523590.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := w336342 (k := k) (Q.1.valuationSubring.comap m.φ) (fun z => by
    have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
    have a := Q.w350113 (w t)
    have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
    rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
      fun e => w148549.1 (w518548 m ht) ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
    exact a.not_ge b) fun a => (Q.w866371 _).1 (by rw [m.comm, Q.w621130])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem w754026 (P : v921748 k F) : ∃ t : F, Transcendental k t ∧ ∀ R : v921748 k F, 0 < R.v121985 t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := w523590.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := w306334 P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ w169090 (n • v749107 P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : v921748 k F, 0 < R.v121985 s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (w904456 (w856254 s2)).1 s1 R
    rw [← zpow_neg_one, R.w674486] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := w141057 i 0
  rw [map_zero, sub_zero, ← R'.v456744 (w856254 i)] at h
  rwa [e, ← k R' h]

theorem v838904.v327114 (m : v838904 k F k' E) : FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := w523590.ex (k := k) (F := F)
  have := w275895 (w518548 m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [w014092, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem v838904.v625252 (m : v838904 k F k' E) : 0 < m.v957260 := have := m.v327114; finrank_pos

theorem v838904.w667059 (n : v838904 k' E k'' G) (m : v838904 k F k' E) :
    (n.comp m).v957260 = n.v957260 * m.v957260 := by
  rw [mul_comm, v838904.v957260, ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact w670178 n _

theorem v838904.w425789 (m : v838904 k F k' E) : m.v957260 = 1 ↔ Function.Surjective m.φ := by
  rw [v838904.v957260, ← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff, top_le_iff,
    RingHom.fieldRange_eq_top_iff]

theorem v838904.v109832 (m : v838904 k F k' E) (Q : v921748 k' E) (P : v921748 k F) :
    m.Over Q P ↔ m.v163401 Q = P := ⟨fun h => v921748.w817781 fun f hf => (h f).1 ((w399969 m Q f).2 hf), fun h => h ▸ w399969 m Q⟩

theorem v838904.w007417 (m : v838904 k F k' E) {Q : v921748 k' E} {P : v921748 k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) : m.v163401 Q = P := (v921748.w817781 fun f hf => (w399969 m Q f).1 (h f hf)).symm

theorem v838904.w126749 (m : v838904 k F k' E) (Q : v921748 k' E) : 0 < m.e Q := by
  have h := (m.v163401 Q).w622521
  by_contra! c
  have := (v921748.w866371 _ _).2 ((w399969 m Q ((m.v163401 Q).u ^ (-1 : ℤ))).1 ((Q.w866371 _).1 (by
    rw [map_zpow₀, Q.w674486]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [v921748.w674486, h.2.1] at this
  omega

theorem v838904.w732177 (m : v838904 k F k' E) (Q : v921748 k' E) (f : F) :
    Q.v121985 (m.φ f) = m.e Q * (m.v163401 Q).v121985 f := by
  rcases eq_or_ne f 0 with rfl | w085608
  · simp [v921748.v121985]
  obtain ⟨-, u1, u0⟩ := (m.v163401 Q).w622521
  have z := zpow_ne_zero (-(m.v163401 Q).v121985 f) u0
  have k : ∀ n : ℤ, 0 ≤ Q.v121985 (m.φ ((f * (m.v163401 Q).u ^ (-(m.v163401 Q).v121985 f)) ^ n)) := fun n =>
    (Q.w866371 _).2 ((w399969 m Q _).2 ((v921748.w866371 _ _).1 (by
      rw [v921748.w674486, v921748.v232594 _ w085608 z, v921748.w674486, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.w674486, map_mul, Q.v232594 ((map_ne_zero _).2 w085608) ((map_ne_zero _).2 z),
    map_zpow₀, Q.w674486] at a b
  rw [v838904.e]
  linarith

theorem w509619 (m : v838904 k F k' E) (Q : v921748 k' E) (f : F) : Q.1 (m.φ f) < 1 ↔ (m.v163401 Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | w085608
  · simp
  rw [← Q.v456744 ((map_ne_zero _).2 w085608), ← v921748.v456744 _ w085608, m.w732177, mul_pos_iff_of_pos_left (m.w126749 Q)]

theorem v838904.w201548 (m : v838904 k F k' E) (Q : v921748 k' E) (f : F) :
    Q.ev (m.φ f) = m.σ ((m.v163401 Q).ev f) := by
  rcases le_or_gt ((m.v163401 Q).1 f) 1 with h | h
  · refine Q.w362701 ?_
    rw [← m.comm, ← map_sub, w509619]
    exact v921748.w350113 _ h
  · rw [v921748.w694623 _ h, map_zero, Q.w694623 (not_le.1 fun c => h.not_ge ((w399969 m Q f).1 c))]

theorem v838904.w113080 (n : v838904 k' E k'' G) (m : v838904 k F k' E) (Q : v921748 k'' G) :
    (n.comp m).v163401 Q = m.v163401 (n.v163401 Q) ∧ (n.comp m).e Q = n.e Q * m.e (n.v163401 Q) := by
  have h : (n.comp m).v163401 Q = m.v163401 (n.v163401 Q) :=
    ((n.comp m).v109832 _ _).1 fun f => (w399969 n Q _).trans (w399969 m _ f)
  exact ⟨h, by rw [v838904.e, h]; exact n.w732177 Q _⟩

theorem v838904.w831533 (P : v921748 k F) : (1 : v838904 k F k F).v163401 P = P := v838904.w007417 _ fun _ h => h

theorem v838904.w195690 (m : v838904 k F k' E) : Function.Surjective m.v163401 := fun P => by
  obtain ⟨t, ht, h⟩ := w754026 P
  obtain ⟨Q, hQ⟩ := w141057 (w518548 m ht) 0
  rw [map_zero, sub_zero, w509619] at hQ
  exact ⟨Q, (h _).1 ((v921748.v456744 _ (w856254 ht)).2 hQ)⟩

theorem v838904.w467770 (m : v838904 k F k' E) (P : v921748 k F) : {Q | m.v163401 Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := w754026 P
  exact (v926655 (w856254 (w518548 m ht))).subset fun Q hQ =>
    ((w509619 m Q t).2 ((v921748.v456744 _ (w856254 ht)).1 ((h _).2 hQ))).ne

theorem w408246 {A : Type} [AddCommMonoid A] (m : v838904 k F k' E) (P : v921748 k F) (f : v921748 k' E → A) :
    ∑ᶠ (Q) (_ : m.v163401 Q = P), f Q = ∑ Q ∈ (m.w467770 P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.w467770 P)

theorem w268605 (m : v838904 k F k' E) (P : v921748 k F) :
    m.pull (v749107 P) = ∑ Q ∈ (m.w467770 P).toFinset, m.e Q • v749107 Q := by
  rw [v838904.pull, Finsupp.linearCombination_single, one_smul, w408246]

open Classical in
theorem w658057 (m : v838904 k F k' E) (P : v921748 k F) (Q : v921748 k' E) :
    m.pull (v749107 P) Q = if m.v163401 Q = P then m.e Q else 0 := by
  simp [w268605, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem v838904.w239548 (m : v838904 k F k' E) (P : v921748 k F) :
    ∑ᶠ (Q) (_ : m.v163401 Q = P), m.e Q = m.v957260 := by
  classical
  obtain ⟨t, ht, h⟩ := w754026 P
  have p := (h P).2 rfl
  have a : (w269440 k t)⁺ = P.v121985 t • v749107 P := Finsupp.ext fun R => by
    change (w269440 k t R)⁺ = _
    rw [w042603, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (w269440 k' (m.φ t))⁺ = P.v121985 t • m.pull (v749107 P) := Finsupp.ext fun Q => by
    change (w269440 k' (m.φ t) Q)⁺ = _
    rw [w042603, m.w732177, Finsupp.smul_apply, w658057]
    have := m.w126749 Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := w978816 ht
  have d := w978816 (w518548 m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl, w014092, w670178,
    Nat.cast_mul, show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, w268605] at d
  rw [w408246]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem v838904.v961944.card {m : v838904 k F k' E} (h : m.v961944) (P : v921748 k F) :
    {Q | m.v163401 Q = P}.ncard = m.v957260 := by
  have := m.w239548 P
  rw [w408246, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.w467770 P)]
  simpa using this

theorem v838904.w875580 (m : v838904 k F k' E) (D : w385141 k F) (Q : v921748 k' E) :
    m.pull D Q = m.e Q * D (m.v163401 Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, w658057]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem v838904.w463895 (m : v838904 k F k' E) (D : w385141 k F) (f : F) :
    m.φ f ∈ w169090 (m.pull D) ↔ f ∈ w169090 D := by
  rcases eq_or_ne f 0 with rfl | w085608
  · simp
  simp only [w904456 w085608, w904456 ((map_ne_zero m.φ).2 w085608), m.w875580, m.w732177, ← mul_neg,
    mul_le_mul_iff_right₀ (m.w126749 _)]
  exact ⟨fun h => m.w195690.forall.2 h, fun h Q => h _⟩

theorem v838904.v989473 (m : v838904 k F k' E) (D : w385141 k F) : m.push (m.pull D) = m.v957260 • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm, w268605,
      map_sum, ← natCast_zsmul, ← m.w239548 P, w408246, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [v838904.push]

theorem v838904.w340909 (m : v838904 k F k' E) (D : w385141 k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;> simp_all [v838904.push, Finsupp.mapDomain_add]

theorem v838904.w283569 (m : v838904 k F k' E) (D : w385141 k F) :
    (m.pull D).degree = m.v957260 * D.degree := by
  rw [← m.w340909, m.v989473, map_nsmul, nsmul_eq_mul]

end w563048.V

end
