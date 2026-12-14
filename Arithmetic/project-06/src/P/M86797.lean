module
public import P.M60081
public import P.M89132
public import P.M37672
public import P.M39187
public import P.M31878

@[expose] public section

open w387988 w351061 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module
open scoped MatrixGroups Classical

namespace w461327.G
noncomputable section

variable {τ τ' τ'' : ℍ} {X X' : w935529} {p : ℕ}

theorem w621979 (τ : ℍ) : ∃ P : w196953, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (w062041 τ) (n := 6) (by norm_num)
  ⟨⟨τ, u, h⟩, rfl⟩

theorem w210145 (P : w196953) : w949631 P.τ = P.c₄ ^ 3 := by
  rw [← w506107, w383786, w196953.c₄, div_pow, ← pow_mul, P.w739387]

theorem w661059 (c : w192991 τ) (h : w891620 X τ τ') : w192991 τ' := by
  intro Y hY
  obtain ⟨k, hk⟩ := c _ (H.w528651 (H.w633604 h) (H.w528651 hY h))
  have d := h.1.ne'
  have e := congrArg (fun A ↦ X * A * X.adjugate) hk
  simp only [← mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at e
  simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one] at e
  have f (i j) : X.det * (X.det * Y i j) = k * (X.det * (1 : w935529) i j) := congrFun₂ e i j
  have a := f 0 0
  have b := f 1 1
  have a' := f 0 1
  have b' := f 1 0
  simp [d] at a b a' b'
  have : Y 1 1 = Y 0 0 := mul_left_cancel₀ d (mul_left_cancel₀ d (b.trans a.symm))
  refine ⟨Y 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

theorem w258025 (hp : p.Prime) (B : Option (Fin p)) (τ : ℍ) :
    w891620 (w893473 p B) τ (w932128 p B τ) ∧ (w893473 p B).det = p := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have := τ.im_pos
  cases B with
  | none =>
    refine ⟨⟨by simpa [w893473] using hp.pos, ?_⟩, by simp [w893473]⟩
    rw [w932128, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [w893473]
  | some k =>
    refine ⟨⟨by simpa [w893473] using hp.pos, ?_⟩, by simp [w893473]⟩
    rw [w932128, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [w893473]
    field_simp

theorem w655712 (hp : p.Prime) (h : w891620 X τ τ') (d : X.det = p) : ∃ B, w949631 (w932128 p B τ) = w949631 τ' := by
  obtain ⟨γ, x, hx, e⟩ := w243448.w470507 X h.1
  rw [d, Int.toNat_natCast] at hx
  have e1 := e τ
  have n : (X 1 0 * τ + X 1 1 : ℂ) ≠ 0 := fun n ↦ UpperHalfPlane.ne_zero _ (by rw [e1, n, div_zero])
  rw [h.2, mul_div_cancel_left₀ _ n] at e1
  have e2 : w949631 (w243448.w476284 x τ) = w949631 τ' := by
    rw [← UpperHalfPlane.ext e1]
    exact (ModularForm.w280800 _ _).symm
  have := w297130 hp (fun t ↦ w949631 t - w949631 τ') τ
  rw [Finset.prod_eq_zero hx (sub_eq_zero.2 e2), Finset.prod_eq_zero_iff] at this
  obtain ⟨B, -, hB⟩ := this
  exact ⟨B, sub_eq_zero.1 hB⟩

theorem w376621 (hp : p.Prime) (h : w891620 X τ τ') (d : X.det = p) (h' : w891620 X' τ τ'') (d' : X'.det = p)
    {M : w892617 p} (e : v040221 p X' = M * v040221 p X) : w949631 τ'' = w949631 τ' := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z : v040221 p (X' * X.adjugate) = 0 := by
    rw [H.w574632, H.w952884, e, mul_assoc, mul_adjugate, H.w019863, d]
    simp
  have w617143 (i j) : (p : ℤ) ∣ (X' * X.adjugate) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ z i j)
  choose g hg using w617143
  have w020316 : X' * X.adjugate = (p : ℤ) • Matrix.of g := by
    ext i j
    exact hg i j
  have w209388 : (Matrix.of g).det = 1 := by
    have := congrArg det w020316
    rw [det_mul, det_adjugate, det_smul, d, d', Fintype.card_fin] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 p0) (by linear_combination -this)
  have c := H.w528651 h' (H.w633604 h)
  rw [w020316, H.w074843 p0] at c
  rw [H.w936267 c (H.w919259 ⟨_, w209388⟩ τ')]
  exact ModularForm.w280800 _ _

def w696799 (τ : ℍ) (σ : RingAut ℂ) (M : w892617 p) : Prop := ∀ X τ', w891620 X τ τ' → X.det = p →
  ∃ X' τ'' M', w891620 X' τ τ'' ∧ X'.det = p ∧ σ (w949631 τ') = w949631 τ'' ∧ v040221 p X' * M = M' * v040221 p X

theorem w000423 {σ : RingAut ℂ} {M : w892617 p} (h : w696799 τ σ M) (n : ℕ) : w696799 τ (σ ^ n) (M ^ n) := by
  induction n with
  | zero => exact fun X τ' a b ↦ ⟨X, τ', 1, a, b, rfl, by simp⟩
  | succ n ih =>
    intro X τ' a b
    obtain ⟨w778853, t1, w064955, a1, w747348, c1, d1⟩ := h X τ' a b
    obtain ⟨w468464, t2, M2, a2, w583709, c2, d2⟩ := ih w778853 t1 a1 w747348
    refine ⟨w468464, t2, M2 * w064955, a2, w583709, by rw [pow_succ, ← c2, ← c1]; rfl, ?_⟩
    rw [pow_succ, ← mul_assoc, d2, mul_assoc, d1, mul_assoc]

theorem w950836 [Fact p.Prime] (hC : v089376) (hI : w378099) {σ : RingAut ℂ} {P P' : w196953} {M : w892617 p} (c : w192991 P.τ)
    (e : P'.τ = P.τ) (r : v667774 σ P P' p M) : w696799 P.τ σ M := by
  intro X τ' a b
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨Q, rfl⟩ := w621979 τ'
  obtain ⟨⟨Q', w087246, w105579⟩, q⟩ := hC σ Q
  obtain ⟨M', r', -⟩ := (q Q' (w661059 c a) w087246 w105579).2 p p1
  have w542547 : σ (w949631 Q.τ) = w949631 Q'.τ := by rw [w210145, w210145, map_pow, w087246]
  obtain ⟨X', x1, w838305, -, w862646⟩ := hI σ P Q P' Q' X c a (by rw [w210145, w210145, map_pow, r.1]) w542547
  rw [e] at x1
  rcases w862646 p M M' p1 r r' with x | x
  · exact ⟨X', _, M', x1, w838305.trans b, w542547, x⟩
  · exact ⟨X', _, -M', x1, w838305.trans b, w542547, by rw [x, neg_mul]⟩

section Field
variable {K : Type} [Field K] [NumberField K]

theorem w443253 {w : HeightOneSpectrum (𝓞 K)} {j : K} (h : w698702 w j < 0) : 1 < w.valuation K j := by
  have n : w.valuation K j ≠ 0 := fun n ↦ by simp [w698702, n] at h
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  simpa [w698702] using h

theorem w252195 (j : K) : {w : HeightOneSpectrum (𝓞 K) | w698702 w j < 0}.Finite :=
  (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun _ h ↦ w443253 h

theorem v812981 (j : K) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, ((max (-w698702 v j) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ K * ht j := by
  have d : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [ht, mul_div_cancel₀ _ d]
  rcases eq_or_ne j 0 with rfl | h
  · simp [w698702]
  · exact w017667.w533807 h s

theorem w732845 (hW : ∀ w : HeightOneSpectrum (𝓞 K), w784294 w ≤ finrank ℚ K) {j j' : K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), w698702 w j < 0 → w698702 w (6 * p : K) = 0 →
      p ≤ -w698702 w j ∨ p ≤ -w698702 w j') : p * w455305 p j ≤ finrank ℚ K * (ht j + ht j') := by
  have d : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [mul_add]
  refine le_trans ?_ (add_le_add (v812981 j (w252195 j).toFinset) (v812981 j' (w252195 j).toFinset))
  rw [w455305, v588094, finsum_eq_sum_of_support_subset _ (s := (w252195 j).toFinset), Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← add_mul, mul_div_right_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
    split_ifs with c
    · have a : (w784294 w : ℝ) / finrank ℚ K ≤ 1 := (div_le_one d).2 (by exact_mod_cast hW w)
      refine (mul_le_of_le_one_right p.cast_nonneg a).trans ?_
      have : (p : ℤ) ≤ max (-w698702 w j) 0 + max (-w698702 w j') 0 := by
        have := h w c.1 c.2
        omega
      exact_mod_cast this
    · have : (0 : ℤ) ≤ max (-w698702 w j) 0 + max (-w698702 w j') 0 := by omega
      rw [zero_div, mul_zero]
      exact_mod_cast this
  · intro w hw
    by_contra c
    have c' : ¬w698702 w j < 0 := by simpa using c
    simp [c'] at hw

theorem v537076 {w : HeightOneSpectrum (𝓞 K)} (p0 : p ≠ 0) (h : w698702 w (6 * p : K) = 0) : w.valuation K 2 = 1 := by
  have n : w.valuation K (6 * p) ≠ 0 := by simp [p0]
  have a : w.valuation K (6 * p) = 1 := by
    rw [← WithZero.exp_log n, neg_eq_zero.1 h, WithZero.exp_zero]
  have b (n : ℕ) : w.valuation K n ≤ 1 := by simpa using w.valuation_le_one (K := K) n
  rw [show (6 * p : K) = (2 : ℕ) * (3 * p : ℕ) by push_cast; ring, map_mul] at a
  exact_mod_cast (b 2).antisymm (a.ge.trans (mul_le_of_le_one_right' (b _)))

end Field

theorem w195994 (hW : w952240) (hE : Ext) (hC : v089376) (hI : w378099) : w875754 := by
  intro p hp K _ _ ι τ j w903925 hj
  have pp : p.Prime := hp.out
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  obtain ⟨Ψ, d1, d2, hΨ⟩ := v054334 p pp
  obtain ⟨w352017, -, -, w632733⟩ := hW K
  have eqv (w : HeightOneSpectrum (𝓞 K)) : ∃ O : ValuationSubring ℂ,
      (O.valuation.comap ι).IsEquiv (w.valuation K) := by
    obtain ⟨O, h⟩ := w632733 ι w
    exact ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (h x).1⟩
  refine ⟨fun φ s hd ↦ ?_, fun τ' j' X hj' c d ↦ w732845 (fun w ↦ (w352017 w).2) fun w a b ↦ ?_⟩
  · refine (w732845 (j' := 0) (fun w ↦ (w352017 w).2) fun w a b ↦ Or.inl ?_).trans_eq (by simp [ht])
    obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (w949631 τ) := hj ▸ e.one_lt_iff_one_lt.2 (w443253 a)
    have h2 : O.valuation 2 = 1 := by simpa [map_ofNat] using e.eq_one_iff_eq_one.2 (v537076 pp.ne_zero b)
    obtain ⟨⟨B, hB⟩, w573381⟩ := w854948 odd pp.one_lt d1 d2 hx h2 (hΨ τ)
    let Γ : Subgroup (RingAut ℂ) :=
      { carrier := {σ | ∀ x, σ (ι x) = ι x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} h h' x ↦ (congrArg a (h' x)).trans (h x)
        inv_mem' := fun {a} h x ↦ a.symm_apply_eq.2 (h x).symm }
    have act : ∀ σ ∈ Γ, ∃ M : w892617 p, w696799 τ σ M ∧ M ^ (2 * (p ^ 2 - 1)) = 1 := by
      intro σ hσ
      obtain ⟨P, P', M, c, rfl, e', r, m⟩ := s.fix σ hσ
      exact ⟨M, w950836 hC hI s.cm e' r, w527877 odd r.2.2.1 s.tr hd m⟩
    obtain ⟨F, m, pm, fix, hF⟩ := v718188 (O := O) (x := w949631 τ) pp Γ
      (Set.finite_range fun B ↦ w949631 (w932128 p B τ)) (N := 2 * (p ^ 2 - 1)) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, -⟩ := act σ hσ
        obtain ⟨X', t, -, x1, w838305, w862646, -⟩ := h _ _ (w258025 pp B τ).1 (w258025 pp B τ).2
        exact w862646 ▸ w655712 pp x1 w838305) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, h1⟩ := act σ hσ
        obtain ⟨X', t, M', x1, w838305, w862646, w023185⟩ := w000423 h _ _ _ (w258025 pp B τ).1 (w258025 pp B τ).2
        rw [h1, mul_one] at w023185
        exact w862646.trans (w376621 pp (w258025 pp B τ).1 (w258025 pp B τ).2 x1 w838305 w023185)) (by
        intro h
        rcases (Nat.Prime.dvd_mul pp).1 h with h | h
        · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
        · have := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) (dvd_pow_self p two_ne_zero)).1 h
          exact absurd (Nat.le_of_dvd one_pos this) (by omega)) ⟨B, rfl⟩ ⟨none, rfl⟩ hB (by
        rintro _ ⟨B, rfl⟩ _ ⟨B', rfl⟩ n
        exact w573381 B B' fun h ↦ n (by rw [h]))
    obtain ⟨f, rfl⟩ := (hE K ι).2 F fix
    have h1 : w.valuation K (f ^ p * j ^ m) = 1 := e.eq_one_iff_eq_one.1 (by simpa [hj] using hF)
    rw [map_mul, map_pow, map_pow] at h1
    have h3 := congrArg WithZero.log h1
    rw [WithZero.log_mul (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1), WithZero.log_pow,
      WithZero.log_pow, WithZero.log_one, nsmul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ m * -w698702 w j := ⟨-WithZero.log (w.valuation K f), by rw [w698702]; linear_combination h3⟩
    exact Int.le_of_dvd (by omega) (((Nat.prime_iff_prime_int.1 pp).dvd_or_dvd h4).resolve_left
      (by exact_mod_cast pm))
  · obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (w949631 τ) := hj ▸ e.one_lt_iff_one_lt.2 (w443253 a)
    obtain ⟨B, hB⟩ := w655712 pp c d
    have p0 : (0 : ℤ) < p := by omega
    rcases w766869 d1 d2 hx ((hΨ τ (w949631 τ')).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ B) (sub_eq_zero.2 hB.symm))) with h | h
    · have h1 : w.valuation K j' = w.valuation K (j ^ p) := e.eq_iff.1 (by simpa [hj, hj'] using h)
      have h3 : w698702 w j' = p * w698702 w j := by simp [w698702, h1]
      exact Or.inr (by nlinarith)
    · have h1 : w.valuation K (j' ^ p) = w.valuation K j := e.eq_iff.1 (by simpa [hj, hj'] using small h)
      have h3 : w698702 w j = p * w698702 w j' := by simp [w698702, ← h1]
      exact Or.inl (Int.le_of_dvd (by omega) ⟨-w698702 w j', by rw [h3, mul_neg]⟩)

end
end w461327.G
