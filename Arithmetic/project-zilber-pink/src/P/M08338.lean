import P.M02694

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.w328453
open w245920 Finset
variable {p : ℕ} [Fact p.Prime] {u u' : w938593 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem w787915 {k : Type} [CommRing k] [IsDomain k] {q : ℕ} (g : ℕ → PowerSeries k)
    (h : ∑ i ∈ range q, g i ^ q * PowerSeries.X ^ i = 0) : ∀ i ∈ range q, g i = 0 := by
  classical
  by_contra! z
  obtain ⟨i, m, l⟩ := exists_min_image ((range q).filter (g · ≠ 0)) (fun i => q * (g i).order.toNat + i)
    (z.imp fun _ => mem_filter.2)
  have o : ∀ i, g i ≠ 0 → (g i ^ q * PowerSeries.X ^ i).order = ((q * (g i).order.toNat + i : ℕ) : ℕ∞) := fun i a => by
    rw [PowerSeries.order_mul, PowerSeries.order_pow, PowerSeries.order_X_pow, ← PowerSeries.coe_toNat_order a]
    simp
  obtain ⟨m1, w066881⟩ := mem_filter.1 m
  refine (PowerSeries.order_eq_nat.1 (o i w066881)).1 ((sum_eq_single_of_mem i m1 fun j a b => ?_).symm.trans
    ((map_sum _ _ _).symm.trans ((congrArg _ h).trans (map_zero _))))
  by_cases c : g j = 0
  · rw [c, zero_pow (Nat.ne_zero_of_lt (mem_range.1 a)), zero_mul, map_zero]
  refine PowerSeries.coeff_of_lt_order _ (o j c ▸ Nat.cast_lt.2 ((l j (mem_filter.2 ⟨a, c⟩)).lt_of_ne fun y => b ?_))
  simpa [Nat.mod_eq_of_lt (mem_range.1 a), Nat.mod_eq_of_lt (mem_range.1 m1)] using congrArg (· % q) y.symm
theorem w504903 (h : w816339 u e t) (i j : ℕ) : t (i + j) ^ p ^ j = t i :=
  j.rec (by simp) fun j ih => by rw [pow_succ', pow_mul]; exact (congrArg (· ^ p ^ j) (h.2 (i + j))).trans ih
theorem w283281 (h : w816339 u e t) (j : ℕ) : t j ^ p ^ j = e .X := by simpa [h.1] using w504903 h 0 j
theorem pp (j : ℕ) : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
theorem w951349 (u : w938593 p) : u.v.ν p < 1 := u.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))
def w772616 (u : w938593 p) : Subring ℂ where
  carrier := {x | u.v.ν x ≤ 1}
  one_mem' := u.v.ν.map_one.le
  zero_mem' := u.v.ν.map_zero.trans_le zero_le_one
  neg_mem' := (u.v.ν.map_neg _).trans_le
  mul_mem' := fun a b => (u.v.ν.map_mul _ _).trans_le (mul_le_one₀ a (u.v.ν.nonneg _) b)
  add_mem' := fun a b => (u.v.w173738 _ _).trans (max_le a b)
theorem w856043 {R : Type} [CommRing R] (φ : R →+* ℂ) (h : ∀ r, φ r ∈ w772616 u) {x : ℂ} (i : φ.IsIntegralElem x) : x ∈ w772616 u := by
  obtain ⟨f, m, z⟩ := i
  by_contra y
  replace y : 1 < u.v.ν x := not_le.1 y
  have x0 : x ≠ 0 := fun w => by simp [w, zero_le_one.not_gt] at y
  rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  have : ∑ i ∈ range f.natDegree, φ (f.coeff i) * x⁻¹ ^ (f.natDegree - (i + 1)) ∈ w772616 u := sum_mem fun i _ =>
    mul_mem (h _) (pow_mem (show u.v.ν _ ≤ 1 by rw [map_inv₀]; exact inv_le_one_of_one_le₀ y.le) _)
  refine y.not_ge (le_of_eq_of_le (congrArg _ (mul_right_cancel₀ (pow_ne_zero f.natDegree x0) ?_)) (neg_mem this))
  rw [neg_mul, sum_mul]
  refine (congrArg (x * ·) z.symm).trans ?_
  beta_reduce
  rw [mul_neg, mul_sum]
  refine congrArg _ (sum_congr rfl fun i a => ?_)
  rw [inv_pow, pow_sub₀ _ x0 (mem_range.1 a), mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ x0),
    Nat.succ_eq_add_one]
  ring
abbrev w661631 (e : PowerSeries u.W →+* ℂ) (x ζ : ℂ) : Subring ℂ := Subring.closure (e.range ∪ {x, ζ} : Set ℂ)
theorem w377413 (h : w816339 u e t) (g : w043453 u e u' s) (j : ℕ) {r : ℂ} (m : r ∈ w661631 e (t j) 1) (l : u'.v.ν (s r) < 1) :
    ∃ r' ∈ w661631 e (t j) 1, r = p * r' := by
  have hp : p.Prime := Fact.out
  obtain ⟨P, rfl⟩ : r ∈ (Polynomial.eval₂RingHom e (t j)).range := Subring.closure_le.2 (by
    rintro _ (⟨f, rfl⟩ | rfl | rfl)
    exacts [⟨.C f, Polynomial.eval₂_C _ _⟩, ⟨.X, Polynomial.eval₂_X _ _⟩, one_mem _]) m
  have w097175 := Polynomial.monic_X_pow_sub_C (PowerSeries.X : PowerSeries u.W) (pp (p := p) j).ne'
  obtain ⟨f, q⟩ : ∃ f : ℕ → PowerSeries u.W, Polynomial.eval₂RingHom e (t j) P = ∑ i ∈ range (p ^ j), e (f i) * t j ^ i := by
    refine ⟨_, Eq.trans ?_ (Polynomial.eval₂_eq_sum_range' e ((Polynomial.natDegree_modByMonic_lt P w097175 fun y => (pp (p := p) j).ne'
      (by simpa using congrArg Polynomial.natDegree y)).trans_eq Polynomial.natDegree_X_pow_sub_C) _)⟩
    conv_lhs => rw [← P.modByMonic_add_div (Polynomial.X ^ p ^ j - Polynomial.C PowerSeries.X)]
    simp [w283281 h]
  rw [q] at l ⊢
  have v1 : ∀ f, s (e f) ∈ w772616 u' := fun f => ((u'.hW _).1 (g f).1).2
  have v2 : s (t j) ∈ w772616 u' := (pow_le_one_iff_of_nonneg (u'.v.ν.nonneg _) (pp (p := p) j).ne').1 (by
    rw [← map_pow, ← map_pow, w283281 h]; exact v1 _)
  have lt : ∀ w : w772616 u', u'.v.ν (p * w : w772616 u').1 < 1 := fun w =>
    (u'.v.ν.map_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (u'.v.ν.nonneg _) (w951349 u') w.2)
  haveI := CharP.quotient (w772616 u') p fun y => y.exists_right_inv.elim fun w a => by simpa [a] using lt w
  obtain ⟨w, a⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (Ideal.span {(p : w772616 u')})
    (∑ i ∈ range (p ^ j), (⟨_, v1 (f i)⟩ * ⟨_, v2⟩ ^ i) ^ p ^ j) = Ideal.Quotient.mk _ ((∑ i ∈ range (p ^ j), ⟨_, v1 (f i)⟩ * ⟨_, v2⟩ ^ i) ^ p ^ j) by
      simp only [map_sum, map_pow, sum_pow_char_pow]))
  have d := (g (∑ i ∈ range (p ^ j), f i ^ p ^ j * .X ^ i)).2.1 (by
    rw [show s (e _) = (p * w : w772616 u').1 + s (∑ i ∈ range (p ^ j), e (f i) * t j ^ i) ^ p ^ j by
      rw [← a]; simp [mul_pow, ← w283281 h j, pow_right_comm]]
    exact (u'.v.w173738 _ _).trans_lt (max_lt (lt w) ((map_pow _ _ _).trans_lt (pow_lt_one₀ (u'.v.ν.nonneg _) l (pp j).ne'))))
  have k : ∀ f : PowerSeries u.W, (p : PowerSeries u.W) ∣ f ↔ f.map (Ideal.Quotient.mk (Ideal.span {(p : u.W)})) = 0 := fun f => by
    refine ⟨fun ⟨c, y⟩ => by
      rw [y, map_mul, ← map_natCast PowerSeries.C, PowerSeries.map_C, Ideal.Quotient.mk_singleton_self, map_zero, zero_mul], fun y => ?_⟩
    choose c hc using fun n => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((PowerSeries.coeff_map _ n f).symm.trans ((congrArg _ y).trans (map_zero _))))
    exact ⟨.mk c, PowerSeries.ext fun n => by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hc]⟩
  have k' : ∀ a : u.W, a ∈ Ideal.span {(p : u.W)} ↔ u'.v.ν (s (e (.C a))) < 1 := fun a => by
    rw [(g _).2, k, PowerSeries.map_C, map_eq_zero_iff _ PowerSeries.C_injective, Ideal.Quotient.eq_zero_iff_mem]
  haveI : (Ideal.span {(p : u.W)}).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (by simp [k']), fun {a b} y => by
    simp only [k', map_mul] at y ⊢
    by_contra! z
    exact (one_le_mul_of_one_le_of_one_le z.1 z.2).not_gt y⟩
  choose! c hc using fun i m => (k (f i)).2 (w787915 (fun i => (f i).map _) (by simpa using (k _).1 d) i m)
  exact ⟨∑ i ∈ range (p ^ j), e (c i) * t j ^ i, sum_mem fun i _ => mul_mem (Subring.subset_closure (.inl ⟨_, rfl⟩))
    (pow_mem (Subring.subset_closure (.inr (.inl rfl))) _), by
      rw [mul_sum]; exact sum_congr rfl fun i m => by rw [hc i m, map_mul, map_natCast, mul_assoc]⟩
theorem w539601 (a : w676963 u e O) (h : w816339 u e t) (j : ℕ) {ζ : ℂ} (z : ζ ^ p ^ j = 1) : w661631 e (t j) ζ ≤ O := Subring.closure_le.2 (by
  have k : ∀ f, IsIntegral e.range (e f) := fun f => isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range))
  rintro _ (⟨f, rfl⟩ | rfl | rfl)
  exacts [(a.int _).2 (k f), (a.int _).2 (.of_pow (pp j) (w283281 h j ▸ k _)), (a.int _).2 (.of_pow (pp j) (z ▸ isIntegral_one))])
theorem w257358 {R R' : Subring ℂ} (l : R ≤ R') {x : ℂ} (i : IsIntegral R x) : IsIntegral R' x :=
  i.map_of_comp_eq (Subring.inclusion l) (RingHom.id ℂ) rfl
theorem v666667 (w057762 : w491011) (fr : w021657) (h2 : 2 < p) (a : w676963 u e O) (h : w816339 u e t) (j : ℕ) {ζ x : ℂ} (z : ζ ^ p ^ j = 1) (o : x ∈ O)
    (m : x ∈ Subfield.closure (e.range ∪ {t j, ζ} : Set ℂ)) : x ∈ w661631 e (t j) ζ := by
  obtain ⟨O', _, _, _, e', i, r⟩ := w057762 p u e t O h2 a h j ζ z
  have := (fr O' e' ∅ i nofun).1
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 m
  obtain ⟨y, rfl⟩ := r.ge hy
  obtain ⟨w, rfl⟩ := r.ge hw
  letI := e'.toAlgebra
  let φ : FractionRing (PowerSeries O') →ₐ[PowerSeries O'] ℂ := IsFractionRing.liftAlgHom (g := Algebra.ofId _ ℂ) i
  have q : φ (algebraMap _ _ y / algebraMap _ _ w) = e' y / e' w := by rw [map_div₀, φ.commutes, φ.commutes]; rfl
  obtain ⟨f, w097175, ev⟩ := w257358 (R' := e'.range) (fun x v => r.ge (Subring.subset_closure (.inl v))) ((a.int _).1 o)
  obtain ⟨f', rfl, -, w524794⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := e'.rangeRestrict)
    (Polynomial.map_surjective _ e'.rangeRestrict_surjective f) w097175
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((isIntegral_algHom_iff φ φ.injective).1
    (q ▸ (⟨f', w524794, (Polynomial.eval₂_map _ _ _).symm.trans ev⟩ : IsIntegral (PowerSeries O') (e' y / e' w))))
  exact r.le ⟨c, by rw [← q, ← hc, φ.commutes]; rfl⟩
theorem v144756 (a : w676963 u e O) (F : ℕ → Subfield ℂ) (w097175 : Monotone F) (l : ∀ f, e f ∈ F 0) :
    IsAlgClosure ↥(⨆ j, F j) ℂ ∧ ∀ x, x ∈ ⨆ j, F j ↔ ∃ j, x ∈ F j :=
  ⟨⟨inferInstance, ⟨fun x => (a.alg x).ringHom_of_comp_eq (e.range.subtype.codRestrict _ fun ⟨_, f, y⟩ => le_iSup F 0 (y ▸ l f))
    (RingHom.id ℂ) (fun _ _ y => Subtype.ext (congrArg (fun z : ↥(⨆ j, F j) => z.1) y)) rfl⟩⟩, fun _ => Subfield.mem_iSup_of_directed w097175.directed_le⟩
theorem w329744 (a : w676963 u e O) {σ : w509195} (h : σ ∈ w612381 e) {x : ℂ} (m : x ∈ O) : σ x ∈ O :=
  (a.int _).2 (((a.int _).1 m).map (⟨σ.toRingHom, fun ⟨_, f, y⟩ => y ▸ h f⟩ : ℂ →ₐ[e.range] ℂ))
theorem w274364 (a : w676963 u e O) {x : ℂ} (i : IsIntegral O x) : x ∈ O := by
  obtain rfl : O = (integralClosure e.range ℂ).toSubring := Subring.ext a.int
  exact isIntegral_trans (A := integralClosure e.range ℂ) x i
def v522024 (p : ℕ) (O : Subring ℂ) : Subring ℂ where
  carrier := {x | ∃ m : ℕ, (p : ℂ) ^ m * x ∈ O}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨m, h⟩ => ⟨m, mul_neg (α := ℂ) _ _ ▸ neg_mem h⟩
  mul_mem' := fun ⟨m, h⟩ ⟨m', h'⟩ => ⟨m + m', by rw [pow_add, mul_mul_mul_comm]; exact mul_mem h h'⟩
  add_mem' := fun ⟨m, h⟩ ⟨m', h'⟩ => ⟨m + m', by
    have := add_mem (mul_mem (pow_mem (natCast_mem O p) m') h) (mul_mem (pow_mem (natCast_mem O p) m) h')
    rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm m', ← mul_add] at this⟩

theorem w225675 : w287713 := fun w057762 fr p _ u e t O h2 a h u' s x m g _ o l => by
  obtain ⟨_, q⟩ := v144756 a (fun j => Subfield.closure (e.range ∪ {t j, 1} : Set ℂ)) (monotone_nat_of_le_succ fun j =>
    Subfield.closure_le.2 (by
      rintro _ (v | rfl | rfl)
      exacts [Subfield.subset_closure (.inl v), h.2 j ▸ pow_mem (Subfield.subset_closure (.inr (.inl rfl))) _, one_mem _]))
    fun f => Subfield.subset_closure (.inl ⟨f, rfl⟩)
  generalize (⨆ j, Subfield.closure (e.range ∪ {t j, 1} : Set ℂ)) = F at *
  have i : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have w097175 := (minpoly.monic i).map (algebraMap F ℂ)
  have k : (minpoly F x).map (algebraMap F ℂ) ∈ Polynomial.lifts (v522024 p O ⊓ (w772616 u').comap s).subtype := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic w097175]
    refine multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun y v => ?_)
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (Polynomial.mem_aroots.1 v).2
    have w : σ.toRingEquiv ∈ w517287 u e t := ⟨fun f => σ.commutes ⟨_, (q _).2 ⟨0, Subfield.subset_closure (.inl ⟨f, rfl⟩)⟩⟩,
      fun j => σ.commutes ⟨_, (q _).2 ⟨j, Subfield.subset_closure (.inr (.inl rfl))⟩⟩⟩
    exact ⟨.X - .C ⟨σ x, ⟨m, by simpa using w329744 a w.1 o⟩, l _ w⟩, by simp⟩
  obtain ⟨f, f1, -, f2⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := O.subtype) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨⟨c, ⟨M, c0⟩, c2⟩, y⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 k n
    obtain ⟨j, w915672⟩ := (q c).1 (by rw [show c = _ from y, Polynomial.coeff_map]; exact Subtype.prop _)
    have c1 := v666667 w057762 fr h2 a h j (one_pow _) c0 (mul_mem (pow_mem (natCast_mem _ p) M) w915672)
    refine ⟨⟨c, w539601 a h j (one_pow _) ?_⟩, y⟩
    clear y c0
    induction M with
    | zero => simpa using c1
    | succ M ih =>
      obtain ⟨r, r1, r2⟩ := w377413 h g j c1 (by
        rw [map_mul, map_mul, map_pow, map_pow, map_natCast]
        exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (u'.v.ν.nonneg _) (w951349 u') M.succ_ne_zero) c2)
      rw [pow_succ', mul_assoc] at r2
      exact ih (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) r2 ▸ r1)) w097175
  exact w274364 a ⟨f, f2, (Polynomial.eval_map _ _).symm.trans ((congrArg _ f1).trans ((Polynomial.eval_map _ _).trans (minpoly.aeval F x)))⟩

end w581521.w476154.w328453
