import P.M35901

set_option autoImplicit false
noncomputable section
namespace w581521.v977017
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {x y ζ : F} {l : ℕ}
theorem v863990 (h : v (x - 1) < 1) : v x = 1 := (v.map_eq_of_sub_lt (by rwa [map_one])).trans v.map_one
theorem w648733 (h : v y ≤ 1) (l : ℕ) : v (∑ j ∈ Finset.range l, y ^ j - l) ≤ v (y - 1) := by
  rw [show ∑ j ∈ Finset.range l, y ^ j - l = ∑ j ∈ Finset.range l, (y ^ j - 1) by simp]
  refine v.map_sum_le fun j _ => ?_
  rw [← geom_sum_mul, map_mul]
  exact mul_le_of_le_one_left' (v.map_sum_le fun i _ => by rw [map_pow]; exact pow_le_one' h i)
theorem w319515 (z : l ≠ 0) (h : v (y ^ l) = 1) : v y = 1 := (pow_eq_one_iff_of_nonneg zero_le' z).1 (by rwa [← map_pow])
theorem w569478 (z : l ≠ 0) (h : ζ ^ l = 1) (n : ζ ≠ 1) : v l ≤ v (ζ - 1) := by
  have := w648733 v (w319515 v z (by rw [h, map_one])).le l
  rwa [(mul_eq_zero.1 ((geom_sum_mul ζ l).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 n), zero_sub, v.map_neg] at this
theorem w336481 (l : ℕ) : v l ≤ 1 := by simpa using v.map_sum_le (s := Finset.range l) (f := fun _ => 1) fun _ _ => v.map_one.le
theorem w022064 (h : IsPrimitiveRoot ζ l) (z : 0 < l) (a : v (x ^ l - 1) < v l ^ l) :
    ∃ i < l, v (x - ζ ^ i) < v l ∧ v l * v (x - ζ ^ i) = v (x ^ l - 1) := by
  have e := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod h z (one_pow l))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_one] at e
  obtain ⟨i, m, b⟩ : ∃ i ∈ Finset.range l, v (x - ζ ^ i) < v l := by_contra fun n => a.not_ge (by
    rw [e, map_prod]
    exact ((Finset.prod_const _).trans (by rw [Finset.card_range])).ge.trans
      (Finset.prod_le_prod' fun i m => not_lt.1 fun b => n ⟨i, m, b⟩))
  have p : (ζ ^ i) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have u := w319515 v z.ne' (by rw [p, map_one])
  have c : v (x / ζ ^ i - 1) = v (x - ζ ^ i) := by rw [div_sub_one (v.ne_zero_iff.1 (u.trans_ne one_ne_zero)), map_div₀, u, div_one]
  refine ⟨i, Finset.mem_range.1 m, b, ?_⟩
  rw [← c, ← v.map_eq_of_sub_lt ((w648733 v (v863990 v (c.trans_lt (b.trans_le (w336481 v l)))).le l).trans_lt (c.trans_lt b)), ← map_mul,
    geom_sum_mul, div_pow, p, div_one]
end

abbrev w141995 (F : Type) [Field F] := Additive Fˣ
section
variable {F : Type} [Field F] (x y : w141995 F)
def u : F := x.toMul.1
def mk (a : F) (h : a ≠ 0) : w141995 F := .ofMul (Units.mk0 a h)
theorem w004220 : u x ≠ 0 := x.toMul.ne_zero
theorem w405770 : u (x + y) = u x * u y := rfl
theorem w606517 : u (x - y) = u x / u y := Units.val_div_eq_div_val _ _
theorem w274853 (n : ℕ) : u (n • x) = u x ^ n := Units.val_pow_eq_pow_val _ _
theorem w931046 {x y : w141995 F} (h : u x = u y) : x = y := Units.ext h
end
variable (F : Type) [Field F] [NumberField F]
abbrev v921748 := HeightOneSpectrum (𝓞 F)
abbrev w385141 := v921748 F →₀ ℤ
variable {F} {x y : w141995 F} {v : v921748 F} {R S : Set (v921748 F)} {k l : ℕ}
abbrev w161593 (v : v921748 F) := v.valuation F
abbrev w271445 : 𝓞 F →+* F := algebraMap _ _
theorem w127435 {a : F} (h : a ≠ 0) : w161593 v a ≠ 0 := (Valuation.ne_zero_iff _).2 h
def v121985 (v : v921748 F) : w141995 F →+ ℤ := .mk' (fun x => -log (w161593 v (u x))) fun x y => by
  rw [w405770, map_mul, log_mul (w127435 (w004220 x)) (w127435 (w004220 y)), neg_add]
theorem v994837 : w161593 v (u x) = exp (-v121985 v x) := ((congrArg exp (neg_neg _)).trans (exp_log (w127435 (w004220 x)))).symm
theorem v323729 {n : ℤ} : v121985 v x = n ↔ w161593 v (u x) = exp (-n) := by rw [v994837, exp_inj, neg_inj]
theorem w733495 : v121985 v x = 0 ↔ w161593 v (u x) = 1 := v323729
theorem w780557 (k : ℕ) : exp (-(k : ℤ)) ≤ 1 := exp_le_exp.2 (show -(k : ℤ) ≤ 0 by omega)
theorem w554971 (a : 𝓞 F) : w161593 v (w271445 a) ≤ 1 := valuation_le_one v a
theorem w951490 {a : 𝓞 F} : w161593 v (w271445 a) ≤ exp (-(k : ℤ)) ↔ a ∈ v.asIdeal ^ k :=
  (iff_of_eq (congrArg (· ≤ _) (valuation_of_algebraMap v a))).trans (intValuation_le_pow_iff_mem v a k)
theorem w972854 {a b : 𝓞 F} : w161593 v (w271445 a - w271445 b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [Ideal.Quotient.eq, ← map_sub]; exact valuation_lt_one_iff_mem v _
def V (R : Set (v921748 F)) (k : ℕ) : AddSubgroup (w141995 F) where
  carrier := {x | ∀ v ∈ R, w161593 v (u x - 1) < exp (-(k : ℤ))}
  zero_mem' v _ := (congrArg (w161593 v) (sub_self 1)).trans_lt ((map_zero _).trans_lt exp_pos)
  add_mem' {x y} a b v h := by
    rw [w405770, show u x * u y - 1 = (u x - 1) * u y + (u y - 1) by ring]
    exact Valuation.map_add_lt _ (by rw [map_mul, v863990 _ ((b v h).trans_le (w780557 k)), mul_one]; exact a v h) (b v h)
  neg_mem' {x} a v h := by
    rw [← zero_sub, w606517, div_sub_one (w004220 x), map_div₀, v863990 _ ((a v h).trans_le (w780557 k)), div_one, Valuation.map_sub_swap]
    exact a v h
def U (R : Set (v921748 F)) : AddSubgroup (w141995 F) where
  carrier := {x | ∀ v ∈ R, v121985 v x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' a b v h := by rw [map_add, a v h, b v h, add_zero]
  neg_mem' a v h := by rw [map_neg, a v h, neg_zero]
theorem w658721 : V R k ≤ U R := fun _ a v h => w733495.2 (v863990 _ ((a v h).trans_le (w780557 k)))
theorem w915289 (a : R ⊆ S) (b : k ≤ l) : V S l ≤ V R k := fun _ c v h => (c v (a h)).trans_le (exp_le_exp.2 (by omega))
theorem w117315 : x - y ∈ V R k ↔ ∀ v ∈ R, w161593 v (u x - u y) < exp (-(k : ℤ)) * w161593 v (u y) := forall₂_congr fun v _ => by
  rw [w606517, div_sub_one (w004220 y), map_div₀, div_lt_iff₀ (zero_lt_iff.2 (w127435 (w004220 y)))]
theorem v616128 (f : R.Finite) {γ : v921748 F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) : ∃ k : ℕ, ∀ v ∈ R, exp (-(k : ℤ)) ≤ γ v :=
  (((Filter.eventually_all_finite f).2 fun v _ => (exists_exp_neg_natCast_lt (z v)).elim fun n e =>
    (Filter.eventually_ge_atTop n).mono fun _ a => le_trans (exp_le_exp.2 (by omega)) e.le : ∀ᶠ k : ℕ in Filter.atTop, _)).exists

theorem v987712 (f : R.Finite) {t : v921748 F → F} (h : ∀ v ∈ R, w161593 v (t v) ≤ 1) {γ : v921748 F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) :
    ∃ a, ∀ v ∈ R, w161593 v (w271445 a - t v) < γ v := by
  have := f.to_subtype
  choose a ha using fun v : R => exists_valuation_sub_lt_of_integer v.1 (h v v.2) (Units.mk0 _ (z v))
  choose n hn using fun v => exists_exp_neg_natCast_lt (z v)
  obtain ⟨r, e⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun v : R => v.1.asIdeal ^ n v)
    (fun v w e => isCoprime_pow_of_ne _ _ (Subtype.coe_ne_coe.2 e) _ _) a
  refine ⟨r, fun v m => ?_⟩
  rw [← sub_add_sub_cancel _ (w271445 (a ⟨v, m⟩)), ← map_sub]
  exact Valuation.map_add_lt _ ((w951490.2 (e ⟨v, m⟩)).trans_lt (hn v)) (ha ⟨v, m⟩)
theorem w482316 (f : R.Finite) (y : v921748 F → w141995 F) (k : ℕ) : ∃ x, ∀ v ∈ R, x - y v ∈ V {v} k := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) f.toFinset fun v => u (y v)
  have z : w271445 d.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  obtain ⟨a, h⟩ := v987712 f (t := fun v => w271445 d.1 * u (y v)) (fun v m => (e v (f.mem_toFinset.2 m)).elim fun r q =>
    (congrArg (w161593 v) (q.trans (Algebra.smul_def _ _)).symm).trans_le (w554971 r)) (γ := fun v => exp (-(k : ℤ)) * w161593 v (w271445 d.1 * u (y v)))
    fun v => mul_ne_zero exp_ne_zero (w127435 (mul_ne_zero z (w004220 _)))
  by_cases n : w271445 a = 0
  · exact ⟨0, fun v m => absurd (h v m) (by rw [n, zero_sub, Valuation.map_neg]; exact (mul_le_of_le_one_left' (w780557 k)).not_gt)⟩
  refine ⟨mk _ n - mk _ z, fun v m => ?_⟩
  rw [sub_sub]
  exact w117315.2 fun _ q => q ▸ h v m
theorem w243900 (f : R.Finite) (n : v921748 F → ℤ) (k : ℕ) : ∃ x, ∀ v ∈ R, v121985 v x = n v ∧ (n v = 0 → x ∈ V {v} k) := by
  choose π e using fun v : v921748 F => valuation_exists_uniformizer F v
  have z := fun v => (Valuation.ne_zero_iff _).1 ((e v).trans_ne exp_ne_zero)
  refine (w482316 f (fun v => n v • mk _ (z v)) k).imp fun x h v m => ⟨?_, fun q => by simpa only [q, zero_smul, sub_zero] using h v m⟩
  have := w658721 (h v m) v rfl
  rwa [map_sub, map_zsmul, (v323729 (x := mk _ (z v)) (n := 1)).2 (e v), smul_eq_mul, mul_one, sub_eq_zero] at this

def v933449 (a : 𝓞 F) (h : a ≠ 0) : w141995 F := mk (w271445 a) (RingOfIntegers.coe_ne_zero_iff.2 h)
theorem w348245 (x : w141995 F) : ∃ a p b q, x = v933449 a p - v933449 b q := by
  obtain ⟨a, b, q, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (u x)
  exact ⟨a, fun z => w004220 x (by rw [← e, z, map_zero, zero_div]), b, nonZeroDivisors.ne_zero q, w931046 ((w606517 _ _).trans e).symm⟩
def w175369 (I : Ideal (𝓞 F)) : w385141 F := .ofSupportFinite (fun v => FractionalIdeal.count F v I) (FractionalIdeal.finite_factors _)
theorem w623059 {I J : Ideal (𝓞 F)} (a : I ≠ 0) (b : J ≠ 0) : w175369 (I * J) = w175369 I + w175369 J := Finsupp.ext fun v =>
  (congrArg _ (FractionalIdeal.coeIdeal_mul I J)).trans (FractionalIdeal.count_mul F v
    (FractionalIdeal.coeIdeal_ne_zero.2 a) (FractionalIdeal.coeIdeal_ne_zero.2 b))
theorem w967870 (v : v921748 F) (n : ℕ) : w175369 (v.asIdeal ^ n) = .single v n := Finsupp.ext fun w => by
  change FractionalIdeal.count F w _ = _
  rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_maximal, Finsupp.single_apply, mul_boole]
theorem w220001 {a : 𝓞 F} (h : a ≠ 0) (v : v921748 F) : v121985 v (v933449 a h) = w175369 (.span {a}) v := v323729.2 ((valuation_of_algebraMap v a).trans
  ((intValuation_if_neg v h).trans (congrArg (exp <| -·) (FractionalIdeal.count_coe F v (by simpa using h)).symm)))
def w269440 : w141995 F →+ w385141 F := .mk' (fun x => .ofSupportFinite (v121985 · x) (by
  obtain ⟨a, p, b, q, rfl⟩ := w348245 x
  simp only [map_sub, w220001]
  exact (w175369 (.span {a}) - w175369 (.span {b})).hasFiniteSupport)) fun x y => Finsupp.ext fun v => map_add (v121985 v) x y
theorem w534197 : w269440 x v = v121985 v x := rfl
theorem w727629 {a : 𝓞 F} (h : a ≠ 0) : w269440 (v933449 a h) = w175369 (.span {a}) := Finsupp.ext (w220001 h)
theorem gen {H : AddSubgroup (w385141 F)} {d : w385141 F} (h : ∀ v, d v ≠ 0 → .single v 1 ∈ H) : d ∈ H := by
  rw [← d.sum_single]
  exact sum_mem fun v m => by rw [← Finsupp.smul_single_one]; exact zsmul_mem (h v (Finsupp.mem_support_iff.1 m)) _
variable (F) in
theorem v157470 : ∃ h : ℕ, h ≠ 0 ∧ ∀ d : w385141 F, ∃ x, w269440 x = h • d := by
  obtain ⟨h, z, p⟩ : ∃ h : ℕ, h ≠ 0 ∧ ∀ c : ClassGroup (𝓞 F), c ^ h = 1 := ⟨_, Nat.card_pos.ne', fun _ => pow_card_eq_one'⟩
  refine ⟨h, z, fun d => gen (H := w269440.range.comap (nsmulAddMonoidHom h)) fun v _ => ?_⟩
  have m := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨a, e⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem m h)).1 (by
    rw [← p (ClassGroup.mk0 ⟨_, m⟩), ← map_pow]; exact congrArg _ (Subtype.ext rfl))
  refine ⟨v933449 a fun z => pow_ne_zero h v.ne_bot (by rw [e, z]; exact Submodule.span_zero_singleton _), ?_⟩
  rw [w727629, Ideal.span, ← e, w967870, nsmulAddMonoidHom_apply, Finsupp.smul_single, nsmul_one]
variable (F) in
theorem w835813 : ∃ S : Set (v921748 F), S.Finite ∧ ∀ d : w385141 F, ∃ x, ∀ v ∉ S, v121985 v x = d v := by
  let c := fun v : v921748 F => ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  refine ⟨_, Set.finite_range (Set.rangeSplitting c), fun d => gen (H :=
    { carrier := {d | ∃ x, ∀ v ∉ Set.range (Set.rangeSplitting c), v121985 v x = d v}
      zero_mem' := ⟨0, fun _ _ => map_zero _⟩
      add_mem' := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, fun v m => by rw [map_add, a v m, b v m]; rfl⟩
      neg_mem' := fun ⟨x, a⟩ => ⟨-x, fun v m => by rw [map_neg, a v m]; rfl⟩ }) fun v _ => ?_⟩
  obtain ⟨a, b, p, q, e⟩ := ClassGroup.mk0_eq_mk0_iff.1 (Set.apply_rangeSplitting c ⟨_, v, rfl⟩)
  refine ⟨v933449 a p - v933449 b q, fun w m => ?_⟩
  have k := fun v : v921748 F => (congrArg w175369 (pow_one v.asIdeal).symm).trans (w967870 v 1)
  have := congrArg (w175369 · w) e
  simp only [w623059 (mt Ideal.span_singleton_eq_bot.1 p) (ne_bot _), w623059 (mt Ideal.span_singleton_eq_bot.1 q) (ne_bot _), k,
    Finsupp.add_apply, Finsupp.single_eq_of_ne' fun z => m ⟨_, z⟩, add_zero, Nat.cast_one] at this
  rw [map_sub, w220001, w220001, this, add_sub_cancel_left]
variable (F) in
theorem w293394 : Module.Finite ℤ (U (F := F) .univ) ∧ (IsTotallyComplex F → 2 * (finrank ℤ (U (F := F) .univ) + 1) = finrank ℚ F) := by
  let f : Additive (𝓞 F)ˣ →+ w141995 F := (Units.map (w271445 (F := F)).toMonoidHom).toAdditive
  have e : Additive (𝓞 F)ˣ ≃ₗ[ℤ] f.range := (AddMonoidHom.ofInjective (f := f) (Units.map_injective RingOfIntegers.coe_injective)).toIntLinearEquiv
  rw [show U .univ = f.range from le_antisymm (fun x h => by
    obtain ⟨a, p⟩ := mem_integers_of_valuation_le_one F (u x) fun v => (w733495.1 (h v trivial)).le
    obtain ⟨b, q⟩ := mem_integers_of_valuation_le_one F (u (-x)) fun v => (w733495.1 (neg_mem h v trivial)).le
    exact ⟨.ofMul (Units.mkOfMulEqOne a b (RingOfIntegers.coe_injective (by
      rw [map_mul, p, q, ← w405770, add_neg_cancel]; rfl))), w931046 p⟩) (by
    rintro _ ⟨a, rfl⟩ v -
    exact w733495.2 ((valuation_eq_one_iff_notMem v).2 fun m => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m a.toMul.isUnit)))]
  refine ⟨.equiv e, fun h => ?_⟩
  rw [← e.finrank_eq, NumberField.Units.finrank_eq, IsTotallyComplex.finrank, NumberField.Units.rank, Nat.sub_add_cancel Fintype.card_pos,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
theorem v165967 (f : R.Finite) (k : ℕ) : (V R k).relIndex (U R) ≠ 0 := by
  have := f.to_subtype
  have := fun v : R => Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero (k + 1) v.1.ne_bot)
  choose a h using fun x : U R => v987712 f (t := fun _ => u x.1) (fun v m => (w733495.1 (x.2 v m)).le) fun _ => exp_ne_zero (a := -(k : ℤ))
  refine (v498322 (fun x (v : R) => Ideal.Quotient.mk (v.1.asIdeal ^ (k + 1)) (a x)) fun x y e => w117315.2 fun v m => ?_).1
  rw [w733495.1 (y.2 v m), mul_one, show u x.1 - u y.1 = w271445 (a x - a y) - (w271445 (a x) - u x.1) + (w271445 (a y) - u y.1) by rw [map_sub]; ring]
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ ((w951490.2 (Ideal.Quotient.eq.1 (congrFun e ⟨v, m⟩))).trans_lt
    (exp_lt_exp.2 (by omega))) (h x v m)) (h y v m)
theorem w640532 (f : S.Finite) : Module.Finite ℤ (U Sᶜ) ∧ finrank ℤ (U Sᶜ) = Nat.card S + finrank ℤ (U (F := F) .univ) ∧
    ∀ k, (U Sᶜ ⊔ V S k).index ≠ 0 ∧ finrank ℤ ↥(U Sᶜ ⊓ V S k) = finrank ℤ (U (F := F) .univ) := by
  have := f.fintype
  have := (w293394 F).1
  let o : w141995 F →+ S → ℤ := AddMonoidHom.pi fun v => v121985 v.1
  have w456038 : o.ker = U S := AddSubgroup.ext fun x => funext_iff.trans Subtype.forall
  have w475049 : U Sᶜ ⊓ U S = U .univ := AddSubgroup.ext fun x => ⟨fun a v _ => (em (v ∈ S)).elim (a.2 v) (a.1 v),
    fun a => ⟨fun v _ => a v trivial, fun v _ => a v trivial⟩⟩
  have e : (⊤ : AddSubgroup (S → ℤ)) ≃ₗ[ℤ] S → ℤ := AddSubgroup.topEquiv.toIntLinearEquiv
  have := Module.Finite.equiv e.symm
  have := (w358874 (le_top (a := (U Sᶜ).map o))).1
  have : Module.Finite ℤ ↥(U Sᶜ ⊓ o.ker) := by rwa [w456038, w475049]
  have := w601100 (H := U Sᶜ) o
  have z : ((U Sᶜ).map o).relIndex ⊤ ≠ 0 := fun z => by
    obtain ⟨h, p, q⟩ := v157470 F
    refine pow_ne_zero _ p ((AddSubgroup.index_range_nsmul (S → ℤ) h).symm.trans ((AddSubgroup.relIndex_top_right _).symm.trans
      (AddSubgroup.relIndex_eq_zero_of_le_left ?_ z)))
    rintro _ ⟨d, rfl⟩
    obtain ⟨x, a⟩ := q (.ofSupportFinite (fun v => if m : v ∈ S then d ⟨v, m⟩ else 0) (f.subset fun v m => by_contra fun n => m (dif_neg n)))
    exact ⟨x, fun v m => (DFunLike.congr_fun a v).trans ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (dif_neg m))),
      funext fun v => (DFunLike.congr_fun a v.1).trans ((Finsupp.smul_apply _ _ _).trans (congrArg (h • ·) (a₂ := d v) (dif_pos v.2)))⟩
  refine ⟨this, by rw [← (w384863 (H := U Sᶜ) o).2, w456038, w475049, (w262149 le_top z).2, e.finrank_eq, finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card], fun k => ⟨?_, ?_⟩⟩
  · rw [← AddSubgroup.relIndex_top_right, w281353 o le_top, top_inf_eq, w456038]
    exact mul_ne_zero (fun a => z (AddSubgroup.relIndex_eq_zero_of_le_left (AddSubgroup.map_mono le_sup_left)
      (AddSubgroup.relIndex_eq_zero_of_le_right le_top a))) fun a => v165967 f k
        (AddSubgroup.relIndex_eq_zero_of_le_left (le_inf le_sup_right w658721) a)
  · have le := (inf_le_inf_left (U Sᶜ) (w658721 (R := S) (k := k))).trans w475049.le
    have := (w358874 le).1
    refine (w262149 le fun a => v165967 f k (AddSubgroup.relIndex_eq_zero_of_le_right (w475049.ge.trans inf_le_right) ?_)).2
    rw [← AddSubgroup.inf_relIndex_right]
    exact AddSubgroup.relIndex_eq_zero_of_le_left (le_inf (inf_le_right.trans (w475049.ge.trans inf_le_left)) inf_le_left) a
theorem w093081 (v : v921748 F) : ∃ g ∈ U {v}, (∀ x ∈ U {v}, ∃ m : ℕ, x - m • g ∈ V {v} 0) ∧
    ∀ m : ℕ, m • g ∈ V {v} 0 ↔ v.asIdeal.absNorm - 1 ∣ m := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨γ, h⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.asIdeal)ˣ)
  obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective γ.1
  have n : a ∉ v.asIdeal := fun m => γ.ne_zero (e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have z : a ≠ 0 := fun z => n (z ▸ zero_mem _)
  have g : v933449 a z ∈ U {v} := fun _ q => q ▸ w733495.2 ((valuation_eq_one_iff_notMem v).2 n)
  have p : ∀ m : ℕ, u (m • v933449 a z) = w271445 (a ^ m) := fun m => (w274853 _ _).trans (map_pow w271445 a m).symm
  refine ⟨_, g, fun x q => ?_, fun m => ?_⟩
  · have q := w733495.1 (q v rfl)
    obtain ⟨b, r⟩ := exists_valuation_sub_lt_of_integer v q.le 1
    obtain ⟨m, s⟩ := h (Units.mk0 (Ideal.Quotient.mk _ b) fun c => (valuation_eq_one_iff_notMem v).1
      (((w161593 v).map_eq_of_sub_lt (r.trans_eq q.symm)).trans q) (Ideal.Quotient.eq_zero_iff_mem.1 c))
    refine ⟨m, w117315.2 fun _ t => ?_⟩
    rw [t, w733495.1 (nsmul_mem g m v rfl), mul_one, p, ← sub_sub_sub_cancel_left _ _ (w271445 b)]
    exact Valuation.map_sub_lt _ (w972854.2 (by rw [map_pow, e, ← Units.val_pow_eq_pow_val]; exact (congrArg Units.val s).symm)) r
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_units, ← orderOf_eq_card_of_forall_mem_powers h,
      orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, ← e, ← map_pow]
    exact forall_eq.trans ((iff_of_eq (by rw [p, map_one]; rfl)).trans (w972854 (b := 1)))
theorem w841737 (h : ∀ v ∈ R, w161593 v l = 1) (a : x ∈ V R 0) (k : ℕ) : ∃ c, x - l • c ∈ V R k := by
  induction k with
  | zero => exact ⟨0, by rwa [smul_zero, sub_zero]⟩
  | succ k ih =>
    obtain ⟨c, b⟩ := ih
    have e : ∀ v ∈ R, w161593 v (1 + (u (x - l • c) - 1) / l - 1) < exp (-(k : ℤ)) := fun v m => by
      rw [add_sub_cancel_left, map_div₀, h v m, div_one]; exact b v m
    have o := fun v m => v863990 _ ((e v m).trans_le (w780557 k))
    by_cases z : 1 + (u (x - l • c) - 1) / l = 0
    · exact ⟨0, fun v m => absurd (o v m) (by rw [z, map_zero]; exact zero_ne_one)⟩
    refine ⟨c + mk _ z, ?_⟩
    rw [smul_add, ← sub_sub]
    refine w117315.2 fun v m => ?_
    have w702372 := (Valuation.ne_zero_iff _).1 ((h v m).trans_ne one_ne_zero)
    rw [w274853, show u (mk _ z) = 1 + (u (x - l • c) - 1) / l from rfl, map_pow, o v m, one_pow, mul_one, Valuation.map_sub_swap]
    generalize hy : 1 + (u (x - l • c) - 1) / l = y at e o
    rw [show y ^ l - u (x - l • c) = (∑ j ∈ Finset.range l, y ^ j - l) * (y - 1) by
      rw [sub_mul, geom_sum_mul, ← hy]; field_simp; ring, map_mul, Nat.cast_succ, neg_add, exp_add]
    exact (mul_le_mul' (w648733 _ (o v m).le l) ((lt_mul_exp_iff_le (y := exp (-1)) exp_ne_zero).1
      ((e v m).trans_le ((w780557 k).trans_eq (by rw [← exp_add]; rfl))))).trans_lt
      (mul_lt_mul_of_pos_right (e v m) exp_pos)

end w581521.v977017
