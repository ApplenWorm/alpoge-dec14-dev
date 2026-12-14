import Mathlib
set_option autoImplicit false
noncomputable section
namespace w740347.w196953.w339835
open Filter

section
variable {K L : Type} [Field K] [Field L] (O : ValuationSubring L)
theorem w308652 (f : K →+* L) (a : K) : (O.comap f).valuation a < 1 ↔ O.valuation (f a) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, ValuationSubring.mem_comap, map_inv₀]
theorem v863990 {x : L} (n : x ≠ 0) (a : x ∈ O) (b : x⁻¹ ∈ O) : O.valuation x = 1 := ((O.valuation_le_one_iff _).2 a).eq_of_not_lt fun h =>
  (O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 h)).elim n fun z => z b
theorem w335847 {a b : L} (h : O.valuation a < 1) (k : b ∈ O) : O.valuation (a * b) < 1 :=
  (map_mul ..).trans_lt (mul_lt_one_of_lt_of_le h ((O.valuation_le_one_iff _).2 k))
variable [Algebra K L]
theorem w140016 (c : ∀ c, algebraMap K L c ∈ O) {U : Submodule K L} (h : U.FG) : ∃ x ∈ U, ∀ y ∈ U, O.valuation y ≤ O.valuation x := by
  classical
  obtain ⟨t, rfl⟩ := h
  obtain ⟨x, a, b⟩ := (insert 0 t).exists_max_image O.valuation (Finset.insert_nonempty _ _)
  refine ⟨x, (Finset.mem_insert.1 a).elim (· ▸ zero_mem _) fun a => Submodule.subset_span a, fun y h => ?_⟩
  induction h using Submodule.span_induction with
  | mem y h => exact b y (Finset.mem_insert_of_mem h)
  | zero => simp
  | add _ _ _ _ u v => exact O.valuation.map_add_le u v
  | smul a _ _ u => rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).2 (c a)) u
theorem w788416 {U V : Submodule K L} {a b : L} (h : ∀ y ∈ U, O.valuation y ≤ O.valuation a) (k : ∀ y ∈ V, O.valuation y ≤ O.valuation b)
    (n : ℕ) : ∀ y ∈ U ^ n * V, O.valuation y ≤ O.valuation (a ^ n * b) := by
  induction n with
  | zero => simpa using k
  | succ n ih =>
    intro y u
    rw [pow_succ', mul_assoc] at u ⊢
    refine Submodule.mul_induction_on u (fun x m z m' => ?_) fun _ _ => O.valuation.map_add_le
    rw [map_mul, map_mul _ a]
    exact mul_le_mul' (h x m) (ih z m')
def w265173 (A : ValuationSubring K) (π : K) : Prop := π ≠ 0 ∧ A.valuation π < 1 ∧ ∀ x : K, x ≠ 0 → ∃ k : ℤ, x / π ^ k ∈ A ∧ (x / π ^ k)⁻¹ ∈ A
theorem v447657 [Algebra.IsAlgebraic K L] {π : K} (u : w265173 (O.comap (algebraMap K L)) π) {a : L} (h : O.valuation a < 1) (b : L) :
    ∀ᶠ n in atTop, O.valuation (a ^ n * b) < 1 := by
  classical
  have p1 := (w308652 O _ _).1 u.2.1
  have p0 : 0 < O.valuation (algebraMap K L π) := zero_lt_iff.2 (by simp [u.1])
  have k : ∀ x : L, x ≠ 0 → ∃ (m : ℕ) (k : ℤ), 0 < m ∧ O.valuation x ^ m = O.valuation (algebraMap K L π) ^ k := fun x n => by
    obtain ⟨P, P0, e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at e
    have q : ∀ i ∈ P.support, ∀ j ∈ P.support, i < j → O.valuation (algebraMap K L (P.coeff i) * x ^ i) =
        O.valuation (algebraMap K L (P.coeff j) * x ^ j) → ∃ (m : ℕ) (k : ℤ), 0 < m ∧ O.valuation x ^ m = O.valuation (algebraMap K L π) ^ k :=
      fun i a j b l e => by
        have c := div_ne_zero (Polynomial.mem_support_iff.1 a) (Polynomial.mem_support_iff.1 b)
        obtain ⟨k, s, t⟩ := u.2.2 _ c
        have := v863990 O ((map_ne_zero _).2 (div_ne_zero c (zpow_ne_zero k u.1))) s (map_inv₀ (algebraMap K L) _ ▸ t)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
        refine ⟨m + 1, k, m.succ_pos, ?_⟩
        simp only [map_div₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero k p0.ne')] at this
        rw [← this, eq_div_iff (by simpa using b), mul_comm]
        refine mul_right_cancel₀ (pow_ne_zero i ((map_ne_zero O.valuation).2 n)) ?_
        simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using e.symm
    obtain ⟨j, a, b⟩ := P.support.exists_max_image (fun i => O.valuation (algebraMap K L (P.coeff i) * x ^ i)) (Polynomial.support_nonempty.2 P0)
    by_contra z
    have := O.valuation.map_sum_eq_of_lt a fun i m => (b i (Finset.mem_sdiff.1 m).1).lt_of_ne fun e =>
      (Nat.lt_or_gt_of_ne (by simpa using (Finset.mem_sdiff.1 m).2 : i ≠ j)).elim (fun l => z (q i (Finset.mem_sdiff.1 m).1 j a l e))
        fun l => z (q j a i (Finset.mem_sdiff.1 m).1 l e.symm)
    rw [e, map_zero, eq_comm, map_eq_zero] at this
    exact mul_ne_zero ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 a)) (pow_ne_zero _ n) this
  obtain rfl | a0 := eq_or_ne a 0
  · exact (eventually_gt_atTop 0).mono fun n l => by simp [l.ne']
  obtain rfl | w277002 := eq_or_ne b 0
  · simp
  obtain ⟨m, i, m0, e⟩ := k a a0
  obtain ⟨m', i', m0', e'⟩ := k b w277002
  have i0 : 0 < i := (zpow_lt_one_iff_right_of_lt_one₀ p0 p1).1 (e ▸ pow_lt_one₀ zero_le h m0.ne')
  refine (eventually_gt_atTop (m * i'.natAbs)).mono fun n l => lt_of_pow_lt_pow_left₀ (m * m') zero_le_one ?_
  rw [one_pow, map_mul, map_pow, mul_pow, ← pow_mul, show n * (m * m') = m * (n * m') by ring, pow_mul, e, mul_comm m m', pow_mul _ m', e',
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ p0.ne']
  refine zpow_lt_one₀ p0 p1 ?_
  zify at l m0 m0'
  push_cast
  have := mul_le_mul (show 1 ≤ i by omega) (show (1 : ℤ) ≤ m' by omega) zero_le_one i0.le
  nlinarith [neg_abs_le i', abs_nonneg i']
theorem v709014 [Algebra.IsAlgebraic K L] {π : K} {O' : ValuationSubring L} (u : w265173 (O.comap (algebraMap K L)) π)
    (u' : w265173 (O'.comap (algebraMap K L)) π) (n : O' ≠ O) : ∃ x, O.valuation x < 1 ∧ x ∉ O' := by
  by_contra! h
  have p0 := (map_ne_zero (algebraMap K L)).2 u.1
  have s : ∀ {O : ValuationSubring L} {a}, a ∉ O → a ≠ 0 ∧ O.valuation a⁻¹ < 1 := fun {O a} z => ⟨fun e => z (e ▸ zero_mem _),
    O.mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv])))⟩
  refine n (le_antisymm (fun a m => by_contra fun z => ?_) fun a m => by_contra fun z => ?_)
  · obtain ⟨k, l⟩ := (v447657 O u (s z).2 (algebraMap K L π)⁻¹).exists
    simpa [(s z).1, p0] using w335847 O' ((w308652 O' _ _).1 u'.2.1) (mul_mem (pow_mem m k) (h _ l))
  · obtain ⟨k, l⟩ := (v447657 O' u' (s z).2 (algebraMap K L π)⁻¹).exists
    simpa [(s z).1, p0, mul_assoc] using w335847 O' l (h _ (w335847 O ((w308652 O _ _).1 u.2.1) (pow_mem m k)))

variable [CharZero K] [FiniteDimensional K L]
theorem w002935 : ∃ (ι : Type) (_ : Fintype ι) (O' : ι → ValuationSubring L), (∃ i, O' i = O) ∧
    (∀ i, (O' i).comap (algebraMap K L) = O.comap (algebraMap K L)) ∧ (∀ x, (∀ i, x ∈ O' i) → IsIntegral (O.comap (algebraMap K L)) x) ∧
    ∀ x (c : ι → ℕ), (∀ i, (O' i).valuation (x - c i) < 1) → (O.comap (algebraMap K L)).valuation (Algebra.trace K L x - (∑ i, c i : ℕ)) < 1 := by
  let Ω := AlgebraicClosure L
  obtain ⟨V, a, b⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap L Ω).comp O.subtype)
  have e : V.comap (algebraMap L Ω) = O := le_antisymm (fun x m => by_contra fun z => by
    have n : x ≠ 0 := fun e => z (e ▸ zero_mem _)
    have := b.map_nonunit ⟨x⁻¹, (O.mem_or_inv_mem x).resolve_left z⟩ (.of_mul_eq_one ⟨_, m⟩ (Subtype.ext (by simp [n])))
    exact z ((O.valuation_le_one_iff _).1 (inv_eq_one.1 ((map_inv₀ _ x).symm.trans ((O.valuation_eq_one_iff _).1 this))).le)) fun x m => a ⟨x, m⟩
  have e' : O.comap (algebraMap K L) = V.comap (algebraMap K Ω) := e ▸ rfl
  refine ⟨L →ₐ[K] Ω, inferInstance, fun σ => V.comap σ, ⟨IsScalarTower.toAlgHom K L Ω, e⟩, fun σ => ?_, fun x h => ?_, fun x c h => ?_⟩
  · rw [e', ← σ.comp_algebraMap]; rfl
  · have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) x)
    have : (minpoly K x).map (algebraMap K Ω) ∈ Polynomial.lifts V.subtype := by
      rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (m.map _)]
      refine multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun r u => ?_)
      obtain ⟨σ, rfl⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly Ω x).ge (Polynomial.mem_rootSet'.2 (Polynomial.mem_aroots'.1 u))
      exact ⟨Polynomial.X - Polynomial.C ⟨_, h σ⟩, by simp⟩
    obtain ⟨Q, q, -, w246276⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts
      (f := algebraMap (O.comap (algebraMap K L)) K) _).2 fun n => ⟨⟨_, e' ▸ (((Polynomial.lifts_iff_coeff_lifts _).1 this n).elim
        fun y w => show algebraMap K Ω _ ∈ V from (w.trans (Polynomial.coeff_map ..)) ▸ y.2)⟩, rfl⟩) m
    exact ⟨Q, w246276, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap K, q, minpoly.aeval]⟩
  · rw [e', w308652, map_sub, trace_eq_sum_embeddings, map_natCast, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact V.valuation.map_sum_lt one_ne_zero fun σ _ => by simpa using (w308652 V _ _).1 (h σ)

omit [CharZero K] [FiniteDimensional K L] in
theorem w318652 {A : ValuationSubring K} {π : K} (u : w265173 A π) : IsNoetherianRing A := by
  classical
  have pa : π ∈ A := (A.valuation_le_one_iff _).1 u.2.1.le
  have k : ∀ x : A, x ≠ 0 → ∃ n : ℕ, x ∣ ⟨π, pa⟩ ^ n ∧ ⟨π, pa⟩ ^ n ∣ x := fun x n => by
    have n' : x.1 ≠ 0 := fun e => n (Subtype.ext e)
    obtain ⟨k, a, b⟩ := u.2.2 x n'
    have := u.1
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact ⟨k, ⟨⟨_, b⟩, Subtype.ext (by simp; field_simp)⟩, ⟨_, a⟩, Subtype.ext (by simp; field_simp)⟩
    · exact ⟨0, ⟨⟨_, mul_mem b (pow_mem pa k)⟩, Subtype.ext (by simp; field_simp)⟩, by simp⟩
  refine (isNoetherianRing_iff_ideal_fg A).2 fun I => ?_
  by_cases h : ∃ n : ℕ, (⟨π, pa⟩ : A) ^ n ∈ I
  · refine ⟨{⟨π, pa⟩ ^ Nat.find h}, le_antisymm (by simpa using Nat.find_spec h) fun x m => ?_⟩
    obtain rfl | n := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, a, b⟩ := k x n
    simpa [Ideal.mem_span_singleton] using (pow_dvd_pow _ (Nat.find_min' h (I.mem_of_dvd a m))).trans b
  · exact (eq_bot_iff.2 fun x m => by_contra fun n => h ((k x n).imp fun _ a => I.mem_of_dvd a.1 m) : I = ⊥) ▸ Submodule.fg_bot
omit [CharZero K] [FiniteDimensional K L] [Algebra K L] in
theorem w305471 {ι : Type} [Fintype ι] [CharZero L] (O' : ι → ValuationSubring L) (q : ∀ i (c : ℚ), (c : L) ∈ O' i) (o : ∃ i, O' i = O)
    (s : ∀ i, O' i ≠ O → ∃ x, O.valuation x < 1 ∧ x ∉ O' i) : ∃ h, (∀ n : ℕ, O.valuation (h ^ n - 1) < 1) ∧
      ∀ i, O' i ≠ O → (O' i).valuation h < 1 := by
  classical
  obtain ⟨i₀, rfl⟩ := o
  have m : ∀ a b, (O' i₀).valuation (a - 1) < 1 → (O' i₀).valuation (b - 1) < 1 → (O' i₀).valuation (a * b - 1) < 1 := fun a b u v => by
    have := (O' i₀).valuation.map_add_lt (w335847 _ u (add_mem (((O' i₀).valuation_le_one_iff _).1 v.le) (one_mem _))) v
    rwa [show (a - 1) * (b - 1 + 1) + (b - 1) = a * b - 1 by ring] at this
  choose y w223984 y2 w501625 using fun j : {j // O' j ≠ O' i₀} => show ∃ y, (∀ i, y ∈ O' i) ∧ (O' i₀).valuation (y - 1) < 1 ∧ (O' j).valuation y < 1 by
    obtain ⟨x, a, b⟩ := s j j.2
    obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ i, ¬ (O' i).valuation (x + c) < 1 := by
      by_contra! z
      choose f z using z
      obtain ⟨c, c', n, e⟩ := Finite.exists_ne_map_eq_of_infinite f
      refine (v863990 (O' (f c)) (x := c - c') (by simpa [sub_eq_zero] using n) (by simpa using q _ (c - c')) (by simpa using q _ (c - c')⁻¹)).not_lt ?_
      rw [show (c - c' : L) = x + c - (x + c') by ring]
      exact (O' (f c)).valuation.map_sub_lt (z c) (by rw [e]; exact z c')
    simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hc
    refine ⟨(x + c)⁻¹ * c, fun i => mul_mem (hc i).2 (natCast_mem _ c), ?_, w335847 _ ((O' j).mem_nonunits_iff.1
      ((O' j).mem_nonunits_iff_or.2 (.inr fun z => b (by simpa using sub_mem z (natCast_mem _ c))))) (natCast_mem _ c)⟩
    rw [show (x + c)⁻¹ * c - 1 = x * -(x + c)⁻¹ by field_simp [(hc i₀).1]; ring]
    exact w335847 _ a (neg_mem (hc _).2)
  have p := Finset.prod_induction y (fun a => (O' i₀).valuation (a - 1) < 1) m (by simp) fun j (_ : j ∈ Finset.univ) => y2 j
  refine ⟨∏ j, y j, fun n => n.rec (by simp) fun n ih => pow_succ (∏ j, y j) n ▸ m _ _ ih p, fun i n => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨i, n⟩)]
  exact w335847 _ (w501625 ⟨i, n⟩) (prod_mem fun j _ => w223984 j i)

theorem v537254 [CharZero L] (q : ∀ c : ℚ, (c : L) ∈ O) {π : K} (u : w265173 (O.comap (algebraMap K L)) π) {G : Submodule ℚ L}
    {H : ℕ → Submodule ℚ L} (I : Finset ℕ) (fg : G.FG) (w941228 : ∀ r, (H r).FG) {s : ℕ} (s0 : 0 < s) {J g w : L} (w579066 : w ≠ 0)
    (hy : (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
      O.valuation (η * J * algebraMap K L π) ^ s < O.valuation w ^ r)) (w757149 : O.valuation w ≤ O.valuation (g * J * algebraMap K L π) ^ s) :
    ∃ (h : L) (n : ℕ) (N : Submodule (O.comap (algebraMap K L)) L), N.FG ∧ Algebra.trace K L (h * g * J) ∉ O.comap (algebraMap K L) ∧
      (∀ x ∈ N, Algebra.trace K L x ∈ O.comap (algebraMap K L) ∧ ∀ γ ∈ G, h ^ s * γ * x ∈ N) ∧
      ∀ r ∈ I, ∀ x ∈ G ^ n * H r, h ^ (s * n + r) * x * J ∈ N := by
  classical
  obtain ⟨ι, _, O', o, c, int, tr⟩ := w002935 (K := K) O
  have u' : ∀ i, w265173 ((O' i).comap (algebraMap K L)) π := fun i => c i ▸ u
  have q' : ∀ i (a : ℚ), (a : L) ∈ O' i := fun i a => map_ratCast (algebraMap K L) a ▸
    (c i).ge (show algebraMap K L a ∈ O from (map_ratCast (algebraMap K L) a).symm ▸ q a)
  obtain ⟨h₀, h1, h2⟩ := w305471 O O' q' o fun i => v709014 O u (u' i)
  generalize he : g * J * algebraMap K L π = e at w757149
  have wp : 0 < O.valuation w := zero_lt_iff.2 ((map_ne_zero _).2 w579066)
  have e0 : e ≠ 0 := fun z => by simp [z, s0.ne', w579066] at w757149
  choose γ g1 g2 using fun i => w140016 (O' i) (q' i) fg
  choose η e1 e2 using fun i r => w140016 (O' i) (q' i) (w941228 r)
  obtain ⟨k, w450000, hk⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i : {i // O' i ≠ O} => v447657 _ (u' i)
    (a := h₀ ^ s) (by rw [map_pow]; exact pow_lt_one₀ zero_le (h2 i i.2) s0.ne') (e⁻¹ ^ s * γ i))).exists
  have w716966 : O.valuation (h₀ ^ k * e⁻¹) ^ s * O.valuation w ≤ 1 := by
    have := O.valuation.map_one_add_of_lt (h1 k)
    rw [add_sub_cancel] at this
    rw [map_mul, this, one_mul, map_inv₀, inv_pow]
    exact inv_mul_le_one_of_le₀ w757149 zero_le
  generalize hh : h₀ ^ k * e⁻¹ = h at w716966
  have hp : 0 < O.valuation h ^ s := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hh ▸ mul_ne_zero (fun z => by simpa [z] using h1 k)
    (inv_ne_zero e0)))) s
  have a : ∀ i, (O' i).valuation (h ^ s * γ i) < 1 ∨ (h ^ s * γ i ∈ O' i ∧ ∀ r ∈ I,
      (O' i).valuation (h ^ r * (η i r * J * algebraMap K L π)) < 1) := fun i => by
    by_cases z : O' i = O
    · rw [z]
      refine hy.imp (fun y => ?_) fun y => ⟨(O.valuation_le_one_iff _).1 ?_, fun r m => lt_of_pow_lt_pow_left₀ s zero_le_one ?_⟩
      · rw [map_mul, map_pow]; exact (mul_lt_mul_of_pos_left (y _ (g1 i)) hp).trans_le w716966
      · rw [map_mul, map_pow]; exact (mul_le_mul_right (y.1 _ (g1 i)) _).trans w716966
      · rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_comm r, pow_mul, one_pow]
        exact (mul_lt_mul_of_pos_left (y.2 r m _ (e1 i r)) (pow_pos hp r)).trans_le (mul_pow (M := O.ValueGroup) .. ▸ pow_le_one₀ zero_le w716966)
    · refine .inl ?_
      rw [← hh, mul_pow, ← pow_mul, mul_comm k, pow_mul, mul_assoc]
      exact hk ⟨i, z⟩
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => (eventually_all_finset I).2 fun r m => show ∀ᶠ n in atTop, (O' i).valuation
    ((h ^ s * γ i) ^ n * (h ^ r * (η i r * J * algebraMap K L π))) < 1 from (a i).elim (v447657 _ (u' i) · _) fun y => .of_forall fun n =>
      mul_comm (G := L) .. ▸ w335847 _ (y.2 r m) (pow_mem y.1 n)).exists
  let N : Submodule (O.comap (algebraMap K L)) L := ⟨⟨⟨{x | ∀ i, (O' i).valuation (x * algebraMap K L π) < 1},
    fun a b i => add_mul (R := L) .. ▸ (O' i).valuation.map_add_lt (a i) (b i)⟩, by simp⟩, fun a x b i => by
      rw [Algebra.smul_def, mul_assoc, mul_comm]; exact w335847 _ (b i) ((c i).ge a.2)⟩
  have t : ∀ x, Algebra.trace K L (x * algebraMap K L π) = π * Algebra.trace K L x := fun x => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  refine ⟨h, n, N, ?_, fun z => ?_, fun x m => ⟨by_contra fun z => ?_, fun y b i => ?_⟩, fun r m x b i => (hn i r m).trans_le' ?_⟩
  · have := w318652 u
    have := IsIntegralClosure.finite (O.comap (algebraMap K L)) K L (integralClosure (O.comap (algebraMap K L)) L)
    refine Submodule.fg_of_fg_map_injective (LinearMap.mulRight _ (algebraMap K L π)) (mul_left_injective₀ (by simp [u.1]))
      ((Module.Finite.iff_fg (N := (integralClosure _ L).toSubmodule).1 this).of_le ?_)
    rintro _ ⟨x, m, rfl⟩
    exact int _ fun i => ((O' i).valuation_le_one_iff _).1 (m i).le
  · have := tr (h₀ ^ k) (fun i => if O' i = O then 1 else 0) fun i => by
      split_ifs with z
      · rw [z]; simpa using h1 k
      · simpa using pow_lt_one₀ zero_le (h2 i z) w450000.ne'
    rw [show h₀ ^ k = h * g * J * algebraMap K L π by rw [mul_assoc h, mul_assoc h, he, ← hh, inv_mul_cancel_right₀ e0], t] at this
    obtain ⟨i, o⟩ := o
    have n : ((∑ i, if O' i = O then 1 else 0 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 fun z => by
      simpa [o] using Finset.sum_eq_zero_iff.1 z i (Finset.mem_univ i)
    generalize (∑ i, if O' i = O then 1 else 0 : ℕ) = l at n this
    refine (v863990 (O.comap (algebraMap K L)) n (natCast_mem _ _) (by simpa using q (l : ℚ)⁻¹)).not_lt ?_
    simpa only [sub_sub_cancel] using Valuation.map_sub_lt _ (w335847 _ u.2.1 z) this
  · have := tr _ 0 fun i => by simpa only [Pi.zero_apply, Nat.cast_zero, sub_zero] using m i
    simp only [t, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, sub_zero] at this
    have n : Algebra.trace K L x ≠ 0 := fun e => z (e ▸ zero_mem _)
    obtain ⟨j, a, b⟩ := u.2.2 _ n
    have pa := (ValuationSubring.valuation_le_one_iff ..).1 u.2.1.le
    have p0 := u.1
    obtain j | j := j
    · exact z (by simpa [p0] using mul_mem a (pow_mem pa j))
    · refine (w335847 _ this (mul_mem b (pow_mem pa j))).ne ((congrArg _ ?_).trans (map_one _))
      simp [pow_succ]
      field_simp
  · rw [mul_assoc, mul_comm]
    refine w335847 _ (m i) (((O' i).valuation_le_one_iff _).1 (.trans ?_ ((a i).elim le_of_lt fun y => ((O' i).valuation_le_one_iff _).2 y.1)))
    rw [map_mul, map_mul]
    exact mul_le_mul_right (g2 i y b) _
  · rw [show (h ^ s * γ i) ^ n * (h ^ r * (η i r * J * algebraMap K L π)) = h ^ (s * n + r) * (γ i ^ n * η i r) * J * algebraMap K L π by ring]
    simp only [map_mul _ _ J, map_mul _ _ (algebraMap K L π), map_mul _ (h ^ _)]
    gcongr
    exact w788416 _ (g2 i) (e2 i r) n x b
end

end w740347.w196953.w339835
