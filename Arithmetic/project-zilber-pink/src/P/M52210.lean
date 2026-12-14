import P.M89994

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w476154.G
open Polynomial Filter
open w245920 (w509195 w612381 w676963 w938593)
variable {p : ℕ} [Fact p.Prime] (u : w938593 p) {e : PowerSeries u.W →+* ℂ} {O : Subring ℂ}

theorem w539127 {x : u.W} : IsUnit x ↔ ¬ u.v.ν x ≤ (p : ℝ)⁻¹ := by
  have h := (u.hW x).1 x.2
  refine ⟨fun k l => k.exists_right_inv.elim fun y e => ?_, fun l => ?_⟩
  · have := congrArg (fun a : u.W => u.v.ν a) e
    simp only [Subring.coe_mul, Subring.coe_one, map_mul, map_one] at this
    exact (((mul_le_of_le_one_right (u.v.ν.nonneg _) ((u.hW y).1 y.2).2).trans l).trans_lt
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))).ne this
  have k := h.2.eq_of_not_lt (mt (u.w420516.1 x h.1) l)
  exact .of_mul_eq_one ⟨x.1⁻¹, (u.hW _).2 ⟨inv_mem h.1, by rw [map_inv₀, k, inv_one]⟩⟩
    (Subtype.ext (mul_inv_cancel₀ (u.v.ν.ne_zero_iff.1 (k.trans_ne one_ne_zero))))
theorem w621839 : Irreducible (p : u.W) ∧ ∀ {x : u.W}, x ≠ 0 → ∃ n : ℕ, Associated ((p : u.W) ^ n) x := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt)
  refine ⟨⟨fun h => (w539127 u).1 h u.v.hp.2.le, fun a b e => ?_⟩, fun {x} h => ?_⟩
  · rw [w539127, w539127, ← not_and_or]
    exact fun k => ((mul_le_mul k.1 k.2 (u.v.ν.nonneg _) p0.le).trans_lt (mul_lt_of_lt_one_left p0 p1)).ne'
      (u.v.hp.2.symm.trans ((congrArg (fun a : u.W => u.v.ν a) e).trans (u.v.ν.map_mul _ _)))
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (u.v.ν.pos (Subtype.coe_ne_coe.2 h)) p1
  clear h
  induction n generalizing x with
  | zero => exact (l.not_ge (((u.hW x).1 x.2).2.trans_eq (pow_zero _).symm)).elim
  | succ n ih =>
    by_cases k : u.v.ν x ≤ (p : ℝ)⁻¹
    · obtain ⟨m, a⟩ := ih (x := ⟨x / p, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (natCast_mem _ p), by
        rwa [map_div₀, u.v.hp.2, div_le_one p0]⟩⟩) (by rwa [map_div₀, u.v.hp.2, lt_div_iff₀ p0, ← pow_succ])
      exact ⟨m + 1, (pow_succ (p : u.W) m).symm ▸ (a.mul_right p).trans (.of_eq (Subtype.ext
        (div_mul_cancel₀ x.1 (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))))⟩
    exact ⟨0, (pow_zero (p : u.W)).symm ▸ (associated_one_iff_isUnit.2 ((w539127 u).2 k)).symm⟩
theorem w197625 : IsDiscreteValuationRing u.W := .ofHasUnitMulPowIrreducibleFactorization ⟨_, w621839 u⟩
theorem w266859 (P : Ideal (PowerSeries u.W)) [h : P.IsPrime] (n : (p : PowerSeries u.W) ∉ P) : ∃ π, P = .span {π} := by
  have := w197625 u
  by_cases m : PowerSeries.X ∈ P
  · refine ⟨_, le_antisymm (fun f a => Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 (by_contra fun z => ((w621839 u).2 z).elim
      fun k b => n (h.mem_of_pow_mem k (P.mem_of_dvd ?_ (PowerSeries.map_constantCoeff_le_self_of_X_mem m
        (Ideal.mem_map_of_mem _ a))))))) ((Ideal.span_singleton_le_iff_mem _).2 m)⟩
    simpa using map_dvd PowerSeries.C b.symm.dvd
  obtain ⟨g, a⟩ := (IsPrincipalIdealRing.principal (P.map PowerSeries.constantCoeff)).principal
  obtain ⟨T, b, -, c⟩ := PowerSeries.exist_eq_span_eq_ncard_of_X_notMem m a.symm (Set.finite_singleton g)
  exact (Set.ncard_eq_one.1 (c.trans (Set.ncard_singleton g))).elim fun π k => ⟨π, b.trans (congrArg _ k)⟩
theorem w348245 {Ω : Type} [CommRing Ω] (w912599 : ∀ a : ℂ, IsIntegral O a → a ∈ O) (s : O →+* Ω) {a : ℂ}
    (h : ∀ x y : O, y * a = x → s y = 0 → s x = 0) (n : ℕ) :
    ∀ f : O[X], f.natDegree = n → aeval a f = 0 → f.map s ≠ 0 → ∃ x y : O, y * a = x ∧ s y ≠ 0 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro f d z m
  obtain ⟨w, k⟩ : ∃ w : O, f.leadingCoeff * a = w := ⟨⟨_, w912599 _ (isIntegral_leadingCoeff_smul f a z)⟩, rfl⟩
  refine (em _).elim (fun l => ?_) fun l => ⟨w, _, k, l⟩
  rw [← f.eraseLead_add_monomial_natDegree_leadingCoeff] at z m
  rw [Polynomial.map_add, map_monomial, l, map_zero, add_zero] at m
  obtain _ | n := n
  · exact (m (by rw [eq_C_of_natDegree_eq_zero d, eraseLead_C, Polynomial.map_zero])).elim
  refine ih _ (Nat.lt_succ_of_le (natDegree_add_le_of_degree_le (f.eraseLead_natDegree_le.trans_eq (by rw [d]; rfl))
    (natDegree_monomial_le w))) _ rfl (.trans ?_ z) (by rwa [Polynomial.map_add, map_monomial, h w _ k l, map_zero, add_zero])
  rw [map_add, map_add, aeval_monomial, aeval_monomial, d, pow_succ', ← mul_assoc]
  exact congrArg (_ + · * _) k.symm
variable {u} (A : w676963 u e O) {V : ValuationSubring ℂ}
include A
theorem w228463 (f) : e f ∈ O := (A.int _).2 (isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range)))
theorem w018320 (h : ∀ f, e f ∈ V) : O ≤ V.toSubring := fun a m => (IsIntegrallyClosed.isIntegral_iff.1 (((A.int a).1 m).map_of_comp_eq
  (T := V) (Subring.inclusion (S := e.range) (T := V.toSubring) fun _ ⟨f, k⟩ => k ▸ h f) (RingHom.id ℂ) rfl)).elim
    fun y k => (show y.1 = a from k) ▸ y.2
theorem w379868 {Ω : Type} [CommRing Ω] [IsDomain Ω] {s : O →+* Ω} (s0 : ∀ a, s a = 0 ↔ V.valuation a < 1) (w119351 : (p : ℂ)⁻¹ ∈ V) {a : ℂ}
    (m : a ∈ V) : ∃ x y : O, y * a = x ∧ s y ≠ 0 := by
  have := w197625 u
  have := RingHom.ker_isPrime (s.comp (e.codRestrict O (w228463 A)))
  obtain ⟨π, hπ⟩ := w266859 u (RingHom.ker (s.comp (e.codRestrict O (w228463 A)))) fun z => (mul_lt_one_of_nonneg_of_lt_one_left zero_le
    ((s0 _).1 z) ((V.valuation_le_one_iff _).2 w119351)).ne (by
      rw [RingHom.codRestrict_apply, map_natCast, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero), map_one])
  obtain ⟨P, P0, w047994⟩ := A.alg a
  obtain ⟨P, rfl⟩ := map_surjective _ e.rangeRestrict_surjective P
  replace P0 : P ≠ 0 := fun z => P0 (by rw [z, Polynomial.map_zero])
  obtain ⟨k, Q, w087246, rfl⟩ := WfDvdMonoid.max_power_factor' P0 (x := C π) fun z => this.ne_top
    (hπ.trans (Ideal.span_singleton_eq_top.2 (isUnit_C.1 z)))
  rw [← C_pow] at P0 w047994
  rw [aeval_def, eval₂_map, eval₂_mul, eval₂_C] at w047994
  let _ := (Subring.inclusion (S := e.range) (T := O) fun _ ⟨f, k⟩ => k ▸ w228463 A f).toAlgebra
  have : IsScalarTower e.range O ℂ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral e.range O := ⟨fun x => isIntegral_algebraMap_iff.1 ((A.int x.1).1 x.2)⟩
  exact w348245 (fun a i => (A.int a).2 (isIntegral_trans a i)) s (fun x y k l => (s0 x).2 (by
    rw [← k, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ((s0 y).1 l) ((V.valuation_le_one_iff _).2 m))) _ (Q.map (e.codRestrict O (w228463 A)))
    rfl ((eval₂_map (e.codRestrict O (w228463 A)) (algebraMap O ℂ) a).trans ((mul_eq_zero.1 w047994).resolve_left ((map_ne_zero_iff e A.inj).2
      (C_ne_zero.1 (left_ne_zero_of_mul P0))))) fun z => w087246 ((C_dvd_iff_dvd_coeff _ _).2 fun i => Ideal.mem_span_singleton.1 (hπ.le (by
        rw [RingHom.mem_ker, ← coeff_map, ← Polynomial.map_map, z, coeff_zero])))
omit A
variable (e) in
def w732858 : Subgroup w509195 := ⟨⟨⟨w612381 e, fun {a _} x y f => (congrArg a (y f)).trans (x f)⟩, fun _ => rfl⟩,
  fun {a} x f => a.symm_apply_eq.2 (x f).symm⟩
theorem v569334 {n : ℕ} {ρ : w509195 → w427199 n ℤ_[p]} {P} (r : w245920.w765278 (w612381 e) P ρ) {ε : ℝ} (ε0 : 0 ≤ ε) :
    ∃ N : Subgroup (w732858 e), N.Normal ∧ ∀ σ, σ ∈ N ↔ w536022 ε (ρ σ.1 - 1) := by
  let I : Ideal ℤ_[p] := ⟨⟨⟨{x | ‖x‖ ≤ ε}, fun a b => (PadicInt.nonarchimedean _ _).trans (max_le a b)⟩, norm_zero.trans_le ε0⟩,
    fun c _ a => (norm_mul_le_of_le c.norm_le_one a).trans_eq (one_mul _)⟩
  refine ⟨_, MonoidHom.normal_ker ((Ideal.Quotient.mk I).mapMatrix.toMonoidHom.comp
    ⟨⟨fun σ => ρ σ.1, r.1⟩, fun a b => r.2.1 _ a.2 _ b.2⟩), fun σ => ?_⟩
  show (Ideal.Quotient.mk I).mapMatrix (ρ σ.1) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk I).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ => Ideal.Quotient.eq_zero_iff_mem (I := I)
theorem w770264 (m : ℕ) : (p : ℂ) ^ m ∈ O := pow_mem (natCast_mem O p) m
variable (O) in
def w912200 (N : Subgroup (w732858 e)) : Subring ℂ where
  carrier := {a | (∃ m, (p : ℂ) ^ m * a ∈ O) ∧ ∀ σ ∈ N, σ.1 a = a}
  mul_mem' := fun ⟨⟨m, a⟩, b⟩ ⟨⟨k, c⟩, d⟩ => ⟨⟨m + k, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem a c⟩,
    fun σ x => by rw [map_mul, b σ x, d σ x]⟩
  add_mem' := fun ⟨⟨m, a⟩, b⟩ ⟨⟨k, c⟩, d⟩ => ⟨⟨m + k, by
    rw [pow_add, mul_add, mul_right_comm, mul_assoc _ (_ ^ k)]; exact add_mem (mul_mem a (w770264 k)) (mul_mem (w770264 m) c)⟩,
      fun σ x => by rw [map_add, b σ x, d σ x]⟩
  one_mem' := ⟨⟨0, mul_mem (w770264 0) O.one_mem⟩, fun _ _ => map_one _⟩
  zero_mem' := ⟨⟨0, mul_mem (w770264 0) O.zero_mem⟩, fun _ _ => map_zero _⟩
  neg_mem' := fun ⟨⟨m, a⟩, b⟩ => ⟨⟨m, by rw [mul_neg]; exact neg_mem a⟩, fun σ x => by rw [map_neg, b σ x]⟩
theorem top {N : Subgroup (w732858 e)} {h : w509195} (J : Ideal.span {b : w912200 O N | ∃ y : O, (∀ σ ∈ N, σ.1 y = y) ∧ h y - y = b} = ⊤) :
    ∃ (m k : ℕ) (x y : Fin k → O), (∀ σ ∈ N, ∀ i, σ.1 (x i) = x i ∧ σ.1 (y i) = y i) ∧ ∑ i, x i * (h (y i) - y i) = (p : ℂ) ^ m := by
  obtain ⟨k, c, g, z⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 J)
  choose y w223984 y2 using fun i => (g i).2
  choose m hm using fun i => (c i).2.1
  have : ∀ i, ∃ x : O, x.1 = p ^ (∑ i, m i) * c i := fun i => ⟨⟨_, by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), pow_add, mul_assoc]; exact mul_mem (w770264 _) (hm i)⟩, rfl⟩
  choose x hx using this
  refine ⟨∑ i, m i, k, x, y, fun σ a i => ⟨by rw [hx, map_mul, map_pow, map_natCast, (c i).2.2 σ a], w223984 i σ a⟩, ?_⟩
  replace z := congrArg (w912200 O N).subtype z
  simp only [map_sum, smul_eq_mul, map_mul, map_one, Subring.subtype_apply] at z
  simp only [hx, y2, mul_assoc, ← Finset.mul_sum, z, mul_one]
theorem w484656 {τ : w509195} (l : O ≤ V.toSubring) (t0 : ∀ b ∈ O, V.valuation (τ b - b) < 1) {a x y : ℂ} (m : a ∈ V) (hx : x ∈ O) (hy : y ∈ O)
    (b : y * a = x) (c : ¬ V.valuation y < 1) : V.valuation (τ a - a) < 1 := by
  replace c := ((V.valuation_le_one_iff _).2 (l hy)).eq_of_not_lt c
  have k : V.valuation ((τ y - y) * a) < 1 := by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (t0 y hy) ((V.valuation_le_one_iff _).2 m)
  have := V.valuation.map_sub_lt (t0 x hx) k
  rwa [show τ x - x - (τ y - y) * a = τ y * (τ a - a) by rw [← b, map_mul]; ring, map_mul,
    V.valuation.map_eq_of_sub_lt ((t0 y hy).trans_eq c.symm), c, one_mul] at this
theorem w884758 {N : Subgroup (w732858 e)} {b : Finset ℂ} (c : ∀ σ : w732858 e, (∀ x ∈ b, σ.1 x = x) → σ ∈ N) (τ : w509195)
    (k : ∀ F : Finset ℂ, ∃ σ ∈ N.map (w732858 e).subtype, ∀ a ∈ F, σ a = τ a) : τ ∈ N.map (w732858 e).subtype := by
  have a : τ ∈ w732858 e := fun f => by
    obtain ⟨_, ⟨σ, -, rfl⟩, x⟩ := k {e f}
    exact (x _ (Finset.mem_singleton_self _)).symm.trans (σ.2 f)
  obtain ⟨_, ⟨σ, g, rfl⟩, l⟩ := k b
  exact ⟨⟨τ, a⟩, (N.mul_mem_cancel_left (N.inv_mem g)).1 (c _ fun x m => (σ.1.symm_apply_eq.2 (l x m).symm :)), rfl⟩

theorem w711549 : w881677 := fun p _ u e t O _ A _ n ρ ε ⟨r, un⟩ ε0 h w941228 w902915 => by
  obtain ⟨N, nN, w085608⟩ := v569334 r ε0.le
  refine (top (N := N) (h := h) (by_contra fun J => ?_)).imp fun m => .imp fun k => .imp fun x => .imp fun y =>
    .imp_left fun z σ a b => z ⟨σ, a⟩ ((w085608 _).2 b)
  obtain ⟨V, v1, v2⟩ := Ideal.image_subset_nonunits_valuationSubring _ J
  have w951878 : ∀ f, e f ∈ V := fun f => v1 ⟨⟨0, mul_mem (w770264 0) (w228463 A f)⟩, fun σ _ => σ.2 f⟩
  have w119351 : (p : ℂ)⁻¹ ∈ V := v1 ⟨⟨1, by rw [pow_one, mul_inv_cancel₀ (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero)]; exact O.one_mem⟩,
    fun σ _ => by rw [map_inv₀, map_natCast]⟩
  obtain ⟨s, s0⟩ : ∃ s : O →+* IsLocalRing.ResidueField V, ∀ a, s a = 0 ↔ V.valuation a < 1 := ⟨(IsLocalRing.residue V).comp
    (Subring.inclusion (w018320 A w951878)), fun a => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff ⟨a, w018320 A w951878 a.2⟩)⟩
  have s1 : ∀ a b : O, s a = s b ↔ V.valuation (b.1 - a.1) < 1 := fun a b => by rw [eq_comm, ← sub_eq_zero, ← map_sub, s0]; rfl
  obtain ⟨b, -, c⟩ := r.2.2 ε ε0
  obtain ⟨k, hk⟩ : ∃ k : O →+* O, ∀ a, (k a).1 = h a := ⟨h.toRingHom.restrict O O (w006465 A w941228), fun _ => rfl⟩
  obtain ⟨_, ⟨σ, g, rfl⟩, hσ⟩ := conj A.alg (G := N.map (w732858 e).subtype) (by rintro _ ⟨σ, -, rfl⟩ _ ⟨f, rfl⟩; exact σ.2 f)
    (by rintro _ ⟨σ, -, rfl⟩; exact w006465 A σ.2) (w884758 fun σ x => (w085608 σ).2 fun i j => (c σ.1 σ.2 x i j).le) s (s.comp k) fun a z => by
    rw [RingHom.comp_apply, s1, hk]
    replace z : ∀ σ ∈ N, σ.1 a = a := fun σ g => z _ ⟨σ, g, rfl⟩
    have m : h a - a ∈ w912200 O N := ⟨⟨0, mul_mem (w770264 0) (sub_mem (w006465 A w941228 _ a.2) a.2)⟩, fun σ g => by
      rw [map_sub, z σ g, show σ.1 (h a) = h a from h.symm_apply_eq.1 (z _ (nN.conj_mem' σ g ⟨h, w941228⟩))]⟩
    exact V.mem_nonunits_iff.1 (v2 ⟨⟨_, m⟩, Ideal.subset_span ⟨a, z, rfl⟩, rfl⟩)
  refine w902915 ((w085608 ⟨h, w941228⟩).1 ((N.mul_mem_cancel_right (N.inv_mem g)).1 ((w085608 _).2 ?_)))
  rw [un V w951878 w119351 _ (⟨h, w941228⟩ * σ⁻¹ : w732858 e).2 fun a m => ?_, sub_self]
  · exact fun _ _ => norm_zero.trans_le ε0.le
  obtain ⟨x, y, b, c⟩ := w379868 A s0 w119351 m
  refine w484656 (w018320 A w951878) (fun b m => ?_) m x.2 y.2 b ((s0 y).not.1 c)
  have := (s1 _ _).1 (hσ ⟨_, w006465 A σ⁻¹.2 _ m⟩ ⟨b, m⟩ (σ.1.apply_symm_apply b))
  rw [hk] at this
  exact this

end w581521.w476154.G
