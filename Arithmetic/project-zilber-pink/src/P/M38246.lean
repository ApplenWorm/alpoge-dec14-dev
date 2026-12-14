import P.M75207
import P.M85509
import P.M95035
import P.M91952
import P.M19542

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w036667
section
open LieAlgebra LieModule
open Module (End)
variable {K L M κ : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {H : LieSubalgebra K L} [Fintype κ] (b : Basis κ H)

omit [CharZero K] in
theorem gen {p : L → Prop} (z : p 0) (a : ∀ x y, p x → p y → p (x + y) ∧ p ⁅x, y⁆) (s : ∀ (c : K) x, p x → p (c • x))
    (e : ∀ i, p (b.e i)) (f : ∀ i, p (b.f i)) (x : L) : p x :=
  let S : LieSubalgebra K L :=
    { carrier := {x | p x}
      add_mem' := fun u v => (a _ _ u v).1
      zero_mem' := z
      smul_mem' := s
      lie_mem' := fun u v => (a _ _ u v).2 }
  (LieSubalgebra.lieSpan_le (K := S)).2 (Set.union_subset (Set.range_subset_iff.2 e) (Set.range_subset_iff.2 f))
    (b.span_ef.ge trivial)

omit [CharZero K] in
theorem w731930 (c : κ → K) {μ : κ → K} {w : M} (h : ∀ j, ⁅b.h j, w⁆ = μ j • w) :
    ⁅∑ j, c j • b.h j, w⁆ = (∑ j, c j * μ j) • w := by
  simp only [sum_lie, smul_lie, h, Finset.sum_smul, mul_smul]

theorem ht : ∃ c : κ → K, ∀ i, ∑ j, c j * b.A i j = 1 := by
  classical
  obtain ⟨c, e⟩ := (Matrix.mulVec_surjective_iff_isUnit (A := (Int.castRingHom K).mapMatrix b.A)).2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (by
      rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 b.nondegen)))) 1
  exact ⟨c, fun i => (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (congrFun e i)⟩

omit [CharZero K] in
theorem v156606 {t x : L} {u : M} {c d : K} (p : ⁅t, x⁆ = c • x) (q : ⁅t, u⁆ = d • u) : ⁅t, ⁅x, u⁆⁆ = (d + c) • ⁅x, u⁆ := by
  rw [leibniz_lie, p, q, smul_lie, lie_smul, add_comm, add_smul]

variable {A : End K M} (st : ∀ P : LieSubmodule K L M, ∀ v ∈ P, A v ∈ P) (cm : ∀ (x : L) v, A ⁅x, v⁆ = ⁅x, A v⁆)
include st cm
theorem top {w : M} (e : ∀ i, ⁅b.e i, w⁆ = 0) {μ : κ → K} (h : ∀ i, ⁅b.h i, w⁆ = μ i • w) : ∃ s : K, s • w = A w := by
  obtain ⟨c, hc⟩ := ht b
  let N : Submodule K M := sInf {P | w ∈ P ∧ ∀ i, ∀ u ∈ P, ⁅b.f i, u⁆ ∈ P}
  have n1 : w ∈ N := Submodule.mem_sInf.2 fun _ p => p.1
  have w570428 : ∀ i, ∀ u ∈ N, ⁅b.f i, u⁆ ∈ N := fun i u m => Submodule.mem_sInf.2 fun P p => p.2 i u (Submodule.mem_sInf.1 m P p)
  have k : ∀ x : L, ⁅x, w⁆ ∈ N → (∀ i, ∀ u ∈ N, ⁅⁅x, b.f i⁆, u⁆ ∈ N) → ∀ u ∈ N, ⁅x, u⁆ ∈ N := fun x p q u m =>
    (Submodule.mem_sInf.1 m (N ⊓ N.comap (toEnd K L M x)) ⟨⟨n1, p⟩, fun i u r => ⟨w570428 i u r.1,
      show ⁅x, ⁅b.f i, u⁆⁆ ∈ N by rw [leibniz_lie]; exact add_mem (q i u r.1) (w570428 i _ r.2)⟩⟩).2
  have w074350 : ∀ j, ∀ u ∈ N, ⁅b.h j, u⁆ ∈ N := fun j => k _ (by rw [h]; exact N.smul_mem _ n1) fun i u m => by
    rw [b.lie_h_f, zsmul_lie]; exact zsmul_mem (w570428 i u m) _
  have w809400 : ∀ j, ∀ u ∈ N, ⁅b.e j, u⁆ ∈ N := fun j => k _ (by rw [e]; exact zero_mem _) fun i u m => by
    rcases eq_or_ne j i with rfl | d
    · rw [(b.sl2 j).lie_e_f]; exact w074350 j u m
    · rw [b.lie_e_f_ne j i d, zero_lie]; exact zero_mem _
  have w888237 := gen b (p := fun x => ∀ u ∈ N, ⁅x, u⁆ ∈ N) (fun u _ => by rw [zero_lie]; exact zero_mem _)
    (fun x y p q => ⟨fun u m => by rw [add_lie]; exact add_mem (p u m) (q u m),
      fun u m => by rw [lie_lie]; exact sub_mem (p _ (q u m)) (q _ (p u m))⟩)
    (fun c x p u m => by rw [smul_lie]; exact N.smul_mem c (p u m)) w809400 w570428
  have t1 := w731930 b c h
  have t2 : ∀ i, ⁅∑ j, c j • b.h j, b.f i⁆ = (-1 : K) • b.f i := fun i => by
    rw [w731930 b c (μ := fun j => -b.A i j) fun j => by rw [b.lie_h_f, ← Int.cast_smul_eq_zsmul K, Int.cast_neg], ← hc i]
    simp
  generalize ∑ j, c j • b.h j = t at t1 t2
  generalize ∑ j, c j * μ j = ν at t1
  let E := (toEnd K L M t).eigenspace
  let Q := ⨆ k : ℕ, E (ν - (k + 1))
  have q : ∀ i (k : ℕ), E (ν - k) ≤ Q.comap (toEnd K L M (b.f i)) := fun i k u m => le_iSup (fun k : ℕ => E (ν - (k + 1))) k
    (End.mem_eigenspace_iff.2 ((v156606 (t2 i) (End.mem_eigenspace_iff.1 m)).trans (congrArg (· • _) (by ring))))
  obtain ⟨_, m, u, m', z⟩ := Submodule.mem_sup.1 (Submodule.mem_sInf.1 (st ⟨N, fun {x u} => w888237 x u⟩ w n1) ((K ∙ w) ⊔ Q)
    ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self w), fun i u m => Submodule.mem_sup_right
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (q i 0 (End.mem_eigenspace_iff.2 (by simpa using t1))))
        (iSup_le fun k => by simpa using q i (k + 1)) m)⟩)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  have : u = 0 := Submodule.disjoint_def.1 (End.eigenspaces_iSupIndep (toEnd K L M t) ν) u
    (End.mem_eigenspace_iff.2 (by
      rw [eq_sub_of_add_eq' z, toEnd_apply_apply, lie_sub, lie_smul, ← cm, t1, map_smul, smul_sub, smul_comm]))
    ((iSup_le fun k => le_iSup₂_of_le (ν - (k + 1)) (mt sub_eq_self.1 (Nat.cast_add_one_ne_zero k)) le_rfl : Q ≤ _) m')
  exact ⟨s, by rw [← z, this, add_zero]⟩

include b in
theorem v062926 [IsAlgClosed K] [FiniteDimensional K L] [FiniteDimensional K M] (z : ∀ t : L, (∀ x : L, ⁅t, x⁆ = 0) → t = 0)
    (φ : K →+* K) (f : L →+ L) (g : M →+ M) (f1 : Function.Surjective f) (f2 : ∀ (c : K) x, ∃ d : K, f (c • x) = d • f x)
    (w207706 : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (w816711 : ∀ t ∈ H, ∀ (c : K) x, ⁅t, x⁆ = c • x → ⁅t, f x⁆ = c • f x)
    (g1 : Function.Injective g) (g2 : ∀ c v, g (c • v) = φ c • g v) (w731638 : ∀ x v, ⁅x, g v⁆ = g ⁅f x, v⁆)
    (w969539 : ∀ v, A (g v) = g (A v)) {a : K} (ha : A.HasEigenvalue a) : φ a = a := by
  have w337210 : ∀ j (m : ℤ) x, ⁅b.h j, x⁆ = m • x → ⁅b.h j, f x⁆ = m • f x := fun j m x p => by
    rw [← Int.cast_smul_eq_zsmul K] at p ⊢; exact w816711 _ (b.h' j).2 _ _ p
  have w182488 : ∀ j, f (b.h j) = b.h j := fun j => sub_eq_zero.1 (z _ (f1.forall.2 (
    have k : ∀ (m : ℤ) x, ⁅b.h j, x⁆ = m • x → ⁅f (b.h j) - b.h j, f x⁆ = 0 := fun m x p => by
      rw [sub_lie, ← w207706, w337210 j m x p, p, map_zsmul, sub_self]
    gen b (by simp) (fun x y p q => ⟨by rw [map_add, lie_add, p, q, add_zero], by
      rw [w207706, leibniz_lie, p, q, zero_lie, lie_zero, add_zero]⟩) (fun c x p => by
        obtain ⟨d, e⟩ := f2 c x
        rw [e, lie_smul, p, smul_zero]) (fun i => k _ _ (b.lie_h_e i j)) fun i => k _ _ (b.lie_h_f i j))))
  obtain ⟨c, hc⟩ := ht b
  let E : K → Prop := fun ν => ∃ (v : M) (μ : κ → K), v ≠ 0 ∧ A v = a • v ∧ (∀ j, ⁅b.h j, v⁆ = μ j • v) ∧ ∑ j, c j * μ j = ν
  obtain ⟨w366876, e0⟩ : ∃ ν, E ν := by
    let C : LieSubmodule K L M := ⟨A.eigenspace a, fun {x v} m => End.mem_eigenspace_iff.2 (by
      rw [cm, End.mem_eigenspace_iff.1 m, lie_smul])⟩
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.2 ha
    have := b.isLieAbelian_cartan
    obtain ⟨χ, _⟩ := exists_nontrivial_weightSpace_of_isSolvable K H C
    obtain ⟨v, v0⟩ := exists_ne (0 : weightSpace C χ)
    exact ⟨_, v.1.1, fun i => χ (b.h' i), fun z => v0 (Subtype.ext (Subtype.ext z)), End.mem_eigenspace_iff.1 v.1.2,
      fun i => congrArg Subtype.val ((mem_weightSpace χ _).1 v.2 (b.h' i)), rfl⟩
  obtain ⟨m, p, q⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => ¬E (w366876 + m)) (by simpa using e0)
    (by_contra fun z => Set.infinite_of_injective_forall_mem (f := fun m : ℕ => w366876 + m) (fun i j u => by simpa using u)
      (fun m => by
        obtain ⟨v, μ, v0, -, p, q⟩ := not_not.1 fun u => z ⟨m, u⟩
        exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (q ▸ w731930 b c p), v0⟩)
      (toEnd K L M (∑ j, c j • b.h j)).finite_hasEigenvalue)
  obtain ⟨v, μ, v0, v1, v2, v3⟩ := not_not.1 p
  have k : ∀ i (x : L), (∀ j, ⁅b.h j, x⁆ = b.A i j • x) → ⁅x, v⁆ = 0 := fun i x r => by_contra fun n => q
    ⟨_, _, n, by rw [cm, v1, lie_smul], fun j => v156606 ((r j).trans (Int.cast_smul_eq_zsmul K _ _).symm) (v2 j), by
      simp only [mul_add, Finset.sum_add_distrib, hc, v3, Nat.cast_succ, add_assoc]⟩
  obtain ⟨s, e⟩ := top b st cm (w := v + g v) (μ := μ) (fun i => by
    rw [lie_add, w731638, k i _ (b.lie_h_e i), k i _ fun j => w337210 j _ _ (b.lie_h_e i j), map_zero, add_zero]) fun i => by
      obtain ⟨N, u⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := b.sl2 i) ⟨v0, v2 i, k i _ (b.lie_h_e i)⟩
      rw [lie_add, w731638, w182488, v2, g2, u, map_natCast, smul_add]
  have e1 : A (g v) = φ a • g v := by rw [w969539, v1, g2]
  have e2 : (a - s) • v = (s - φ a) • g v := by
    rw [map_add, v1, e1] at e
    linear_combination (norm := module) -e
  have w694113 : ((s - φ a) * (φ a - a)) • g v = 0 := by
    have := congrArg A e2
    rw [map_smul, map_smul, v1, e1, smul_comm, e2] at this
    linear_combination (norm := module) -this
  rcases mul_eq_zero.1 ((smul_eq_zero.1 w694113).resolve_right ((map_ne_zero_iff g g1).2 v0)) with d | d
  · rw [d, zero_smul] at e2
    linear_combination -d - (smul_eq_zero.1 e2).resolve_right v0
  · exact sub_eq_zero.1 d
end

section
open Polynomial IntermediateField
variable {q : ℕ} [Fact q.Prime] {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}

theorem w717567 {S : Set ℂ} {x : ℂ} (m : x ∈ adjoin ℚ S) {φ ψ : ℂ →+* ℂ} (h : ∀ y ∈ S, φ y = ψ y) : φ x = ψ x :=
  (Subfield.closure_le (t := φ.eqLocusField ψ)).2 (Set.union_subset (Set.range_subset_iff.2 fun r =>
    (map_ratCast φ r).trans (map_ratCast ψ r).symm) h) m
theorem w844389 {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, IsIntegral ℚ a) : ∃ θ ∈ adjoin ℚ S, IsIntegral ℚ θ ∧ S ⊆ ℚ⟮θ⟯ := by
  have := f.to_subtype
  have := finiteDimensional_adjoin h
  obtain ⟨θ, e⟩ := Field.exists_primitive_element ℚ (adjoin ℚ S)
  exact ⟨θ, θ.2, (Algebra.IsIntegral.isIntegral θ).map (adjoin ℚ S).val, fun x m => by
    rw [← lift_adjoin_simple, e, lift_top]; exact subset_adjoin ℚ S m⟩
theorem w391106 {x y : ℂ} (h : IsIntegral ℚ x) (m : y ∈ (minpoly ℚ x).aroots ℂ) : ∃ τ : ℂ ≃+* ℂ, τ x = y := by
  have := adjoin.finiteDimensional h
  have : Countable ℚ⟮x⟯ := (Module.finBasis ℚ ℚ⟮x⟯).equivFun.injective.countable
  obtain ⟨τ, e⟩ := (w810138.F.w094303 ℚ⟮x⟯.toSubfield this).1 ((algHomAdjoinIntegralEquiv ℚ h).symm ⟨y, m⟩).toRingHom
  exact ⟨τ, (e (AdjoinSimple.gen ℚ x)).trans (algHomAdjoinIntegralEquiv_symm_apply_gen ℚ h _)⟩
theorem w427383 (τ : ℂ ≃+* ℂ) {x : ℂ} (h : O.valuation (τ x) < 1) : (O.comap τ.toRingHom).valuation x < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h ⊢
  simpa [ValuationSubring.mem_comap] using h

variable (v : O.valuation (q : ℂ) < 1)
include v
theorem w654060 {m : ℕ} (h : ¬ q ∣ m) : O.valuation (m : ℂ) = 1 := by
  obtain ⟨a, b, c⟩ := (Nat.prime_iff_prime_int.1 Fact.out).irreducible.coprime_iff_not_dvd.2 (mt Int.natCast_dvd_natCast.1 h)
  have k : ∀ (a : ℤ) (x : ℂ), O.valuation x < 1 → O.valuation (a * x) < 1 := fun a x u => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O a))).trans_lt u
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O m)).eq_of_not_lt fun u => ?_
  have := O.valuation.map_add_lt (k a _ v) (k b _ u)
  rw [show (a : ℂ) * q + b * m = 1 by exact_mod_cast c, map_one] at this
  exact lt_irrefl _ this
theorem v447657 {d : ℂ} (d0 : d ≠ 0) (h : IsAlgebraic ℚ d) : ∀ᶠ t : ℕ in Filter.atTop, O.valuation (q : ℂ) ^ t ≤ O.valuation d := by
  obtain ⟨n, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h.inv).exists_integral_multiple
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := O))
  obtain ⟨t, m, a, b⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 n0) q (Fact.out : q.Prime).ne_one
  have c : O.valuation (n : ℂ) = O.valuation (q : ℂ) ^ t := by
    have : O.valuation (n.natAbs : ℂ) = O.valuation (n : ℂ) := by
      obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
    rw [← this, b, Nat.cast_mul, map_mul, w654060 v a, mul_one, Nat.cast_pow, map_pow]
  refine Filter.eventually_atTop.2 ⟨t, fun t' l => (pow_le_pow_right_of_le_one' v.le l).trans ?_⟩
  rw [← c, show (n : ℂ) = w * d by rw [show (w : ℂ) = n • d⁻¹ from e, zsmul_eq_mul, inv_mul_cancel_right₀ d0], map_mul]
  exact mul_le_of_le_one_left' (O.valuation_le_one w)

variable (s : ∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1)
include s
theorem w022064 {f : ℚ[X]} (m : f.Monic) {x : ℚ_[q]} (h : aeval x f = 0) : ∃ r ∈ f.aroots ℂ, σ r = r := by
  classical
  by_contra! n
  have al : ∀ r ∈ f.aroots ℂ, IsAlgebraic ℚ r := fun r a => ⟨f, m.ne_zero, (mem_aroots.1 a).2⟩
  obtain ⟨t, ht⟩ := ((Filter.eventually_all_finset (f.aroots ℂ).toFinset).2 fun r a => v447657 v
    (sub_ne_zero.2 (n r (Multiset.mem_toFinset.1 a))) (((al r (Multiset.mem_toFinset.1 a)).algHom
      σ.toRingHom.toRatAlgHom).sub (al r (Multiset.mem_toFinset.1 a)))).exists
  set d := (f.aroots ℂ).card
  have q0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  obtain ⟨u, hu⟩ := (Padic.denseRange_ratCast q).exists_mem_open (s := {z : ℚ_[q] | ‖aeval z f / q ^ (t * d + 1)‖ < 1})
    (isOpen_lt ((f.continuous_aeval.div_const _).norm) continuous_const) ⟨x, by simp [h]⟩
  have w223984 : ‖((f.eval u / q ^ (t * d + 1) : ℚ) : ℚ_[q])‖ ≤ 1 := by
    have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℚ_[q]) u f
    simp only [eq_ratCast] at this
    push_cast
    exact this ▸ le_of_lt hu
  generalize hy : f.eval u / q ^ (t * d + 1) = y at w223984
  have y2 : O.valuation (y : ℂ) ≤ 1 := by
    rw [Rat.cast_def, map_div₀, w654060 v (m := y.den) fun z => (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den y w223984)).not_lt
      (PadicInt.norm_natCast_lt_one_iff.2 z), div_one]
    exact (O.valuation_le_one_iff _).2 (intCast_mem O _)
  have w501625 : ((f.aroots ℂ).map fun r : ℂ => (u - r) / q ^ t).prod = y * q := by
    have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) u f
    rw [← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (m.map _)] at this
    simp only [eq_ratCast] at this
    rw [Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate, ← hy, this]
    push_cast
    rw [← pow_mul, pow_succ]
    field_simp
    rfl
  refine ((mul_le_of_le_one_left' y2).trans_lt v).not_ge ?_
  rw [← map_mul, ← w501625, map_multiset_prod, Multiset.map_map]
  refine Multiset.one_le_prod_of_one_le fun _ a' => ?_
  obtain ⟨r, a, rfl⟩ := Multiset.mem_map.1 a'
  refine not_lt.1 fun z => ?_
  have := s ((u - r) / q ^ t) ((O.valuation_le_one_iff _).1 z.le) (((isAlgebraic_algebraMap u).sub (al r a)).mul
    ((isAlgebraic_natCast q).pow t).inv)
  rw [show σ ((u - r) / q ^ t) - (u - r) / q ^ t = -(σ r - r) / q ^ t by
    simp only [map_div₀, map_sub, map_ratCast, map_pow, map_natCast]; ring, map_div₀, Valuation.map_neg, map_pow,
    div_lt_one₀ (pow_pos (by simpa [pos_iff_ne_zero] using q0) t)] at this
  exact this.not_ge (ht r (Multiset.mem_toFinset.2 a))

theorem v807956 (P : v921748 q) {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, IsIntegral ℚ a) : ∃ τ φ : ℂ ≃+* ℂ,
    (∀ x, φ (P.j x) = P.j x) ∧ ∀ a ∈ S, φ a = τ.symm (σ (τ a)) := by
  obtain ⟨θ, -, i, e⟩ := w844389 f h
  let F := P.j.fieldRange
  have : Algebra.IsAlgebraic F ℂ := ⟨P.alg⟩
  have : IsAlgClosure F ℂ := ⟨inferInstance, this⟩
  let m := (minpoly F θ).map (algebraMap F ℂ)
  obtain ⟨η, m1, i', e'⟩ := w844389 (S := Set.range m.coeff) m.finite_range_coeff (Set.forall_mem_range.2
    (isIntegral_coeff_of_dvd _ m (minpoly.monic i) ((minpoly.monic (P.alg θ).isIntegral).map _) (by
      rw [IsScalarTower.algebraMap_eq ℚ F ℂ, ← Polynomial.map_map]
      exact Polynomial.map_dvd _ (minpoly.dvd_map_of_isScalarTower ℚ F θ))))
  obtain ⟨x, rfl⟩ : η ∈ F := (Subfield.closure_le (t := F)).2 (Set.union_subset (Set.range_subset_iff.2 fun r =>
    SubfieldClass.ratCast_mem F r) (Set.range_subset_iff.2 fun k => coeff_map (algebraMap F ℂ) k ▸ Subtype.mem _)) m1
  obtain ⟨r, a, c⟩ := w022064 v s (minpoly.monic i') (x := x) (P.j.injective
    ((aeval_algHom_apply P.j.toRatAlgHom x _).symm.trans ((minpoly.aeval ℚ _).trans (map_zero _).symm)))
  obtain ⟨τ, rfl⟩ := w391106 i' a
  let ψ := (τ.trans (σ.trans τ.symm)).toRingHom
  have k : m.map ψ = m := Polynomial.ext fun k => (coeff_map _ _).trans (w717567 (ψ := RingHom.id ℂ) (e' ⟨k, rfl⟩)
    fun y z => by obtain rfl := z; exact τ.symm_apply_eq.2 c)
  obtain ⟨φ, z⟩ := minpoly.exists_algEquiv_of_root' (x := ψ θ) (P.alg θ) (by
    rw [← eval_map_algebraMap]
    change m.eval _ = 0
    rw [← k, eval_map, eval₂_hom, eval_map_algebraMap, minpoly.aeval, map_zero])
  exact ⟨τ, φ.toRingEquiv, fun x => φ.commutes ⟨_, x, rfl⟩, fun a m => w717567 (φ := φ.toRingEquiv.toRingHom) (ψ := ψ) (e m)
    fun y u => by obtain rfl := u; exact z⟩

theorem w670872 (P : v921748 q) {T : Set ℂ} {b : ℕ} (hs : ∀ a ∈ T, IsAlgebraic ℚ a ∧ w581013 b a) (w477336 : ¬ q ∣ b) {ι : Type} [Finite ι]
    {t : ι → ℂ} (ht : ∀ i, t i ∈ Subfield.closure (Set.range P.j ∪ T)) {p : ℚ[X]} (p0 : p ≠ 0)
    (h : ∀ φ : ℂ ≃+* ℂ, (∀ x, φ (P.j x) = P.j x) → (∀ i, φ (t i) = t i) → ∀ a, aeval a p = 0 → φ a = a) {a : ℂ}
    (ha : aeval a p = 0) : σ a = a := by
  choose T' t1 t2 using fun i => exists_finset_of_mem_adjoin (F := ℚ) (S := Set.range P.j ∪ T)
    (Subfield.closure_mono Set.subset_union_right (ht i))
  obtain ⟨τ, φ, f1, f2⟩ := v807956 v s P (S := p.rootSet ℂ ∪ (⋃ i, T' i) ∩ T) ((p.rootSet_finite ℂ).union
    ((Set.finite_iUnion fun i => (T' i).finite_toSet).inter_of_left T)) fun a m => IsAlgebraic.isIntegral
      (m.elim (fun m => ⟨p, p0, aeval_eq_zero_of_mem_rootSet m⟩) fun m => (hs a m.2).1)
  have k : aeval (τ.symm a) p = 0 := (aeval_algHom_apply τ.symm.toRingHom.toRatAlgHom a p).trans (by rw [ha, map_zero])
  have := (f2 _ (.inl ((mem_rootSet_of_ne p0).2 k))).symm.trans (h φ f1 (fun i => w717567 (φ := φ.toRingHom) (ψ := RingHom.id ℂ)
    (t2 i) fun y m => (t1 i m).elim (fun ⟨x, e⟩ => e ▸ f1 x) fun m' => (f2 y (.inr ⟨Set.mem_iUnion.2 ⟨i, m⟩, m'⟩)).trans
      ((hs y m').2 q (O.comap τ.toRingHom) (τ.trans (σ.trans τ.symm)) Fact.out w477336 (w427383 τ (by rwa [map_natCast]))
        fun c m al => w427383 τ (by simpa using s (τ c) m (al.algHom τ.toRingHom.toRatAlgHom)))) _ k)
  simpa using this
end

open Matrix Complex w581521.L W w418758
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : w148367 n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem v537254 {𝔰 𝔱 : w943200 n ℂ} (k : w322339 L 𝔰) {e : Fin n → w427199 n ℂ} (o : CompleteOrthogonalIdempotents e) (t1 : 𝔱 ≤ 𝔰)
    (t2 : ∀ x ∈ 𝔰, w697109 L x 𝔱 → x ∈ 𝔱) (w823203 : ∀ s ∈ 𝔱, ad L ℂ s ∈ Submodule.span ℂ (Set.range e))
    (X : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x1 : ∀ x ∈ 𝔰, ∀ y ∈ 𝔰, X (ad L ℂ x *ᵥ y) = X x * X y - X y * X x)
    (w838305 : ∀ (τ : ℂ ≃+* ℂ) x, (X x).map τ = X (τ ∘ x)) (φ : ℂ ≃+* ℂ) (p1 : ∀ x ∈ 𝔰, φ ∘ x ∈ 𝔰 ∧ φ.symm ∘ x ∈ 𝔰)
    (p2 : ∀ χ, (e χ).map φ = e χ) {A : Matrix ι ι ℂ} (a1 : A ∈ Algebra.adjoin ℂ (X '' 𝔰)) (a2 : ∀ x ∈ 𝔰, A * X x = X x * A)
    (a3 : A.map φ.symm = A) {a : ℂ} (h : a ∈ spectrum ℂ A) : φ a = a := by
  have w := w567578 k
  have := w.w825663
  have ex : ∀ x y : w295602 n ℂ, (∀ χ, e χ *ᵥ x = e χ *ᵥ y) → x = y := fun x y u => by
    rw [← one_mulVec x, ← one_mulVec y, ← o.complete, sum_mulVec, sum_mulVec]; exact Finset.sum_congr rfl fun χ _ => u χ
  choose! c dg using show ∀ s ∈ 𝔱, ∃ c : Fin n → ℂ, ∀ χ x, e χ *ᵥ ad L ℂ s *ᵥ x = c χ • e χ *ᵥ x from fun s m =>
    ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (w823203 s m)).imp fun c u χ x => by
      rw [mulVec_mulVec, ← u, ← smul_mulVec, Finset.mul_sum]
      simp [o.mul_eq]
  have w085426 : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, ad L ℂ s *ᵥ t = 0 := fun s m t m' => w.2 _ (w.1 s (t1 m) t (t1 m')) fun y _ => by
    generalize ad L ℂ (ad L ℂ s *ᵥ t) *ᵥ y = z
    rw [w343292, sub_mulVec, sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ex _ _ fun χ => by rw [dg s m, dg t m', dg t m', dg s m, smul_comm]
  have a' : ∀ t ∈ 𝔱, ∀ y, ad L ℂ t *ᵥ ad L ℂ t *ᵥ y = 0 → ad L ℂ y *ᵥ t = 0 := fun t m y u => by
    rw [w605519, neg_eq_zero]
    refine ex _ _ fun χ => ?_
    have := congrArg (e χ *ᵥ ·) u
    simp only [dg t m, mulVec_zero, smul_eq_zero] at this ⊢
    tauto
  have w816711 : ∀ t ∈ 𝔱, ∀ (d : ℂ) x, ad L ℂ t *ᵥ x = d • x → ad L ℂ t *ᵥ (φ ∘ x) = d • (φ ∘ x) := fun t m d x u => ex _ _ fun χ => by
    have := congrArg (e χ *ᵥ ·) u
    simp only [dg t m, mulVec_smul] at this ⊢
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at this ⊢
    exact this.imp_right fun z => (congrArg (· *ᵥ _) (p2 χ)).symm.trans ((w101144 φ.toRingHom _ _).symm.trans
      (funext fun i => (congrArg φ (congrFun z i)).trans (map_zero φ)))
  let H := (w582664 (L := L) (V := 𝔱) fun s m t m' => Set.mem_of_eq_of_mem (w085426 s m t m') 𝔱.zero_mem).comap (w582664 w.1).incl
  have : H.IsCartanSubalgebra := w506135 (fun x m y m' => Subtype.ext (w085426 _ m _ m')) fun y u => t2 _ y.2 fun t m =>
    a' t m _ (congrArg Subtype.val (u ⟨t, t1 m⟩ m))
  obtain ⟨κ, _, ⟨b⟩⟩ := v072991 H
  let ρ : w582664 w.1 →ₗ⁅ℂ⁆ Module.End ℂ (ι → ℂ) :=
    toLinAlgEquiv'.toAlgHom.toLieHom.comp ⟨X ∘ₗ 𝔰.subtype, fun {x y} => x1 _ x.2 _ y.2⟩
  let _ := LieRingModule.compLieHom (ι → ℂ) ρ
  have := LieModule.compLieHom (ι → ℂ) ρ
  refine (φ.symm_apply_eq.1 (v062926 b (A := toLinAlgEquiv' A) (fun P => show ∀ v ∈ P, A *ᵥ v ∈ P from ?_)
    (fun x v => show A *ᵥ X x.1 *ᵥ v = X x.1 *ᵥ A *ᵥ v by rw [mulVec_mulVec, mulVec_mulVec, a2 _ x.2])
    (fun t u => Subtype.ext (w.2 _ t.2 fun y m => congrArg Subtype.val (u ⁅t, ⟨y, m⟩⁆))) φ.symm.toRingHom
    (.mk' (fun x => ⟨φ ∘ x.1, (p1 _ x.2).1⟩) fun x y => Subtype.ext (funext fun i => map_add φ _ _))
    (.mk' (φ.symm ∘ ·) fun x y => funext fun i => map_add φ.symm _ _)
    (fun x => ⟨⟨_, (p1 _ x.2).2⟩, Subtype.ext (funext fun i => φ.apply_symm_apply _)⟩)
    (fun c x => ⟨φ c, Subtype.ext (funext fun i => map_mul φ _ _)⟩) (fun x y => Subtype.ext (w638486 φ _ _))
    (fun t m d x u => Subtype.ext (w816711 _ m d _ (congrArg Subtype.val u))) φ.symm.injective.comp_left
    (fun c v => funext fun i => map_mul φ.symm _ _) (fun x v => ((w101144 φ.symm.toRingHom (X (φ ∘ x.1)) v).trans
      (congrArg (· *ᵥ _) ((w838305 φ.symm _).trans (congrArg X (funext fun i => φ.symm_apply_apply _))))).symm)
    (fun v => ((w101144 φ.symm.toRingHom A v).trans (congrArg (· *ᵥ _) a3)).symm)
    (Module.End.hasEigenvalue_iff_mem_spectrum.2 ((AlgEquiv.spectrum_eq (toLinAlgEquiv' (R := ℂ)) A).ge h)))).symm
  clear a2 a3 h
  induction a1 using Algebra.adjoin_induction with
  | mem B m => obtain ⟨x, m, rfl⟩ := m; exact fun v u => P.lie_mem (x := ⟨x, m⟩) u
  | algebraMap r => exact fun v u => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact P.smul_mem r u
  | add B C _ _ p q => exact fun v u => add_mulVec B C v ▸ add_mem (p v u) (q v u)
  | mul B C _ _ p q => exact fun v u => mulVec_mulVec v B C ▸ p _ (q v u)

theorem w658416 {J R : Matrix ι ι ℂ} {c : ℂ} (j : J * J = -1) (c0 : c ≠ 0) (h : J * R - R * J = c • R) : R ^ 2 = 0 := by
  have e : c • (J * R + R * J) = J * J * R - R * (J * J) := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]; noncomm_ring
  rw [j, neg_one_mul, mul_neg_one, sub_self, smul_eq_zero_iff_right c0] at e
  have : (c + c) • (R * R) = (J * R + R * J) * R - R * (J * R + R * J) := by
    rw [add_smul]
    nth_rw 1 [← mul_smul_comm]
    rw [← smul_mul_assoc, ← h]; noncomm_ring
  rwa [e, zero_mul, mul_zero, sub_zero, smul_eq_zero_iff_right (mt add_self_eq_zero.1 c0), ← pow_two] at this

variable (ρ : w295602 n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
omit [Fintype ι] [DecidableEq ι] in
theorem w749292 (τ : ℂ ≃+* ℂ) (x : w295602 n ℂ) : (w541791 ρ ℂ x).map τ = w541791 ρ ℂ (τ ∘ x) := by
  ext a b; simp [w541791, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w311613 (x : w295602 n ℚ) : w541791 ρ ℂ (v337716 (w729349 x)) = (Algebra.ofId ℚ ℂ).mapMatrix (ρ x) := by rw [w572096, w356792]; rfl
theorem w496653 {V : w508236 n} (h : ∀ x ∈ V, ∀ y ∈ V, ρ (ad L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) : ∀ x ∈ v015092 V, ∀ y ∈ v015092 V,
    w541791 ρ ℂ (ad L ℂ x *ᵥ y) = w541791 ρ ℂ x * w541791 ρ ℂ y - w541791 ρ ℂ y * w541791 ρ ℂ x := fun x a y b => by
  induction a, b using Submodule.span_induction₂ with
  | mem_mem _ _ a b =>
    obtain ⟨x, a, rfl⟩ := a
    obtain ⟨y, b, rfl⟩ := b
    rw [← Lie.w059037, ← w807479, w412362, w311613, w311613, w311613, h x a y b, map_sub, map_mul, map_mul]
  | zero_left => simp [w611040]
  | zero_right => simp
  | add_left _ _ _ _ _ _ p q => rw [w512220, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | add_right _ _ _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
  | smul_left _ _ _ _ _ p => rw [w758509, smul_mulVec, map_smul, map_smul, p, smul_sub, smul_mul_assoc, mul_smul_comm]
  | smul_right _ _ _ _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, smul_mul_assoc, mul_smul_comm]

variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n}
theorem w732350 (t : D.v970510 U y) : Disjoint (D.w481399 U) U := Submodule.disjoint_def.2 fun z a b => by
  have := t.2 (U ⊓ (⊥ : w508236 1).comap (of fun _ => z ᵥ* w825663 D.L ℚ).mulVecLin) (fun x p x' p' => ⟨t.1.2.1 x p.1 x' p'.1,
    funext fun _ => (dotProduct_mulVec z (w825663 D.L ℚ) (ad D.L ℚ x *ᵥ x')).symm.trans (neg_eq_zero (a := (_ : ℚ)).1 (by
      rw [← w519622, w860166.1 a x p.1, zero_dotProduct]))⟩) fun p m => by
    rw [w442435]
    refine ⟨m.1, w034229.2 (Set.mem_of_eq_of_mem (funext fun _ => ?_) (zero_mem _))⟩
    have : w729349 z ⬝ᵥ w825663 D.L ℝ *ᵥ p = 0 := by
      rw [← neg_neg p, ← w769347 t.1.1 m.2, ← w605519, ← neg_eq_zero, ← w519622,
        w796401.1 (w663332 a) _ (w922871 t.1.2.2 p m.1), zero_dotProduct]
    rw [dotProduct_mulVec] at this
    simpa [w343542, w729349, mulVec, vecMul, dotProduct, w825663] using this
  exact funext fun j => Rat.cast_eq_zero.1 (congrFun (w585499 t.1 _ (w663332 b) (w630102 fun x m =>
    (dotProduct_mulVec _ _ _).trans (congrFun (this m).2 0))) j)

theorem w648953 (h : y ∈ D.X) {x : w295602 D.n ℂ} (p : D.v132842 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.w046811 y *ᵥ x = s • x := by
  have a : D.w046811 y * D.w046811 y ^ 2 = -D.w046811 y := by
    have := congrArg ofRealHom.mapMatrix (connectedComponentIn_subset _ _ h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', w063846.w046811, w108612]; exact this
  have b : D.w046811 y * D.v132842 y = I • D.v132842 y ∧ D.w046811 y * D.pm y = -I • D.pm y := by
    simp only [w063846.v132842, w063846.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, a, ← pow_two]
    constructor <;> match_scalars <;> first | ring1 | linear_combination I_mul_I / 2
  rcases p with p | p
  · exact ⟨I, I_ne_zero, by rw [← p, mulVec_mulVec, b.1, smul_mulVec]⟩
  · exact ⟨-I, neg_ne_zero.2 I_ne_zero, by rw [← p, mulVec_mulVec, b.2, smul_mulVec]⟩

theorem v728589 {g : ℕ} {ρ ρ' : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ} {τ} (r : Real D U ρ y τ) (e : ∀ x ∈ U, ρ' x = ρ x) {x} (m : x ∈ v015092 U)
    (p : D.v132842 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : w541791 ρ' ℂ x ^ 2 = 0 := by
  obtain ⟨s, s0, u⟩ := w648953 r.1.1.1 p
  obtain ⟨f, f1, f2⟩ := r.2.2.2.2
  have w207706 : ∀ z ∈ w398963 U, w541791 ρ' ℂ (v337716 z) = ofRealAm.mapMatrix (f z) := fun z a => (w509512 _ z).trans (congrArg (·.map ofReal)
    ((w934931 (W := LinearMap.eqLocus (w541791 ρ' ℝ) f)).2 (fun w b => (w691505 _ w).trans (e w b ▸ (f1 w).symm)) a))
  let J := ofRealAm.mapMatrix (w810138.w040329 τ)
  refine w658416 (J := J) (by rw [← map_mul, ((w810138.w550940 g).1 τ r.2.1).1, map_neg, map_one]) (mul_ne_zero two_ne_zero s0) ?_
  rw [mul_smul, ← map_smul, ← u]
  refine w121806 (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J) ∘ₗ w541791 ρ' ℂ)
    ((2 : ℂ) • w541791 ρ' ℂ ∘ₗ (D.w046811 y).mulVecLin)) (fun w b => ?_) m
  change J * _ - _ * J = (2 : ℂ) • w541791 ρ' ℂ (Lie.w059037 D.L ℂ _ _)
  rw [← w807479, w207706 _ (w663332 b), w207706 _ (r.1.1.2.2 w b), ← map_mul, ← map_mul, ← map_sub, f2 _ (w663332 b), two_smul, two_smul,
    map_add]

theorem w006465 {C : D.v410370} {k} {l : ℕ} [Fact l.Prime] {P : v921748 l} {φ : ℂ ≃+* ℂ} (h : ∀ x, φ (P.j x) = P.j x) {x}
    (m : x ∈ w833695 C k y P) : φ ∘ x ∈ w833695 C k y P := by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 m.2
  refine ⟨w125576 φ m.1, Submodule.mem_sup.2 ⟨φ ∘ a, ?_, _, w125576 φ q, funext fun i => (map_add φ _ _).symm⟩⟩
  clear m
  induction p using Submodule.span_induction with
  | mem z u =>
    obtain ⟨u, g, x, p, q, r, rfl⟩ := u
    exact Submodule.subset_span ⟨u, g, x, p, q, r, funext fun i => h _⟩
  | zero => exact Set.mem_of_eq_of_mem (funext fun i => map_zero φ) (zero_mem (v750528 C k y P))
  | add _ _ _ _ p q => exact Set.mem_of_eq_of_mem (funext fun i => map_add φ _ _) (add_mem p q)
  | smul c _ _ p => exact Set.mem_of_eq_of_mem (funext fun i => map_mul φ _ _) (Submodule.smul_mem _ (φ c) p)

theorem w072276 (S : w911996) : w232696 S := fun _ pl ge tr D U₀ sl => by
  obtain ⟨c, hc⟩ := tr D U₀ sl
  refine ⟨c, fun y hy k η i ho U 𝔢 g ρ τ d r => ?_⟩
  obtain ⟨p, b, T, pp, -, w277002, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos w277002, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, w823203⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨w456038, -, -, w475049⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (w732350 d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := w496653 (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [w512220, add_mulVec, mulVec_add, mulVec_add, w860166.1 (d.2.2.2.1 p') b q, w605519 a b', w860166.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : w833695 (S.C D) k y P ≤ v015092 (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : v015092 U ≤ v015092 (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine w670872 v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => v537254 w456038 e1 t1 t2
      (fun s m => w823203 s (Submodule.mem_sup_left m)) (w541791 ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (w749292 ρ') φ
      (fun x m => ⟨w006465 f1 m, w006465 (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (w541791 ρ' ℂ '' w833695 (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (w475049 _ (R.toLinearMap ∘ₗ w541791 ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (w541791 ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← w749292, ← RingEquiv.mapMatrix_apply, ← map_pow, v728589 r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (w541791 ρ' ℂ (v337716 (w729349 x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, w311613] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (w541791 ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show w541791 ρ' ℂ w = 0 from w121806 (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, w311613, r1 x m, map_zero]) q', add_zero]
  · refine w121806 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ w541791 ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ w541791 ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * w541791 ρ' ℂ _ = w541791 ρ' ℂ _ * _ from ?_) (sl p)
    rw [w311613, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]

end w581521.w260135.w036667
