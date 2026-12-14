import P.M11232
import P.M26259
set_option autoImplicit false
set_option linter.deprecated false

open IntermediateField Set w803620 w740347.w196953.J
namespace w675311.K.w284696
variable {k E K σ : Type} [Field k] [Field E] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}
theorem w293545 {D : σ → Derivation k K K} {u : σ → K} (s : σ → K) (h : ∀ a b, ∃ t ∈ O, D a (u b) = s b * t) : O.valuation (w707046 D u) ≤ O.valuation (∏ b, s b) := by
  choose t m e using h
  rw [w707046, show (Matrix.of fun a b => D a (u b)) = Matrix.of fun a b => s b * Matrix.of t a b from Matrix.ext e, Matrix.det_mul_row, map_mul]
  refine mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ?_)
  rw [Matrix.det_apply']
  exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => m _ _)
theorem den (A : Subalgebra k K) [IsFractionRing A K] (fg : A.FG) (D : σ → Derivation k K K) : ∃ c ≠ (0 : K), ∀ i, ∀ a ∈ A, (c • D i) a ∈ A := by
  obtain ⟨S, hS⟩ := fg
  obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun q : σ × S => D q.1 q.2
  refine ⟨(c : A), fun z => nonZeroDivisors.ne_zero c.2 (Subtype.ext z), fun i a m => ?_⟩
  rw [← hS] at m
  induction m using Algebra.adjoin_induction with
  | mem a m =>
    obtain ⟨b, e⟩ := h (i, ⟨a, m⟩)
    exact (show (b : K) = (((c : A) : K) • D i) a from e) ▸ b.2
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [Derivation.leibniz]; exact add_mem (mul_mem (hS ▸ u) q) (mul_mem (hS ▸ v) p)
theorem w553883 [CharZero k] (w269440 : w999701) {z : σ → K} {D : σ → Derivation k K K} (w357546 : w387038 z D) (w726233 : w927134 k O) {c : K} (c0 : c ≠ 0)
    (h : ∀ i, ∀ a ∈ O, (c • D i) a ∈ O) : ∃ (u : σ → K) (i : σ), w220459 k O u i ∧ w369767 O (u i) := by
  refine (w269440 k K w357546.fg σ z D w357546 O w726233).resolve_left fun a => ?_
  have := w726233.1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨u, m, l⟩ := a ((∏ _b : σ, c⁻¹) * (π : K)⁻¹)
  rw [one_mul, pow_one, map_mul] at l
  have l' := l.trans (w293545 (fun _ => c⁻¹) fun a b => ⟨_, h a _ (m b), (inv_mul_cancel_left₀ c0 _).symm⟩)
  rw [mul_le_iff_le_one_right (zero_lt_iff.2 ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun _ _ => inv_ne_zero c0))), O.valuation_le_one_iff] at l'
  exact ir.not_isUnit (IsUnit.of_mul_eq_one (⟨_, l'⟩ : O) (Subtype.ext (mul_inv_cancel₀ fun z => ir.ne_zero (Subtype.ext z))))
theorem drop {δ : Derivation k K K} (h : ∀ a ∈ O, δ a ∈ O) {π a : K} (m : π ∈ O) {e : ℕ} (l : O.valuation a ≤ O.valuation π ^ (e + 1)) :
    ∃ t ∈ O, δ a = π ^ e * t := by
  obtain ⟨ε, rfl⟩ := (O.valuation_le_iff a (π ^ (e + 1))).1 (by rwa [map_pow])
  refine ⟨(e + 1 : ℕ) * ε * δ π + π * δ ε, add_mem (mul_mem (mul_mem (natCast_mem O _) ε.2) (h _ m)) (mul_mem m (h _ ε.2)), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  ring
theorem up (φ : E →+* K) {a b : E} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨t, rfl⟩ := ((O.comap φ).valuation_le_iff a b).1 h
  exact (O.valuation_le_iff _ _).2 ⟨⟨φ t, t.2⟩, (map_mul φ _ _).symm⟩
theorem v952775 {μ e M : ℕ} (p : 0 < μ) (l : μ ≤ e + 1) : (e + 1) * (M - M ⌈/⌉ μ) ≤ e * M := by
  have h : M ≤ μ * (M ⌈/⌉ μ) := le_smul_ceilDiv p
  have := Nat.mul_le_mul_right (M ⌈/⌉ μ) l
  rw [Nat.mul_sub, Nat.succ_mul e M]
  omega
theorem v537254 (o : w914356) (fin : ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] [IsNoetherianRing R] [IsFractionRing R K] (g : R), g ≠ 0 →
    {O : ValuationSubring K | (IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : R, O.valuation (algebraMap R K v) = 1 ∧
      z * algebraMap R K v = algebraMap R K u) ∧ O.valuation (algebraMap R K g) ≠ 1}.Finite) : w115538 := by
  intro k E K _ _ _ _ _ _ _ _ fg p r _ tr q τ D y A _ w357546 w427552
  have w379032 := o.w580401 k K A w427552
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 w427552
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (integralClosure A K) := IsNoetherianRing.of_finite A _
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  obtain ⟨w, hw⟩ : ∃ w : Fin r → K, IsTranscendenceBasis E w := by
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' E K
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hx.cardinalMk_eq_trdeg.trans tr)
    exact ⟨_, (isTranscendenceBasis_equiv e.symm).2 hx⟩
  obtain ⟨L, hL⟩ : ∃ L : ValuationSubring K → Prop, ∀ O, L O ↔ IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : integralClosure A K,
    O.valuation (algebraMap _ K v) = 1 ∧ z * algebraMap _ K v = algebraMap _ K u := ⟨_, fun _ => Iff.rfl⟩
  have w374330 : ∀ O, L O → ∀ δ : Derivation k K K, (∀ a ∈ A, δ a ∈ A) → ∀ a ∈ O, δ a ∈ O := fun O l δ h =>
    (w653546.v807956 A δ (o.w980631 k K A w427552 δ h) O ((hL O).1 l).2).2
  have w726233 : ∀ O, L O → w927134 k O := fun O l => ⟨((hL O).1 l).1, (w653546.v807956 A 0 (fun _ _ => isIntegral_zero) O ((hL O).1 l).2).1⟩
  have w269440 : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (_ : σ ≃ Fin r ⊕ Fin p) O, L O → ∃ (u : σ → K) (i : σ), w220459 k O u i ∧ w369767 O (u i) := fun σ _ _ e O l => by
    obtain ⟨D', f, -⟩ := (o.w676138 k K fg σ _ ((isTranscendenceBasis_equiv e).2 (w357546.tb.sumElim_comp hw))).1
    obtain ⟨c, c0, h⟩ := den A w427552 D'
    exact w553883 o.w824676 f (w726233 O l) c0 fun i => w374330 O l _ (h i)
  refine ⟨{O | L O ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O}, ?_, fun O m => ⟨fun a h => (((hL O).1 m.1).2 a).2 ⟨algebraMap A _ ⟨a, h⟩, 1, by simp, mul_one _⟩,
    ⟨_, (w269440 _ finSumFinEquiv.symm O m.1).imp fun _ => Exists.imp fun _ h => h.1⟩, m.2⟩, fun μ M g δ w557745 w517237 w656176 hδ => ?_⟩
  · choose s hs using fun i => IsLocalization.surj (nonZeroDivisors (integralClosure A K)) (algebraMap E K (y i))
    refine (finite_iUnion fun i => fin _ K _ (nonZeroDivisors.ne_zero (s i).2.2)).subset fun O m => ?_
    obtain ⟨i, n⟩ := not_forall.1 m.2
    exact mem_iUnion.2 ⟨i, (hL O).1 m.1, fun v => n ((((hL O).1 m.1).2 _).2 ⟨_, _, v, hs i⟩)⟩
  refine w653546.w499379 A w427552 w379032 _ fun _ _ _ => o.w044104 (integralClosure A K) K _ fun O d h => (O.valuation_le_one_iff _).1 ?_
  have l := (hL O).2 ⟨d, h⟩
  have w506623 := fun i => w374330 O l _ (hδ i)
  obtain ⟨u, i, du, un⟩ := w269440 _ (Equiv.sumComm _ _) O l
  rw [map_mul, map_pow]
  rcases o.w410916 k E K fg (Fin p) (Fin r) τ u O i w357546.tb du with v | ⟨u₀, -, i₀, -, d₀, n₀, -⟩
  · exact mul_le_one' ((O.valuation_le_one_iff _).2 (v g)) (pow_le_one' ((w293545 (fun _ => 1) fun a b => ⟨_, w506623 a _ (v _), (one_mul _).symm⟩).trans_eq (by simp)) M)
  obtain ⟨r₀, m₀, -⟩ := o.w102785 k E w357546.fg _ _ u₀ i₀ d₀
  have a := ((o.w840570 k E w357546.fg _ τ D w357546 _ r₀).2.1 u₀ i₀ M _ 1 d₀ n₀).1 (w656176 _ r₀ _ n₀)
  rw [one_mul, ← map_pow] at a
  replace a := up _ a
  have : Algebra.IsAlgebraic (adjoin k (range τ)) E := w357546.tb.isAlgebraic_field
  have ch : w707046 δ (algebraMap E K ∘ u₀) = w707046 δ (algebraMap E K ∘ τ) * algebraMap E K (w707046 D u₀) := w375084 w357546.dual (IsScalarTower.toAlgHom k E K) δ u₀
  obtain ⟨s, s1, s2⟩ : ∃ s : K, (∀ a, ∃ t ∈ O, δ a (algebraMap E K (u₀ i₀)) = s * t) ∧
      O.valuation s ^ M ≤ O.valuation (algebraMap E K (u₀ i₀)) ^ (M - M ⌈/⌉ μ (O.comap (algebraMap E K))) := by
    by_cases b : ∀ i, algebraMap E K (y i) ∈ O
    · exact ⟨1, fun a => ⟨_, w506623 a _ (m₀ i₀), (one_mul _).symm⟩, by simp [w557745.2.1 (O.comap (algebraMap E K)) b]⟩
    obtain ⟨e, e1, e2, w694113⟩ := w517237 O ⟨l, b⟩
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    refine ⟨u i ^ e, fun a => drop (w506623 a) ((O.valuation_le_one_iff _).1 un.2.1.le) (e1 _ _ n₀ un).le, ?_⟩
    rw [e1 _ _ n₀ un, map_pow, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right_of_le_one' un.2.1.le (v952775 e2 w694113)
  have b := w293545 (O := O) (D := δ) (u := algebraMap E K ∘ u₀) (fun b => if b = i₀ then s else 1) fun a b => by
    split_ifs with e
    exacts [e ▸ s1 a, ⟨_, w506623 a _ (m₀ b), (one_mul _).symm⟩]
  rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ _), ch, map_mul] at b
  simp only [map_mul, map_pow] at a
  have c := (pow_le_pow_left' b M).trans s2
  rw [mul_pow] at c
  refine (mul_le_iff_le_one_left (zero_lt_iff.2 (pow_ne_zero (M - M ⌈/⌉ μ (O.comap (algebraMap E K))) ((map_ne_zero O.valuation).2
    ((map_ne_zero (algebraMap E K)).2 n₀.1))))).1 (le_trans ?_ c)
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_right a _
end w675311.K.w284696
