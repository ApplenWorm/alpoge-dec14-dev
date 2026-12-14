import Mathlib
import P.M82902

set_option autoImplicit false
noncomputable section
namespace w581521.v169275
open MvPolynomial w581521.w397618 w581521.w397618.w534253

theorem w873816 (p N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (N : ℂ) = 1 := by
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : (a : ℂ) * p + b * N = 1 := by exact_mod_cast hab
  have hint : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  refine le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V N)) (not_lt.1 fun hlt => ?_)
  have h1 : V.valuation ((a : ℂ) * p) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hV
  have h2 : V.valuation ((b : ℂ) * N) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) hlt
  have h3 := Valuation.map_add_lt _ h1 h2
  rw [hab', map_one] at h3
  exact lt_irrefl _ h3

theorem w484387 (β : ℂ) (hβ : β ∈ algebraicClosure ℚ ℂ) : ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → β ∈ V := by
  have h1 : IsAlgebraic ℚ β := mem_algebraicClosure_iff.1 hβ
  have h2 : IsAlgebraic ℤ β := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h1
  obtain ⟨y, hy0, hy⟩ := h2.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp w237598 V hV => ?_⟩
  have hy' : IsIntegral ℤ ((y : ℂ) * β) := by rwa [Algebra.smul_def, eq_intCast] at hy
  have hyV : (y : ℂ) * β ∈ V := by
    have hi : IsIntegral V ((y : ℂ) * β) := hy'.tower_top
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    rw [← hb]; exact b.2
  have w107972 : V.valuation (y : ℂ) = 1 := by
    have h := w873816 p y.natAbs hp w237598 V hV
    rcases Int.natAbs_eq y with e | e
    · rw [e, Int.cast_natCast]; exact h
    · rw [e, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  rw [← V.valuation_le_one_iff]
  have h3 : V.valuation ((y : ℂ) * β) ≤ 1 := (V.valuation_le_one_iff _).2 hyV
  rwa [map_mul, w107972, one_mul] at h3

theorem w431739 {ι : Type} [Fintype ι] (β : ι → ℂ) (hβ : ∀ i, β i ∈ algebraicClosure ℚ ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 →
      ∀ i, β i ∈ V := by
  choose N hN h using fun i => w484387 (β i) (hβ i)
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp w237598 V hV i =>
    h i p hp (fun hd => w237598 (dvd_trans hd (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem w085158 (V : ValuationSubring ℂ) (β : ℂ) (h0 : β ≠ 0) (h1 : β ∈ V) (h2 : β⁻¹ ∈ V) :
    V.valuation β = 1 := by
  have hle : V.valuation β ≤ 1 := (V.valuation_le_one_iff β).2 h1
  have hle' : V.valuation β⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 h2
  have hm : V.valuation β * V.valuation β⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h3 : V.valuation β * V.valuation β⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hle') hlt
  exact absurd hm (ne_of_lt h3)

variable {T : w534253}

theorem w317748 {a b : ℕ} {f g : T.R} (hf : T.v593690 a f) (hg : T.v593690 b g) : T.v593690 (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem w526173 {a : ℕ} {f g : T.R} (hf : T.v593690 a f) (hg : T.v593690 a g) : T.v593690 a (f + g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ a * T.ev x g := hg s x
  show T.ev (s • x) (f + g) = s.1 ^ a * T.ev x (f + g)
  rw [map_add, map_add, h1, h2]; ring

theorem w575720 (a : ℕ) : T.v593690 a (0 : T.R) := by
  intro s x
  show T.ev (s • x) 0 = s.1 ^ a * T.ev x 0
  simp

theorem w575740 (c : w340002) : T.v593690 0 (algebraMap w340002 T.R c) := by
  intro s x
  show T.ev (s • x) (algebraMap w340002 T.R c) = s.1 ^ 0 * T.ev x (algebraMap w340002 T.R c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem w139483 : T.v593690 0 (1 : T.R) := by
  intro s x
  show T.ev (s • x) 1 = s.1 ^ 0 * T.ev x 1
  simp

theorem w712535 {a : ℕ} {f : T.R} (hf : T.v593690 a f) (n : ℕ) : T.v593690 (a * n) (f ^ n) := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero]; exact w139483
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact w317748 ih hf

theorem w913725 {ι : Type} (s : Finset ι) (F : ι → T.R) (a : ℕ) (h : ∀ i ∈ s, T.v593690 a (F i)) :
    T.v593690 a (∑ i ∈ s, F i) :=
  Finset.sum_induction F (T.v593690 a) (fun _ _ => w526173) (w575720 a) h

theorem w651370 (m : T.w558391) (s : Finset m.κ) (e : m.κ → ℕ) :
    T.v593690 (∑ i ∈ s, e i) (∏ i ∈ s, m.z i ^ e i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty]; exact w139483
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := w712535 (m.w617143 i) (e i)
    rw [one_mul] at h
    exact w317748 h ih

theorem w627225 (m : T.w558391) (μ : m.κ →₀ ℕ) : T.v593690 μ.degree (μ.prod fun i k => m.z i ^ k) := by
  rw [Finsupp.degree_apply]
  exact w651370 m μ.support μ

theorem w535049 (m : T.w558391) (P : MvPolynomial m.κ w340002) (n : ℕ) :
    T.v593690 n (aeval m.z (homogeneousComponent n P)) := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine w913725 _ _ n fun μ hμ => ?_
  rw [aeval_monomial]
  have hd : μ.degree = n := (Finset.mem_filter.1 hμ).2
  have h := w317748 (w575740 (T := T) (P.coeff μ)) (w627225 m μ)
  rwa [zero_add, hd] at h

theorem w971304 (T : w534253) (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn w340002 id ({f} : Set T.R) := (linearIndepOn_singleton_iff w340002).2 hf
  have h2 := (T.ind _ h1).ne_zero (Set.mem_singleton f)
  exact h2 (funext h)

theorem w195925 (m : T.w558391) (d : ℕ) (P : MvPolynomial m.κ w340002) (h : T.v593690 d (aeval m.z P)) :
    aeval m.z P = aeval m.z (homogeneousComponent d P) := by
  rw [← sub_eq_zero]
  apply w971304 T
  intro x
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ j, c j = T.ev x (aeval m.z (homogeneousComponent j P)) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∀ y, T.ev y (aeval m.z P) = ∑ j ∈ Finset.range (P.totalDegree + 1),
      T.ev y (aeval m.z (homogeneousComponent j P)) := by
    intro y
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum]
  have w724196 : (∑ j ∈ Finset.range (P.totalDegree + 1), Polynomial.C (c j) * Polynomial.X ^ j) =
      Polynomial.C (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * Polynomial.X ^ d := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    have hs0 : s ≠ 0 := hs
    have e1 : T.ev (Units.mk0 s hs0 • x) (aeval m.z P) = s ^ d * T.ev x (aeval m.z P) :=
      h (Units.mk0 s hs0) x
    have e2 : ∀ j, T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) = s ^ j * c j := by
      intro j; rw [hc j]; exact w535049 m P j (Units.mk0 s hs0) x
    have key : ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j =
        (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
      calc ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j
          = ∑ j ∈ Finset.range (P.totalDegree + 1),
              T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [e2 j]; ring
        _ = T.ev (Units.mk0 s hs0 • x) (aeval m.z P) := (hsum _).symm
        _ = s ^ d * T.ev x (aeval m.z P) := e1
        _ = (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
            rw [hsum x, mul_comm]
            exact congrArg (· * s ^ d) (Finset.sum_congr rfl fun j _ => (hc j).symm)
    show Polynomial.eval s _ = Polynomial.eval s _
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using key
  have w639332 : ∀ j ∈ Finset.range (P.totalDegree + 1), j ≠ d → c j = 0 := by
    intro j hj w080892
    have h2 := congrArg (fun p => Polynomial.coeff p j) w724196
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h2
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb)) (fun h' => absurd hj h'), if_pos rfl,
      if_neg w080892] at h2
    exact h2
  rw [map_sub, hsum x, Finset.sum_eq_single d, sub_self]
  · intro b hb w700477; rw [← hc b]; exact w639332 b hb w700477
  · intro hd'
    rw [homogeneousComponent_eq_zero, map_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at hd'
    omega

def w369490 (m : T.w558391) (d : ℕ) : Finset T.R := by
  classical exact (Finset.finsuppAntidiag Finset.univ d).image fun μ => μ.prod fun i k => m.z i ^ k

def w109752 (m : T.w558391) (d : ℕ) : Submodule w340002 T.R := Submodule.span w340002 (w369490 m d : Set T.R)

instance w948031 (m : T.w558391) (d : ℕ) : FiniteDimensional w340002 (w109752 m d) := by
  unfold w109752; infer_instance

theorem w475974 (m : T.w558391) (d : ℕ) (P : MvPolynomial m.κ w340002) :
    aeval m.z (homogeneousComponent d P) ∈ w109752 m d := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hd : μ.degree = d := (Finset.mem_filter.1 hμ).2
  unfold w369490
  rw [Finset.coe_image]
  exact Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_finsuppAntidiag.2
    ⟨(Finsupp.degree_eq_sum μ).symm.trans hd, Finset.subset_univ _⟩))

theorem w375564 (m : T.w558391) (d : ℕ) (f : T.R) (hf : f ∈ w109752 m d) :
    f ∈ Algebra.adjoin w340002 (Set.range m.z) ∧ T.v593690 d f := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    simp only [w369490, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_finsuppAntidiag] at hx
    obtain ⟨μ, ⟨hμ, -⟩, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ _
      exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
    · have w795580 : μ.degree = d := (Finsupp.degree_eq_sum μ).trans hμ
      rw [← w795580]; exact w627225 m μ
  | zero => exact ⟨Subalgebra.zero_mem _, w575720 d⟩
  | add x y _ _ hx hy => exact ⟨Subalgebra.add_mem _ hx.1 hy.1, w526173 hx.2 hy.2⟩
  | smul c x _ hx =>
    refine ⟨Subalgebra.smul_mem _ hx.1 c, ?_⟩
    rw [Algebra.smul_def]
    have h := w317748 (w575740 (T := T) c) hx.2
    rwa [zero_add] at h

theorem w180403 (m : T.w558391) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (f : T.R)
    (hf : f ∈ m.A V K) : f ∈ Algebra.adjoin w340002 (Set.range m.z) := by
  have hle : m.A V K ≤ (Algebra.adjoin w340002 (Set.range m.z)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨i, rfl⟩)
    · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hy
      exact Subalgebra.algebraMap_mem _ b
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact hle hf

theorem w282322 (m : T.w558391) (x : T.X) (hx : m.v542217 w340002 x) (f : T.R)
    (hf : f ∈ Algebra.adjoin w340002 (Set.range m.z)) : ∃ c : w340002, (c : ℂ) = T.ev x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨⟨_, hx i⟩, rfl⟩
  | algebraMap r => exact ⟨r, by rw [AlgHom.commutes]; rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 + c2, by rw [map_add, ← h1, ← h2]; rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 * c2, by rw [map_mul, ← h1, ← h2]; rfl⟩

theorem w052439 (m : T.w558391) (x : T.X) (hx : m.v542217 w340002 x) (f : T.R)
    (hf : f ∈ Algebra.adjoin w340002 (Set.range m.z)) : T.ev x f ∈ w340002 := by
  obtain ⟨c, hc⟩ := w282322 m x hx f hf
  rw [← hc]; exact c.2

theorem w408899 (m : T.w558391) (d : ℕ) (f : T.R) (hf : f ∈ Algebra.adjoin w340002 (Set.range m.z))
    (hd : T.v593690 d f) : f ∈ w109752 m d := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hf
  rw [w195925 m d P hd]
  exact w475974 m d P

theorem w063991 (m : T.w558391) (d : ℕ) (V : ValuationSubring ℂ) (g : T.R) (hg : g ∈ w369490 m d) :
    g ∈ m.A V ⊤ := by
  classical
  unfold w369490 at hg
  obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hg
  show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ m.A V ⊤
  exact prod_mem fun i _ => pow_mem (show m.z i ∈ m.A V ⊤ from
    Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))) _

theorem w595174 (m : T.w558391) (V : ValuationSubring ℂ) (G : Finset T.R) (hG : ∀ g ∈ G, g ∈ m.A V ⊤)
    (c : T.R → w340002) (hc : ∀ g ∈ G, V.valuation (c g : ℂ) < 1) (a : m.A V ⊤)
    (ha : a.1 = ∑ g ∈ G, c g • g) : a ∈ m.v657442 V ⊤ := by
  have hk : ∀ g ∈ G, algebraMap w340002 T.R (c g) ∈ m.A V ⊤ := fun g hg =>
    Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨c g, Subring.mem_comap.2 (Subring.mem_inf.2
      ⟨(V.valuation_le_one_iff _).1 (le_of_lt (hc g hg)), by simp⟩), rfl⟩))
  have e : a = ∑ g ∈ G.attach, (⟨algebraMap w340002 T.R (c g), hk g.1 g.2⟩ : m.A V ⊤) * ⟨g.1, hG g.1 g.2⟩ := by
    apply Subtype.ext
    rw [ha, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach G (fun g => c g • g)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.smul_def]; rfl
  rw [e]
  exact Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c g.1, hc g.1 g.2, rfl⟩)

def w755215 (m : T.w558391) (d : ℕ) (y : T.X) : w109752 m d →ₗ[w340002] ℂ :=
  (T.ev y).toLinearMap ∘ₗ (w109752 m d).subtype

def w107114 (m : T.w558391) (d : ℕ) (F : Finset T.X) : Submodule w340002 (w109752 m d) :=
  ⨅ y : F, LinearMap.ker (w755215 m d y.1)

theorem w752799 (m : T.w558391) (d : ℕ) (S : Set T.X)
    (hinj : ∀ f ∈ T.v062926 m.Γ, T.v593690 d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) :
    ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ w107114 m d F = ⊥ := by
  classical
  obtain ⟨K0, ⟨F, w875129, rfl⟩, w159613⟩ := IsArtinian.set_has_minimal
    {K | ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ w107114 m d F = K} ⟨_, ∅, by simp, rfl⟩
  refine ⟨F, w875129, (Submodule.eq_bot_iff _).2 fun u hu => ?_⟩
  have w264725 : ∀ x ∈ S, T.ev x u.1 = 0 := by
    intro x hx
    have hle : w107114 m d (insert x F) ≤ w107114 m d F :=
      le_iInf fun y => iInf_le_of_le ⟨y.1, Finset.mem_insert_of_mem y.2⟩ le_rfl
    have heq : w107114 m d (insert x F) = w107114 m d F := by
      by_contra w713276
      exact w159613 _ ⟨insert x F, by rw [Finset.coe_insert]; exact Set.insert_subset hx w875129, rfl⟩
        (lt_of_le_of_ne hle w713276)
    have hu' : u ∈ w107114 m d (insert x F) := heq ▸ hu
    have h2 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hu' ⟨x, Finset.mem_insert_self x F⟩)
    exact h2
  have w455757 := w375564 m d u.1 u.2
  exact (Submodule.coe_eq_zero).1 (hinj u.1 ((m.full u.1).2 w455757.1) w455757.2 w264725)

theorem w101005 (m : T.w558391) (c : m.κ →₀ ℕ) : m.v454453 c ∈ Algebra.adjoin w340002 (Set.range m.z) := by
  show (∏ i ∈ c.support, m.z i ^ c i) ∈ _
  exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

theorem w659518 : w250404 := by
  classical
  intro T m d S hS hinj
  obtain ⟨F, w875129, hK⟩ := w752799 m d S hinj
  set E : w109752 m d →ₗ[w340002] (F → ℂ) := LinearMap.pi fun y : F => w755215 m d y.1 with hE
  have w441061 : LinearMap.ker E = ⊥ := by rw [hE, LinearMap.ker_pi]; exact hK
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective E w441061
  have w477261 : ∀ j : F, ∃ c : T.R → w340002, ∑ g ∈ w369490 m d, c g • g = ((L (Pi.single j 1) : w109752 m d) : T.R) := by
    intro j
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (L (Pi.single j 1)).2
    exact ⟨c, hc⟩
  choose cf hcf using w477261
  have w167635 : ∀ x : F, ∃ c ∈ m.χ, ∀ i ∈ c.support, T.ev x.1 (m.z i) ≠ 0 := fun x =>
    ((m.w715738 fun i => T.ev x.1 (m.z i)).1 ⟨x.1, rfl⟩).1
  choose w040329 w646430 w027884 using w167635
  have w713276 : ∀ x : F, T.ev x.1 (m.v454453 (w040329 x)) ≠ 0 := by
    intro x
    show T.ev x.1 (∏ i ∈ (w040329 x).support, m.z i ^ (w040329 x) i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (w027884 x i hi)
  have hQ : ∀ x : F, T.ev x.1 (m.v454453 (w040329 x)) ∈ w340002 := fun x =>
    w052439 m x.1 (hS x.1 (w875129 x.2)) _ (w101005 m (w040329 x))
  obtain ⟨w966260, hN1, h1⟩ := w431739 (fun q : F × m.κ => T.ev q.1.1 (m.z q.2)) (fun q => hS q.1.1 (w875129 q.1.2) q.2)
  obtain ⟨N2, hN2, h2⟩ := w431739 (fun x : F => T.ev x.1 (m.v454453 (w040329 x))) hQ
  obtain ⟨w447294, w360284, h3⟩ := w431739 (fun x : F => (T.ev x.1 (m.v454453 (w040329 x)))⁻¹) (fun x => inv_mem (hQ x))
  obtain ⟨w677466, w880662, h4⟩ := w431739 (fun q : F × w369490 m d => ((cf q.1 q.2.1 : w340002) : ℂ)) (fun q => (cf q.1 q.2.1).2)
  refine ⟨↑F, w875129, F.finite_toSet, w966260 * N2 * w447294 * w677466, by positivity, fun p hp w237598 V hV => ?_⟩
  have d1 : ¬ p ∣ w966260 := fun h => w237598 (((h.mul_right N2).mul_right w447294).mul_right w677466)
  have d2 : ¬ p ∣ N2 := fun h => w237598 (((h.mul_left w966260).mul_right w447294).mul_right w677466)
  have d3 : ¬ p ∣ w447294 := fun h => w237598 ((h.mul_left (w966260 * N2)).mul_right w677466)
  have w485701 : ¬ p ∣ w677466 := fun h => w237598 (h.mul_left (w966260 * N2 * w447294))
  have g1 := h1 p hp d1 V hV
  have g2 := h2 p hp d2 V hV
  have w731638 := h3 p hp d3 V hV
  have w969539 := h4 p hp w485701 V hV
  refine ⟨?_, ?_⟩
  · intro a ha w740289
    have hadj := w180403 m V ⊤ a.1 a.2
    have haU : a.1 ∈ w109752 m d := w408899 m d a.1 hadj ha
    have hq : ∀ y : F, ∃ q : w340002, (q : ℂ) = T.ev y.1 a.1 := fun y => w282322 m y.1 (hS y.1 (w875129 y.2)) a.1 hadj
    choose q hq using hq
    have w904687 : E ⟨a.1, haU⟩ = ∑ j : F, q j • Pi.single j (1 : ℂ) := by
      funext k
      have hk : E ⟨a.1, haU⟩ k = T.ev k.1 a.1 := rfl
      rw [hk, ← hq k, Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, mul_one]; rfl
      · intro b _ hb; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hu : (⟨a.1, haU⟩ : w109752 m d) = ∑ j : F, q j • L (Pi.single j 1) := by
      have h := LinearMap.congr_fun hL ⟨a.1, haU⟩
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [← h, w904687, map_sum]
      simp only [map_smul]
    have ha' : a.1 = ∑ g ∈ w369490 m d, (∑ j : F, q j * cf j g) • g := by
      calc a.1 = ((⟨a.1, haU⟩ : w109752 m d) : T.R) := rfl
        _ = ∑ j : F, q j • ((L (Pi.single j 1) : w109752 m d) : T.R) := by
          rw [hu, Submodule.coe_sum]; simp only [Submodule.coe_smul]
        _ = ∑ j : F, q j • ∑ g ∈ w369490 m d, cf j g • g := by simp only [← hcf]
        _ = ∑ g ∈ w369490 m d, (∑ j : F, q j * cf j g) • g := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    refine w595174 m V (w369490 m d) (w063991 m d V) (fun g => ∑ j : F, q j * cf j g) ?_ a ha'
    intro g hg
    push_cast
    refine (V.valuation).map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul]
    have w226671 : V.valuation (q j : ℂ) < 1 := by rw [hq j]; exact w740289 j.1 j.2
    have hcj : V.valuation (cf j g : ℂ) ≤ 1 := (V.valuation_le_one_iff _).2 (w969539 (j, ⟨g, hg⟩))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hcj) w226671
  · intro x hx
    exact ⟨fun i => g1 (⟨x, hx⟩, i), w040329 ⟨x, hx⟩, w646430 ⟨x, hx⟩,
      w085158 V _ (w713276 ⟨x, hx⟩) (g2 ⟨x, hx⟩) (w731638 ⟨x, hx⟩)⟩

end w581521.v169275
