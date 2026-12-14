import P.M93984
import P.M26259
import P.M20665

set_option autoImplicit false
namespace w675311.B
open w983214
theorem w395835 : w639336 → v160468 → v517067 := by
  intro o sec K Ω _ _ _ _ _ _ p τ E fg ind hE σ _ _ A _ z D D' B ι _ s w427552 w953869 w357546 w500368 w121947 w975141
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := v500975 _ E hE
  obtain ⟨φ₀⟩ := w646030 B w953869
  have := (Subalgebra.fg_iff_finiteType A).1 w427552
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  have : Module.Finite A (integralClosure A K) := o.w580401 ℚ K A w427552
  have := IsNoetherianRing.of_finite A (integralClosure A K)
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed (integralClosure A K) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  obtain ⟨T, f, hT⟩ : ∃ T : (B →ₐ[E] E) → Set Ω, (∀ φ, (T φ).Finite) ∧ ∀ φ (O : ValuationSubring Ω), T φ ⊆ O ↔ ∀ a, (φ (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ (s a) : Ω) ∈ O :=
    ⟨fun φ => Set.range (fun a => (φ (s a) : Ω)) ∪ Set.range fun q : ι × σ => D' q.2 (φ (s q.1) : Ω), fun _ => (Set.finite_range _).union (Set.finite_range _), fun φ O => by
      simp only [Set.union_subset_iff, Set.range_subset_iff, Prod.forall, forall_and, SetLike.mem_coe]⟩
  obtain ⟨F, w461042, hF⟩ := w769232 (R := integralClosure A K) (K := K) φ₀ T (f φ₀) (fun q h => o.w044104 _ K q fun O a b => h O ⟨a, b⟩) (fun S => o.w952221 Ω _ S T f) fun O l => by
    have w374330 := fun b => (w653546.v807956 A (D b) (o.w980631 ℚ K A w427552 _ (w500368 b)) _ l.2).2
    refine (o.w824676 ℚ K fg σ z D w357546 _ ⟨l.1, (w653546.v807956 A 0 (fun _ _ => isIntegral_zero) _ l.2).1⟩).imp (fun h a => ?_) fun ⟨u, i, d, _⟩ => ?_
    · obtain ⟨u, h1, h2⟩ := h a
      have j : w740347.w196953.J.w707046 D u ∈ O.comap (algebraMap K Ω) := by
        rw [w740347.w196953.J.w707046, Matrix.det_apply']
        exact sum_mem fun t _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => w374330 (t i) _ (h1 i))
      rw [one_mul, pow_one] at h2
      exact (ValuationSubring.valuation_le_one_iff (O.comap (algebraMap K Ω)) a).1 (h2.trans ((ValuationSubring.valuation_le_one_iff _ _).2 j))
    · obtain ⟨φ, h⟩ := sec K Ω p τ E fg ind hE σ O u i B ι s w953869 d fun a => by
        obtain ⟨x, m, e⟩ := w975141 a
        rw [← e]
        exact ⟨l.v121055 (algebraMap A _ ⟨x, m⟩), x, rfl⟩
      refine ⟨φ, (hT φ O).2 fun a => ⟨(h a).1, fun b => (h a).2 _ ?_⟩⟩
      rintro _ ⟨x, rfl⟩ m
      rw [w121947]
      exact w374330 b x m
  obtain ⟨q, φ, -, rfl⟩ := w461042.fin_param
  refine ⟨q, φ, fun c h O u => v509008 (R := integralClosure A K) O (fun r => v509008 (R := A) (O.comap (algebraMap K Ω)) (fun a => u ⟨a, a.2, rfl⟩) r.2) (hF c ?_)⟩
  rintro V _ ⟨j, rfl⟩ a b
  exact h V j (Set.image_subset_iff.2 fun x m => a (algebraMap A _ ⟨x, m⟩)) ((hT _ V).1 b)
end w675311.B
