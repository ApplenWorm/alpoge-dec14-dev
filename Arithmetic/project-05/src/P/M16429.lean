module
public import P.M82260
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField MvPolynomial w473788 Pointwise

namespace w595768
variable (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem w000047 {E : Type} [Field E] [Infinite E] {n : ℕ}
    (h : MvPolynomial (Fin n) E) (z : Fin n → E) (hz : ∀ t : E, t ≠ 0 → aeval (t • z) h = 0) (d : ℕ) :
    aeval z (homogeneousComponent d h) = 0 := by
  classical
  let c : ℕ → E := fun i => aeval z (homogeneousComponent i h)
  let f : Polynomial E := ∑ i ∈ Finset.range (h.totalDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {t : E | t ≠ 0}) ?_ ?_
    · intro t ht
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot, f, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hz t ht]
      conv_rhs => rw [← sum_homogeneousComponent h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w883088.w465852 (homogeneousComponent_isHomogeneous i h), mul_comm]
    · exact Set.infinite_of_finite_compl ((Set.finite_singleton (0 : E)).subset fun t ht => by simpa using ht)
  by_cases hd : d ≤ h.totalDegree
  · have := congrArg (fun g => Polynomial.coeff g d) hf
    simpa [f, c, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem w184456 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.v294081 M}
    {x y : Fin (S.r + 1) → M} (hx : P.v753664 x) (hy : P.v753664 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.w317189 hy
  rw [w883088.w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem w543022 (c : S.G.v294081 S.E) : S.const S.E c = c := by
  have := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (v294081.w627354 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact v294081.v753664.ext this (v294081.w627354 c)

theorem w226524 {A : Set (S.G.v294081 S.E)} {δ : S.G.v294081 K} (h : S.w785189 A δ) (b : S.G.v294081 S.E) :
    S.w785189 ((· + b) '' A) (δ + S.const K b) := by
  intro q e hq w307406
  have w901158 : ∀ p ∈ A, aeval (p + b).1.rep q = 0 := fun p hp => w307406 _ ⟨p, hp, rfl⟩
  set y := (-b).1.rep
  have w275887 : (S.const K (-b)).v753664 fun l => algebraMap S.E K (y l) := by
    have := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (v294081.w627354 (-b))
    simpa [w192698.const] using this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete K δ _ _ _ (v294081.w627354 δ) w275887
  let g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    aeval (Sum.elim X fun m => C (y m)) (S.G.law j l)
  have hg : ∀ {M : Type} [CommRing M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (z : Fin (S.r + 1) → M) (l), aeval z (g l) = aeval (Sum.elim z fun m => algebraMap S.E M (y m)) (S.G.law j l) := by
    intro M _ _ _ _ z l
    have := w883088.w075495
      ((aeval z : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] M).restrictScalars S.k)
      (Sum.elim X fun m => C (y m)) (S.G.law j l)
    refine this.symm.trans (congrArg (fun w => aeval w (S.G.law j l)) (funext fun s => ?_))
    cases s <;> simp
  have w037204 : ∀ p ∈ A, ∀ t : S.E, t ≠ 0 → aeval (t • p.1.rep) (bind₁ g q) = 0 := by
    intro p hp t ht
    rw [aeval_bind₁]
    simp only [hg, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hw : ∃ l, aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) ≠ 0
    · obtain ⟨l, hl⟩ := hw
      have hs := S.G.sound S.E p (-b) _ _ ((v294081.w627354 p).smul ht) (v294081.w627354 (-b)) j l hl
      have hs' : (p + b).v753664 fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) := by
        rw [← sub_neg_eq_add]
        exact hs
      exact (w184456 S (v294081.w627354 _) hs' hq).1 (w901158 p hp)
    · push_neg at hw
      rw [show (fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l)) = 0 from funext hw]
      have h0 := w883088.w465852 hq (0 : S.E) (p + b).1.rep
      rwa [zero_smul, w901158 p hp, mul_zero] at h0
  have hδ : aeval δ.1.rep (bind₁ g q) = 0 := by
    rw [← sum_homogeneousComponent (bind₁ g q), map_sum]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous d _) fun p hp =>
      w000047 _ _ (w037204 p hp) d
  rw [aeval_bind₁] at hδ
  simp only [hg] at hδ
  have hs := S.G.sound K δ _ _ _ (v294081.w627354 δ) w275887 j l₀ hjl
  have hs' : (δ + S.const K b).v753664 fun l =>
      aeval (Sum.elim δ.1.rep fun m => algebraMap S.E K (y m)) (S.G.law j l) := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact hs
  exact (w184456 S hs' (v294081.w627354 _) hq).1 hδ

theorem w414680 {P : S.G.v294081 K} {u : S.G.v294081 S.E}
    (h : P.w440010 S.E (P + S.const K u)) : u ∈ S.w885065 P := by
  rw [w192698.w594019]
  intro x hx
  have h2 := w192698.w382609.w130611 S hx u
  rw [w543022] at h2
  exact fun q e hq h0 => h2 q e hq (h q e hq h0)

end w595768

theorem w898928 : w595768 := by
  intro S K _ _ _ _ P _
  refine ⟨fun p hp => ?_, fun A U hA hU => ⟨fun p hp => hA.1 hp.1, ?_⟩⟩
  · rw [w192698.w594019]
    intro x hx
    have h1 := w595768.w226524 S hp x
    rw [w595768.w543022] at h1
    have h2 : S.w785189 (S.w213036 P) (p + x) := fun q e hq w307406 => h1 q e hq (by
      rintro s ⟨b, hb, rfl⟩
      exact w307406 _ (by show b + x ∈ S.w213036 P; rw [add_comm]; exact (S.w594019 P b).1 hb x hx))
    rw [w192698.w223748] at h2
    rw [add_comm]
    exact h2
  · classical
    have key : ∀ u ∈ U, ∃ (g : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), g.IsHomogeneous e ∧
        (∀ p ∈ S.w213036 P, p + u ∈ S.w213036 P → aeval p.1.rep g = 0) ∧ aeval P.1.rep g ≠ 0 := by
      intro u hu
      by_contra w713276
      push_neg at w713276
      apply hU u hu
      apply w595768.w414680 S
      have w512847 : S.w785189 {p | p ∈ S.w213036 P ∧ p + u ∈ S.w213036 P} P := fun q e hq w307406 =>
        w713276 q e hq fun p hp hpu => w307406 p ⟨hp, hpu⟩
      have h1 := w595768.w226524 S w512847 u
      rw [← w192698.w223748]
      exact fun q e hq w307406 => h1 q e hq (by rintro s ⟨p, hp, rfl⟩; exact w307406 _ hp.2)
    choose! g e hg w455624 w220496 using key
    intro f d hf w307406
    have w728137 := hA.2 (f * ∏ u ∈ U, g u) (d + ∑ u ∈ U, e u)
      (hf.mul (IsHomogeneous.prod _ _ _ fun u hu => hg u hu)) (by
        intro p hp
        rw [map_mul, map_prod]
        by_cases w840784 : ∀ u ∈ U, p + u ∉ S.w213036 P
        · rw [w307406 p ⟨hp, w840784⟩, zero_mul]
        · push_neg at w840784
          obtain ⟨u, hu, hpu⟩ := w840784
          rw [Finset.prod_eq_zero hu (w455624 u hu p (hA.1 hp) hpu), mul_zero])
    rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at w728137
    rcases w728137 with h | ⟨u, hu, h⟩
    · exact h
    · exact absurd h (w220496 u hu)

end w387988.w430892
