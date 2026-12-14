import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M39144
import P.M81982
import P.M11525

namespace w309431.B.G

open w217432 v790910 Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {V : A.X.left.Opens}

open w412742 w505485 in
theorem w784389 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ w300491 A σ} (k : w236420 t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).v207258 ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).v207258 ⁻¹ᵁ V ∧ p z = q z * ev (u z).v207258 V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).v207258 (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := w826060 (S := R) θ
  obtain ⟨r, w575353, hr⟩ := Metric.isOpen_iff.1 (k.w499379 U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) := ⟨(v153612 (R := R) θ (u a).v207258 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self w575353) (Set.mem_univ x)))).choose⟩
  choose! Z w512847 using fun z (m : z ∈ Metric.ball a r) => v153612 (R := R) θ (u z).v207258 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have w464246 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((w242173.K.w605986 (k.w499379 U s').1 (k.w499379 U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [w512847 z m]
        exact (w888505 h₁ _).2 s'
  refine ⟨r, w575353, fun b m v => ?_⟩
  obtain ⟨f, g, w085608, e⟩ := w355225 (S := R) θ (z₀ := Z b) (w512847 b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨w464246 g z n, w464246 f z n, fun q => w085608
    ((w464246 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [w512847 z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem w823605 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ w300491 A σ} (k : w236420 t u)
    (s : Γ(A.X.left, V)) : w297251 fun z => ev (u z).v207258 V s := by
  choose r w575353 h using w784389 k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a), ⊤ ≤ (u b).v207258 ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (w575353 a))
  have c : closure {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ V} = Set.univ := IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, w575353 a, fun z q => by
      obtain ⟨b, w747348, w583709⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b w747348 w583709
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, w747348, w583709⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b w747348 w583709
  have := e a (Metric.mem_ball_self (w575353 a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (w575353 a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem w308173 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end w309431.B.G
