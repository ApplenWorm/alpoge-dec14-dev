import P.M98976
import P.M89297
import P.M66894
import P.M57298
import P.M10839
import P.M42673
import P.M18501
import P.M26732

namespace w123946

open CategoryTheory AlgebraicGeometry Limits MvPolynomial w217432 v790910
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : w340002 →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : w870640} {A : w589644 K} {B : w589644 F} {c : v209447 A.X ι} {c' : v209447 B.X κ}
  {u : E →+ w300491 A (e.comp (algebraMap K w340002))} {u' : E' →+ w300491 B (e.comp (algebraMap F w340002))}
set_option linter.unusedSectionVars false
namespace w265173

open Filter Topology

theorem w752610 {σ : K →+* ℂ} {P : w300491 A σ} {x : ι → ℂ} (h : c.w588642 P.v207258 x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

theorem w737414 {σ : K →+* ℂ} {P Q : w300491 A σ} {x y : ι → ℂ} (h : c.w588642 P.v207258 x) (k : c.w588642 Q.v207258 y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (v209447.w588642.smul c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => w752610 h (by rw [e, z, zero_smul])
    exact w300491.ext (congrArg (·.left) (v209447.w588642.ext c (P := P.hom) (Q := Q.hom) h
      ((v209447.w588642.smul c k).2 ⟨Units.mk0 a a0, e⟩)))

theorem v075329 {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = ev P U s) ∧ P = w756521 Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [ev, dif_pos h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

theorem w499379 (h : v261831 e Λ f) (k : w874003 e A c Λ f u) : w505485.w750543 u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).v207258 ⁻¹ᵁ c.U j := fun z hz =>
    (v209447.w588642.w667821 c (k.co z) j).1.2 hz.isUnit
  choose Z w617143 w020316 using fun z hz => v075329 (c.w255389 j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = ev (u z).v207258 (c.U j) s) ∧
      (u z).v207258 = w756521 (Z' z) ≫ (c.w255389 j).fromSpec := n.mono fun z hz => by
    simp only [Z', dif_pos hz]
    exact ⟨w617143 z hz, w020316 z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => eval₂ (e.comp (algebraMap K w340002))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (w505485.w468741 (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).hom (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(v209447.w588642.w667821 c (k.co z) j).2 hz.1.isUnit i, mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨w456038, w475049⟩ := w505485.w528248 (c.w255389 j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(w456038.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    w475049.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (ev · W s) hx.2)⟩

theorem w361913 {X : Type} [Countable X] (g : ℂ → X) : ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

theorem w069986 {G : Type} [AddCommGroup G] {v : E' →+ G} (w573381 : Countable v.ker) {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := w361913 (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

theorem v971903 (h : v261831 e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.v469795
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem w282557 {σ : K →+* ℂ} {V : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ w300491 A σ} (w573381 : w236420 t v) {w : E →+ w300491 A σ} (hw : w505485.w750543 w)
    (s : Function.Surjective w) : ∃ M : E →L[ℂ] (Fin (dim A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (w505485.v044035 w573381).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i => (hw.w499379 _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact w573381.mem)).2.hasFDerivAt)
  have := (w505485.v044035 w573381).1.1
  exact ⟨_, w069986 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

theorem w867373 (h : v261831 e Λ f) (k : w874003 e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))} (w573381 : w236420 t v) :
    ∃ M : E ≃L[ℂ] (Fin (dim A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := w282557 w573381 (w499379 h k) k.surj
  have := v971903 h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := w361913 (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end w265173

open w265173

theorem v748150 (A : w589644 K) (e : w340002 →+* ℂ) :
    Function.Injective fun P : w207321 A => w300491.map A e rfl P :=
  w350878 A e rfl

theorem w874003.w281695 (k : w874003 e A c Λ f u) (z : E) : (∃ P : w207321 A, w300491.map A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → w340002), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.w360555 P.v207258
    obtain ⟨a, ha⟩ := (w737414 (k.co z) (Q := w300491.map A e rfl P) (v209447.w588642.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => w752610 (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ := v209447.w588642.v478784 c (algebraMap K w340002) e (P := (u z).hom) (x := y)
      ((v209447.w588642.smul c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, w300491.ext h2⟩

theorem w874003.w670872 (k : w874003 e A c Λ f u) {g : v419327 K} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : w207321 A} {z : E} (hP : w300491.map A e rfl P = u z) (w : E) :
    w300491.map A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine w737414 ?_ (k.co w)
  have := v209447.w588642.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, w415653, ← Category.assoc, v739701.w463656,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : w340002 →+* w340002) from RingHom.ext hσ, ← v739701.w463656,
    Category.assoc] at this
  exact this

theorem w874003.dim (h : v261831 e Λ f) (k : w874003 e A c Λ f u) : dim A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := w674088 K A
  obtain ⟨v, w573381⟩ := a.exp (e.comp (algebraMap K w340002))
  obtain ⟨M, -⟩ := w867373 h k w573381
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem w874003.exp (h : v261831 e Λ f) (k : w874003 e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))} (hw : w236420 t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := w674088 K A
  obtain ⟨v, w573381⟩ := a.exp (e.comp (algebraMap K w340002))
  obtain ⟨M, hM⟩ := w867373 h k w573381
  obtain ⟨N, h1, h2⟩ := w282557 w573381 (w505485.w042382 hw) hw.surj
  refine ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨(injective_iff_map_eq_zero N).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv.trans M.symm, fun z => (h2 z).trans ?_⟩
  · have d := hw.deriv.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const z)
      (by simp)
    have e0 : ∀ s : ℂ, w (s • z) = 0 := fun s => by
      rw [h2, map_smul, hz, smul_zero, map_zero]
    simp only [Function.comp_def, e0] at d
    simpa using d.unique (hasDerivAt_const _ _)
  · rw [hM, ContinuousLinearEquiv.trans_apply, M.apply_symm_apply]
    rfl

end w123946
