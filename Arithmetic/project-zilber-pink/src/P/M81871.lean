module
public import P.M28137

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w769929
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def v081207 (I J L : v174850 dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem w477861 (I J L : v174850 dep) :
    (D p A J (monomial L 1)).coeff I = (v081207 p I J L : A) := by
  rw [← map_one (Int.castRingHom A), ← map_monomial, w308340, coeff_map, v081207, eq_intCast]

theorem w398588 [DecidableEq ι] {I J L : v174850 dep} (h : v081207 p I J L ≠ 0) :
    w731930 p L = w731930 p I + w731930 p J := by
  have hI : I ∈ (D p ℤ J (monomial L (1 : ℤ))).support := mem_support_iff.mpr h
  obtain ⟨b, hb, e⟩ := w166669 (p := p) hI
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)] at e

theorem w737641 (I J L : v174850 dep) : v081207 p I J L = v081207 p J I L := by
  have e := congrArg (fun E => constantCoeff (E (monomial L (1 : ℤ))))
    (w424485 (p := p) (K := ℤ) I J).eq
  simp only [Module.End.mul_apply, w797683] at e
  exact e

private theorem w705838 (Q : v129527 A dep) {s : Finset (v174850 dep)} (hs : Q.support ⊆ s) :
    ∑ L ∈ s, Q.coeff L • monomial L (1 : A) = Q := calc
  _ = ∑ L ∈ s, monomial L (Q.coeff L) :=
    Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  _ = ∑ L ∈ Q.support, monomial L (Q.coeff L) :=
    (Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, monomial_zero]).symm
  _ = Q := Q.as_sum.symm

theorem w198682 (I J : v174850 dep) (Q : v129527 A dep) {s : Finset (v174850 dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, v081207 p I J L • Q.coeff L := by
  conv_lhs => rw [← w705838 Q hs]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, w477861, zsmul_eq_mul, smul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem w181771 (z : w300491 p ι S) (Q : v129527 A dep) {s : Finset (v174850 dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [← w705838 Q hs]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun I _ => map_smul _ _ _)

theorem w855245 {B : Type} [CommRing B] [Algebra B S] (y : w300491 p ι A) (I : v174850 dep) :
    ev B dep (w300491.map (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (ev A dep y (monomial I 1)) := by
  simp only [ev, aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, w300491.map,
    WittVector.map_coeff]

theorem w413105 (Q : v129527 A dep) :
    ev A dep (0 : w300491 p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have e : ev A dep (0 : w300491 p ι S) = (Algebra.ofId A S).comp (ev A dep (0 : w300491 p ι A)) :=
    algHom_ext fun v => by simp [w695311]
  rw [e, AlgHom.comp_apply, w558381, Algebra.ofId_apply]

theorem w970369 {T : v129527 A dep}
    (h : ∀ x y : w300491 p ι (v129527 (v129527 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (I : v174850 dep) : D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (w300491.map (C : v129527 A dep →+* v129527 (v129527 A dep) dep) (w317477 p dep A)) T = C T := by
    let φ := IsScalarTower.toAlgHom A (v129527 A dep) (v129527 (v129527 A dep) dep)
    exact (w968919 φ (w317477 p dep A) T).symm.trans (congrArg φ (w323136 T))
  have h2 : ev A dep (w317477 p dep (v129527 A dep)) T = MvPolynomial.map C T := by
    have e := w323136 (p := p) (MvPolynomial.map (algebraMap A (v129527 A dep)) T)
    rw [ev, aeval_map_algebraMap] at e
    exact e
  rw [w258541, w073250, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem w877429 {T : v129527 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : w300491 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  have h₁ : (w073250 p dep A T).support ⊆ (w073250 p dep A T).support ∪ T.support :=
    Finset.subset_union_left
  have h₂ : T.support ⊆ (w073250 p dep A T).support ∪ T.support := Finset.subset_union_right
  rw [v393700 x y T h₁, w181771 y T h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, map_mul, algHom_C, Algebra.smul_def]
  ring

end points

theorem w438820 {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E}
    {M : Submodule K E} (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') : x * y ∈ M := by
  have hM : Submodule.span K s * Submodule.span K s' ≤ M := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb
  exact hM (Submodule.mul_mem_mul hx hy)

theorem w406220 [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E]
    {M : Submodule K E} (I J : v174850 dep) (s : Finset (v174850 dep)) {t : v174850 dep → E}
    (h : ∀ L, w731930 p L = w731930 p I + w731930 p J → t L ∈ M) : ∑ L ∈ s, v081207 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  rcases eq_or_ne (v081207 p I J L) 0 with h0 | h0
  · simp [h0]
  · exact zsmul_mem (h L (w398588 h0)) _

end w357961.w560388.w846893.w769929
