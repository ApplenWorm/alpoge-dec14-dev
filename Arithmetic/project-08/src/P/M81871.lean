module
public import P.M28137

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w769929
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def v081207 (I J L : v174850 dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem w477861 (I J L : v174850 dep) : (D p A J (monomial L 1)).coeff I = (v081207 p I J L : A) := by
  have h := w308340 (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem w398588 [DecidableEq ι] {I J L : v174850 dep} (h : v081207 p I J L ≠ 0) : w731930 p L = w731930 p I + w731930 p J := by
  obtain ⟨b, hb, hw⟩ := w166669 (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem w737641 (I J L : v174850 dep) : v081207 p I J L = v081207 p J I L := by
  unfold v081207
  rw [← w797683 (p := p) I, ← w797683 (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (w424485 I J).eq]

theorem w198682 (I J : v174850 dep) (Q : v129527 A dep) {s : Finset (v174850 dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, v081207 p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, w477861, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem w181771 (z : w300491 p ι S) (Q : v129527 A dep) {s : Finset (v174850 dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem w855245 {B : Type} [CommRing B] [Algebra B S] (y : w300491 p ι A) (I : v174850 dep) :
    ev B dep (w300491.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, w300491.map, map_finsuppProd]

theorem w413105 (Q : v129527 A dep) : ev A dep (0 : w300491 p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := w968919 (Algebra.ofId A S) (0 : w300491 p ι A) Q
  have h0 : w300491.map (Algebra.ofId A S : A →+* S) (0 : w300491 p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, w558381] at h
  exact h.symm

theorem w970369 {T : v129527 A dep}
    (h : ∀ x y : w300491 p ι (v129527 (v129527 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (I : v174850 dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (w300491.map (C : v129527 A dep →+* v129527 (v129527 A dep) dep) (w317477 p dep A)) T = C T := by
    have := w968919 (IsScalarTower.toAlgHom A (v129527 A dep) (v129527 (v129527 A dep) dep)) (w317477 p dep A) T
    rw [w323136] at this
    exact this.symm
  have h2 : ev A dep (w317477 p dep (v129527 A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (w317477 p dep (v129527 A dep)) = mapAlgHom (Algebra.ofId A (v129527 A dep)) := by
      refine algHom_ext fun v => ?_
      rw [w695311]
      simp [w317477, v.2]
      rfl
    rw [this]
    rfl
  rw [w258541, w073250, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem w877429 {T : v129527 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : w300491 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [v393700 x y T (s := (w073250 p dep A T).support ∪ T.support) Finset.subset_union_left,
    w181771 y T (s := (w073250 p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem w438820 {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem w406220 [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : v174850 dep) (s : Finset (v174850 dep)) {t : v174850 dep → E} (h : ∀ L, w731930 p L = w731930 p I + w731930 p J → t L ∈ M) :
    ∑ L ∈ s, v081207 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : v081207 p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (w398588 h0)) _

end w357961.w560388.w846893.w769929
