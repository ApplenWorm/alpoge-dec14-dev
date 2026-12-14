module
public import P.M81871
public import P.M62496

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w769929
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem w618289 [Infinite K] {P Q : v129527 K dep} (h : ∀ y : w300491 p ι K, ev K dep y P = ev K dep y Q) :
    P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : w300491 p ι K := fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0
  have hx : (fun v : v973332 dep => (y v.1.1).coeff v.1.2) = x := funext fun v => by
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have hy := h y
  rw [ev, hx] at hy
  exact hy

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : v174850 dep →₀ E}

def w455305 (t : v174850 dep →₀ E) (φ : Module.Dual K E) : v129527 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem w754443 (φ : Module.Dual K E) (I : v174850 dep) : (w455305 t φ).coeff I = φ (t I) := by
  classical
  rw [w455305, coeff_sum, Finset.sum_eq_single I (fun J _ w513829 => by rw [coeff_monomial, if_neg w513829])
    fun hI => by rw [coeff_monomial, if_pos rfl, Finsupp.notMem_support_iff.mp hI, map_zero],
    coeff_monomial, if_pos rfl]

theorem w069953 (φ : Module.Dual K E) : (w455305 t φ).support ⊆ t.support := fun I hI => by
  by_contra h
  rw [mem_support_iff, w754443, Finsupp.notMem_support_iff.mp h, map_zero] at hI
  exact hI rfl

omit [Fact p.Prime] in
theorem w035681 (φ : Module.Dual K E) (y : w300491 p ι K) : ev K dep y (w455305 t φ) = φ (val t y) := by
  rw [w455305, map_sum, val, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : monomial I (φ (t I)) = φ (t I) • monomial I (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem w832591 (y : w300491 p ι K) : w300491.map (algebraMap K K) y = y := by
  funext l
  simp only [w300491.map, Algebra.algebraMap_self, WittVector.map_id, RingHom.id_apply]

theorem v768555 {A : Type} [CommRing A] (t : v174850 dep →₀ E) (f : A →+* E)
    (hf : Function.Injective f) (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : v129527 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  refine ⟨∑ L ∈ t.support, monomial L (a L), support_sum.trans (Finset.biUnion_subset.mpr
    fun L hL => support_monomial_subset.trans (Finset.singleton_subset_iff.mpr hL)), fun I => ?_⟩
  rw [coeff_sum, Finset.sum_eq_single I (fun J _ w513829 => by rw [coeff_monomial, if_neg w513829])
    fun hI => by rw [coeff_monomial, if_pos rfl]; exact hf (by
      rw [ha, map_zero, Finsupp.notMem_support_iff.mp hI]), coeff_monomial, if_pos rfl, ha]

variable [Infinite K]

theorem w567750 (h : w710721 p K t) (φ : Module.Dual K E) (y : w300491 p ι K) :
    v159054 dep K y (w455305 t φ) = w455305 t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  w618289 (p := p) fun x => by
    simp only [w649195, w832591, w035681, h.add, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]

theorem w782922 (h : w710721 p K t) (φ : Module.Dual K E) (J : v174850 dep) :
    D p K J (w455305 t φ) = w455305 t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  w618289 (p := p) fun y => by
    simp only [← w047974, w567750 h, w754443, w035681, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem w026292 (h : w710721 p K t) (I J : v174850 dep) :
    t I * t J = ∑ L ∈ t.support, v081207 p I J L • t L := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_)
  have hc := w198682 (p := p) I J (w455305 t φ) (w069953 φ)
  simp only [w782922 h, w754443, LinearMap.comp_apply, LinearMap.mulRight_apply] at hc
  rw [map_sub, hc, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun L _ => (map_zsmul φ _ _).symm

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem w104042 {γ : ℝ} {Q : v129527 K dep} (I : v174850 dep) (h : Q ∈ w240864 p dep K 1 γ) :
    D p K I Q ∈ w240864 p dep K 1 (γ - v957260 p 1 I) := w516864.mpr fun a ha => by
  obtain ⟨b, hb, hw⟩ := w166669 ha
  have hd : v957260 p 1 b = v957260 p 1 a + v957260 p 1 I := by
    rw [w723958, w723958, w723958, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hw, Pi.add_apply, Nat.cast_add]
    ring
  linarith [w516864.mp h b hb]

theorem w879490 {N : ℝ} (I : v174850 dep) (Q : v129527 K dep) (h : Q ∈ w722469 p dep K N) :
    D p K I Q ∈ w722469 p dep K N := w516864.mpr fun a ha =>
  (w516864.mp (w104042 I h) a ha).trans_le (sub_le_self _ (w073840 (fun _ => zero_le_one) I))

theorem w874570 {N : ℝ} {I : v174850 dep} (hI : N < v957260 p 1 I) {Q : v129527 K dep}
    (h : Q ∈ w722469 p dep K N) : D p K I Q = 0 := by
  by_contra w713276
  obtain ⟨a, ha⟩ := ne_zero_iff.mp w713276
  have h1 := w516864.mp (w104042 I h) a (mem_support_iff.mpr ha)
  linarith [w073840 (p := p) (ω := 1) (fun _ => zero_le_one) a]

variable (p dep K) in
def v675756 (N : ℝ) : v174850 dep →₀ Module.End K (w722469 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (w879490 I)) <|
    (w563870 (p := p) N).subset fun I hI => not_lt.mp fun hlt =>
      hI (LinearMap.ext fun Q => Subtype.ext (w874570 hlt Q.2))

theorem w473058 {N : ℝ} (I : v174850 dep) (Q : w722469 p dep K N) :
    (v675756 p dep K N I Q : v129527 K dep) = D p K I Q := rfl

theorem w625121 {N : ℝ} (I : v174850 dep) (k : ℕ) (Q : w722469 p dep K N) :
    ((v675756 p dep K N I ^ k) Q : v129527 K dep) = (D p K I ^ k) Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, w473058]

theorem w979039 {N : ℝ} (y : w300491 p ι K) (Q : w722469 p dep K N) :
    (val (v675756 p dep K N) y Q : v129527 K dep) = v159054 dep K y Q := by
  have hs : (w073250 p dep K (Q : v129527 K dep)).support ⊆ (v675756 p dep K N).support := fun I hI =>
    Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (by
      rw [← w258541, ← w473058, h0]
      rfl)
  rw [v159054, add_comm, v393700 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, w473058, Algebra.smul_def, w323136,
    ← algebraMap_eq, w855245, mul_comm]

theorem w196016 (N : ℝ) : w710721 p K (v675756 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext ((w473058 0 Q).trans (by rw [w379477]; rfl))
  add y y' := LinearMap.ext fun Q => Subtype.ext (by
    simp only [Module.End.mul_apply, w979039, w150186])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem w198828 (Q : v129527 K dep) : ∃ N : ℝ, Q ∈ w722469 p dep K N := by
  exact ⟨∑ a ∈ Q.support, |v957260 p 1 a| + 1, fun a ha => show v957260 p 1 a < _ by
    linarith [Finset.single_le_sum (s := Q.support) (f := (|v957260 p 1 ·|))
      (fun b _ => abs_nonneg _) ha, le_abs_self (v957260 p 1 a)]⟩

end regular

end w357961.w560388.w846893.w769929
