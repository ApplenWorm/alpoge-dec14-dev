module
public import P.M81871
public import P.M62496

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w769929
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem w618289 [Infinite K] {P Q : v129527 K dep} (h : ∀ y : w300491 p ι K, ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : w300491 p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [w695311, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : v174850 dep →₀ E}

def w455305 (t : v174850 dep →₀ E) (φ : Module.Dual K E) : v129527 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem w754443 (φ : Module.Dual K E) (I : v174850 dep) : (w455305 t φ).coeff I = φ (t I) := by
  classical
  rw [w455305, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem w069953 (φ : Module.Dual K E) : (w455305 t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, w754443] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem w035681 (φ : Module.Dual K E) (y : w300491 p ι K) : ev K dep y (w455305 t φ) = φ (val t y) := by
  rw [w181771 y _ (w069953 φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [w754443, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem w832591 (y : w300491 p ι K) : w300491.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [w300491.map]

theorem v768555 {A : Type} [CommRing A] (t : v174850 dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : v129527 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : v129527 A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem w567750 (h : w710721 p K t) (φ : Module.Dual K E) (y : w300491 p ι K) :
    v159054 dep K y (w455305 t φ) = w455305 t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  w618289 (p := p) fun x => by
    rw [w649195, w832591, w035681, w035681, h.add]
    rfl

theorem w782922 (h : w710721 p K t) (φ : Module.Dual K E) (J : v174850 dep) :
    D p K J (w455305 t φ) = w455305 t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  w618289 (p := p) fun y => by
    rw [← w047974, w567750 h, w754443, w035681]
    rfl

theorem w026292 (h : w710721 p K t) (I J : v174850 dep) : t I * t J = ∑ L ∈ t.support, v081207 p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := w198682 (p := p) I J (w455305 t φ) (w069953 φ)
  rw [w782922 h, w754443] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [w754443, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem w104042 {γ : ℝ} {Q : v129527 K dep} (I : v174850 dep) (h : Q ∈ w240864 p dep K 1 γ) :
    D p K I Q ∈ w240864 p dep K 1 (γ - v957260 p 1 I) := by
  refine w516864.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := w166669 ha
  have w795580 : v957260 p 1 b = v957260 p 1 a + v957260 p 1 I := by
    rw [← w763942, w723958, w723958, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w731930, map_add, Pi.add_apply]
  have := w516864.mp h b hb
  linarith

theorem w879490 {N : ℝ} (I : v174850 dep) (Q : v129527 K dep) (h : Q ∈ w722469 p dep K N) : D p K I Q ∈ w722469 p dep K N := by
  refine w516864.mpr fun a ha => ?_
  have h1 := w516864.mp (w104042 I h) a ha
  have h2 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  linarith

theorem w874570 {N : ℝ} {I : v174850 dep} (hI : N < v957260 p 1 I) {Q : v129527 K dep} (h : Q ∈ w722469 p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := w516864.mp (w104042 I h) a ha
  have h2 : 0 ≤ v957260 p 1 a := w073840 (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def v675756 (N : ℝ) : v174850 dep →₀ Module.End K (w722469 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (w879490 I)) <|
    (w563870 (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (w874570 (not_le.mp hlt) Q.2))

theorem w473058 {N : ℝ} (I : v174850 dep) (Q : w722469 p dep K N) : (v675756 p dep K N I Q : v129527 K dep) = D p K I Q := rfl

theorem w625121 {N : ℝ} (I : v174850 dep) (k : ℕ) (Q : w722469 p dep K N) :
    ((v675756 p dep K N I ^ k) Q : v129527 K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, w473058, ih]

theorem w979039 {N : ℝ} (y : w300491 p ι K) (Q : w722469 p dep K N) :
    (val (v675756 p dep K N) y Q : v129527 K dep) = v159054 dep K y Q := by
  have hs : (w073250 p dep K (Q : v129527 K dep)).support ⊆ (v675756 p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← w258541, ← w473058] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [v159054, add_comm, v393700 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [w323136, ← algebraMap_eq, w855245, LinearMap.smul_apply, Submodule.coe_smul, w473058, mul_comm,
    Algebra.smul_def]

theorem w196016 (N : ℝ) : w710721 p K (v675756 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [w473058, w379477]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, w979039, w979039, w979039, w150186])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem w198828 (Q : v129527 K dep) : ∃ N : ℝ, Q ∈ w722469 p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (v957260 p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : v957260 p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end w357961.w560388.w846893.w769929
