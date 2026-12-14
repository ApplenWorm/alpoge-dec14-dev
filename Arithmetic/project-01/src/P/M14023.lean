module

public import P.M44118

@[expose] public section

noncomputable section
namespace w357961.w560388.w779380.w582013
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev v481252 (ξ : w846893.w300491 p ι K) (I : w846893.v174850 dep) : K := w846893.ev K dep ξ (monomial I 1)

def w161593 (ξ : w846893.w300491 p ι K) : (w846893.v174850 dep →₀ V) →ₗ[K] V := Finsupp.lsum K fun I => v481252 ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem w272823 (ξ : w846893.w300491 p ι K) (x : w846893.v174850 dep →₀ V) : w161593 ξ x = x.sum fun I v => v481252 ξ I • v := rfl

omit [Fact p.Prime] in
theorem w142029 (ξ : w846893.w300491 p ι K) (I : w846893.v174850 dep) (v : V) : w161593 ξ (Finsupp.single I v) = v481252 ξ I • v := by
  rw [w272823]
  exact Finsupp.sum_single_index (smul_zero _)

omit [Fact p.Prime] in
theorem w079469 (ξ : w846893.w300491 p ι K) (s : Finset (w846893.v174850 dep)) (f : w846893.v174850 dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    w161593 ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, v481252 ξ I • f I := by
  rw [w272823, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem w306969 (φ : V →ₗ[K] V') (ξ : w846893.w300491 p ι K) (x : w846893.v174850 dep →₀ V) :
    φ (w161593 ξ x) = w161593 ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [w272823, w272823, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem w244268 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : w846893.v174850 dep →₀ V'} (h : ∀ I, φ (x I) ∈ N)
    (ξ : w846893.w300491 p ι K) : φ (w161593 ξ x) ∈ N := by
  rw [w272823, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)

theorem w211143 (x : w846893.v174850 dep →₀ V) : w161593 (0 : w846893.w300491 p ι K) x = x 0 := by
  classical
  rw [w272823, Finsupp.sum_eq_single 0]
  · rw [v481252, w846893.w558381, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [v481252, w846893.w558381, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _

def w942729 (Q : w846893.v129527 K dep) (v : V) : w846893.v174850 dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)

theorem w106358 (Q : w846893.v129527 K dep) (v : V) (I : w846893.v174850 dep) : w942729 Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
theorem w958678 (ξ : w846893.w300491 p ι K) (Q : w846893.v129527 K dep) (v : V) : w161593 ξ (w942729 Q v) = w846893.ev K dep ξ Q • v := by
  rw [w942729, w079469]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]

def shift (p : ℕ) [Fact p.Prime] (a : w846893.v174850 dep) (Q : w846893.v129527 K dep) (v : V) : w846893.v174850 dep →₀ w846893.v174850 dep →₀ V :=
  Finsupp.onFinset (w846893.w073250 p dep K Q).support (fun J => w942729 (monomial a 1 * w846893.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [w106358, w846893.w258541, h0])

theorem w921992 (a J I : w846893.v174850 dep) (Q : w846893.v129527 K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * w846893.D p K J Q).coeff I • v := rfl

theorem w451283 (ξ ε : w846893.w300491 p ι K) (a : w846893.v174850 dep) (Q : w846893.v129527 K dep) (v : V) :
    w161593 ξ (w161593 ε (shift p a Q v)) = (v481252 ξ a * w846893.ev K dep (ξ + ε) Q) • v := by
  rw [shift, w079469, map_sum, w846893.v393700 ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, w958678, smul_smul, map_mul]
  congr 1
  ring

omit [Fact p.Prime] in
theorem w466836 [DecidableEq ι] (a b : w846893.v174850 dep) : w846893.w731930 p (a + b) = w846893.w731930 p a + w846893.w731930 p b :=
  funext fun _ => map_add _ _ _

theorem w210915 [DecidableEq ι] {a b J I : w846893.v174850 dep} {v : V} (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    w846893.w731930 p a + w846893.w731930 p b = w846893.w731930 p I + w846893.w731930 p J := by
  have h1 : I ∈ (monomial a (1 : K) * w846893.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := w846893.w166669 hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), w466836, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem w188071 {Q : w846893.v129527 K dep} (h : ∀ ξ : w846893.w300491 p ι K, w846893.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ : w846893.w300491 p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ : w846893.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [w846893.w695311, aeval_X]
    simp only [ξ, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this

omit [Fact p.Prime] in
theorem v821012 (φ : V →ₗ[K] V') {x : w846893.v174850 dep →₀ V} (h : ∀ ξ : w846893.w300491 p ι K, φ (w161593 ξ x) = 0)
    (I : w846893.v174850 dep) : φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0 : (∑ L ∈ x.support, monomial L (ℓ (φ (x L))) : w846893.v129527 K dep) = 0 := by
    refine w188071 (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, w272823, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q : w846893.v129527 K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]

omit [Fact p.Prime] in
theorem v616541 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : w846893.v174850 dep →₀ V'}
    (h : ∀ ξ : w846893.w300491 p ι K, φ (w161593 ξ x) ∈ N) (I : w846893.v174850 dep) : φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    v821012 (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I

omit [Fact p.Prime] in
theorem w703864 {x y : w846893.v174850 dep →₀ V} (h : ∀ ξ : w846893.w300491 p ι K, w161593 ξ x = w161593 ξ y) : x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact v821012 (p := p) (LinearMap.id (R := K)) (x := x - y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I

end w357961.w560388.w779380.w582013
