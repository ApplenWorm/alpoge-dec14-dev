module

public import P.M44118

@[expose] public section

noncomputable section
namespace w357961.w560388.w779380.w582013
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev v481252 (ξ : w846893.w300491 p ι K) (I : w846893.v174850 dep) : K :=
  w846893.ev K dep ξ (monomial I 1)

def w161593 (ξ : w846893.w300491 p ι K) : (w846893.v174850 dep →₀ V) →ₗ[K] V :=
  Finsupp.lsum K fun I => v481252 ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem w272823 (ξ : w846893.w300491 p ι K) (x : w846893.v174850 dep →₀ V) :
    w161593 ξ x = x.sum fun I v => v481252 ξ I • v := rfl

omit [Fact p.Prime] in
theorem w142029 (ξ : w846893.w300491 p ι K) (I : w846893.v174850 dep) (v : V) :
    w161593 ξ (Finsupp.single I v) = v481252 ξ I • v := by
  rw [w272823, Finsupp.sum_single_index]
  exact smul_zero _

omit [Fact p.Prime] in
theorem w079469 (ξ : w846893.w300491 p ι K) (s : Finset (w846893.v174850 dep))
    (f : w846893.v174850 dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    w161593 ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, v481252 ξ I • f I := by
  rw [w272823, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem w306969 (φ : V →ₗ[K] V') (ξ : w846893.w300491 p ι K)
    (x : w846893.v174850 dep →₀ V) :
    φ (w161593 ξ x) = w161593 ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [w272823, w272823, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem w244268 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : w846893.v174850 dep →₀ V'}
    (h : ∀ I, φ (x I) ∈ N) (ξ : w846893.w300491 p ι K) : φ (w161593 ξ x) ∈ N := by
  rw [w272823, map_finsuppSum]
  exact Submodule.sum_mem _ fun I _ => by simp only [map_smul]; exact N.smul_mem _ (h I)

theorem w211143 (x : w846893.v174850 dep →₀ V) :
    w161593 (0 : w846893.w300491 p ι K) x = x 0 := by
  classical
  rw [w272823, Finsupp.sum_eq_single 0] <;>
    simp +contextual [v481252, w846893.w558381, constantCoeff_monomial]

def w942729 (Q : w846893.v129527 K dep) (v : V) : w846893.v174850 dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h =>
    mem_support_iff.2 (left_ne_zero_of_smul h)

theorem w106358 (Q : w846893.v129527 K dep) (v : V) (I : w846893.v174850 dep) :
    w942729 Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
private theorem w259485 (ξ : w846893.w300491 p ι K) (I : w846893.v174850 dep) (c : K) :
    w846893.ev K dep ξ (monomial I c) = c * v481252 ξ I := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, smul_eq_mul]

omit [Fact p.Prime] in
theorem w958678 (ξ : w846893.w300491 p ι K) (Q : w846893.v129527 K dep) (v : V) :
    w161593 ξ (w942729 Q v) = w846893.ev K dep ξ Q • v := by
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  rw [w942729, w079469]
  exact Finset.sum_congr rfl fun I _ => by rw [w259485, smul_smul, mul_comm]

def shift (p : ℕ) [Fact p.Prime] (a : w846893.v174850 dep) (Q : w846893.v129527 K dep)
    (v : V) : w846893.v174850 dep →₀ w846893.v174850 dep →₀ V :=
  Finsupp.onFinset (w846893.w073250 p dep K Q).support
    (fun J => w942729 (monomial a 1 * w846893.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [w106358, w846893.w258541, h0])

theorem w921992 (a J I : w846893.v174850 dep) (Q : w846893.v129527 K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * w846893.D p K J Q).coeff I • v := rfl

theorem w451283 (ξ ε : w846893.w300491 p ι K) (a : w846893.v174850 dep)
    (Q : w846893.v129527 K dep) (v : V) :
    w161593 ξ (w161593 ε (shift p a Q v)) = (v481252 ξ a * w846893.ev K dep (ξ + ε) Q) • v := by
  rw [shift, w079469, map_sum, w846893.v393700 ξ ε Q subset_rfl, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, w958678, map_mul, smul_smul]
  simp only [v481252]
  ring_nf

omit [Fact p.Prime] in
theorem w466836 [DecidableEq ι] (a b : w846893.v174850 dep) :
    w846893.w731930 p (a + b) = w846893.w731930 p a + w846893.w731930 p b := by
  funext l
  exact map_add _ a b

theorem w210915 [DecidableEq ι] {a b J I : w846893.v174850 dep} {v : V}
    (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    w846893.w731930 p a + w846893.w731930 p b =
      w846893.w731930 p I + w846893.w731930 p J := by
  rw [w921992] at h
  obtain ⟨a', ha', c, hc, rfl⟩ :=
    Finset.mem_add.1 (support_mul _ _ (mem_support_iff.2 (left_ne_zero_of_smul h)))
  obtain ⟨b', hb', hb⟩ := w846893.w166669 hc
  rw [Finset.mem_singleton.1 (support_monomial_subset hb')] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), hb, w466836, add_assoc]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem w188071 {Q : w846893.v129527 K dep}
    (h : ∀ ξ : w846893.w300491 p ι K, w846893.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero, ← h fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0,
    w846893.ev]
  show eval x Q = eval _ Q
  congr 2
  funext v
  simp [v.2]
  rfl

omit [Fact p.Prime] in
theorem v821012 (φ : V →ₗ[K] V') {x : w846893.v174850 dep →₀ V}
    (h : ∀ ξ : w846893.w300491 p ι K, φ (w161593 ξ x) = 0) (I : w846893.v174850 dep) :
    φ (x I) = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun ℓ => ?_
  by_cases hI : I ∈ x.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]
  have hP := w188071 (p := p) (Q := ∑ L ∈ x.support, monomial L (ℓ (φ (x L)))) fun ξ => by
    have := congrArg ℓ (h ξ)
    rw [w272823, map_finsuppSum, map_finsuppSum, map_zero, Finsupp.sum] at this
    rw [map_sum, ← this]
    exact Finset.sum_congr rfl fun L _ => by
      rw [w259485, map_smul, map_smul, smul_eq_mul, mul_comm]
  simpa [coeff_sum, coeff_monomial, hI] using congrArg (fun P => P.coeff I) hP

omit [Fact p.Prime] in
theorem v616541 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : w846893.v174850 dep →₀ V'}
    (h : ∀ ξ : w846893.w300491 p ι K, φ (w161593 ξ x) ∈ N) (I : w846893.v174850 dep) :
    φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1
    (v821012 (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I)

omit [Fact p.Prime] in
theorem w703864 {x y : w846893.v174850 dep →₀ V}
    (h : ∀ ξ : w846893.w300491 p ι K, w161593 ξ x = w161593 ξ y) : x = y := by
  ext I
  have := v821012 (p := p) (LinearMap.id : V →ₗ[K] V) (x := x - y)
    (fun ξ => by rw [LinearMap.id_apply, map_sub, h, sub_self]) I
  rwa [LinearMap.id_apply, Finsupp.sub_apply, sub_eq_zero] at this

end w357961.w560388.w779380.w582013
