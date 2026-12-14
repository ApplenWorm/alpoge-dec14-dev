import Mathlib

set_option autoImplicit false
noncomputable section
namespace w175273.w129794
open Matrix MvPolynomial Filter Topology
variable {A ι κ : Type} {S : Set A} {c : A → ι → ℂ}

def v343061 (S : Set A) (c : A → ι → ℂ) : Subalgebra ℂ (A → ℂ) where
  carrier := {f | ∃ P Q : MvPolynomial ι ℂ, ∀ z ∈ S, eval (c z) Q ≠ 0 ∧ f z * eval (c z) Q = eval (c z) P}
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * P', Q * Q', fun z a => by
    rw [map_mul, map_mul, ← (h z a).2, ← (h' z a).2, Pi.mul_apply]
    exact ⟨mul_ne_zero (h z a).1 (h' z a).1, by ring⟩⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * Q' + P' * Q, Q * Q', fun z a => by
    rw [map_add, map_mul, map_mul, map_mul, ← (h z a).2, ← (h' z a).2, Pi.add_apply]
    exact ⟨mul_ne_zero (h z a).1 (h' z a).1, by ring⟩⟩
  algebraMap_mem' := fun t => ⟨C t, 1, fun z _ => by simp⟩
theorem w499083 (i : ι) : (fun z => c z i) ∈ v343061 S c := ⟨X i, 1, fun z _ => by simp⟩
theorem w636856 {f g h : A → ℂ} (a : g ∈ v343061 S c) (b : h ∈ v343061 S c) (e : ∀ z ∈ S, g z ≠ 0 ∧ g z * f z = h z) : f ∈ v343061 S c := by
  obtain ⟨P, Q, a⟩ := a
  obtain ⟨P', Q', b⟩ := b
  refine ⟨P' * Q, P * Q', fun z m => ?_⟩
  rw [map_mul, map_mul, ← (a z m).2, ← (b z m).2, ← (e z m).2]
  exact ⟨mul_ne_zero (mul_ne_zero (e z m).1 (a z m).1) (b z m).1, by ring⟩
theorem w027559 [Fintype ι] [Fintype κ] {f : A → κ → ℂ} (h : ∀ k, (fun z => f z k) ∈ v343061 S c) :
    ∃ ψ : (ι → ℂ) → κ → ℂ, ∀ z ∈ S, AnalyticAt ℂ ψ (c z) ∧ ψ (c z) = f z := by
  choose P Q h using fun k => show ∃ P Q : MvPolynomial ι ℂ, ∀ z ∈ S, eval (c z) Q ≠ 0 ∧ f z k * eval (c z) Q = eval (c z) P from h k
  have a : ∀ (P : MvPolynomial ι ℂ) u, AnalyticAt ℂ (fun u => eval u P) u := fun P u => AnalyticOnNhd.eval_mvPolynomial P u trivial
  refine ⟨fun u k => eval u (P k) / eval u (Q k), fun z m => ⟨analyticAt_pi_iff.2 fun k => ?_, funext fun k => ?_⟩⟩
  exacts [(a (P k) (c z)).fun_div (a (Q k) (c z)) (h k z m).1, (eq_div_of_mul_eq (h k z m).1 (h k z m).2).symm]

section
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
  {R : Subalgebra ℂ (A → ℂ)} {f f' : A → E} {n : Type} [Fintype n] [DecidableEq n]
def w829812 (R : Subalgebra ℂ (A → ℂ)) (f : A → E) : Prop := ∀ φ : E →ₗ[ℂ] ℂ, (fun z => φ (f z)) ∈ R
theorem w829812.const (a : E) : w829812 R fun _ => a := fun φ => R.algebraMap_mem (φ a)
theorem w829812.add (h : w829812 R f) (h' : w829812 R f') : w829812 R fun z => f z + f' z := fun φ => by
  simp only [map_add]; exact R.add_mem (h φ) (h' φ)
theorem w829812.v957874 (h : w829812 R f) (L : E →ₗ[ℂ] F) : w829812 R fun z => L (f z) := fun φ => h (φ ∘ₗ L)
omit [DecidableEq n] in
theorem w829812.v072991 (b : Module.Basis n ℂ E) {g : A → F} (h : ∀ i, (fun z => b.repr (f z) i) ∈ R) (h' : w829812 R g) (L : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    w829812 R fun z => L (f z) (g z) := fun φ => by
  rw [show (fun z => φ (L (f z) (g z))) = ∑ i, (fun z => b.repr (f z) i) * fun z => φ (L (b i) (g z)) from funext fun z => by
    conv_lhs => rw [← b.sum_repr (f z)]
    simp [-Module.Basis.sum_repr]]
  exact sum_mem fun i _ => R.mul_mem (h i) (h' (φ ∘ₗ L (b i)))
theorem w829812.w747341 [FiniteDimensional ℂ E] {g : A → F} (h : w829812 R f) (h' : w829812 R g) (L : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    w829812 R fun z => L (f z) (g z) := .v072991 (Module.finBasis ℂ E) (fun i => h ((Module.finBasis ℂ E).coord i)) h' L
theorem w829812.v361912 {f : A → n → E} (h : ∀ i, w829812 R fun z => f z i) : w829812 R f := fun φ => by
  rw [show (fun z => φ (f z)) = ∑ i, fun z => φ (Pi.single i (f z i)) from funext fun z => by
    rw [Finset.sum_apply, ← map_sum, Finset.univ_sum_single]]
  exact sum_mem fun i _ => h i (φ ∘ₗ LinearMap.single ℂ (fun _ => E) i)
theorem w829812.v376620 {f : A → ℂ} (h : f ∈ R) : w829812 R f := fun φ => by
  rw [show (fun z => φ (f z)) = φ 1 • f from funext fun z => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul]; simp]
  exact R.smul_mem h _
theorem w835024 {M : A → Matrix n n ℂ} (h : ∀ i j, (fun z => M z i j) ∈ R) : (fun z => (M z).det) ∈ R := by
  rw [show (fun z => (M z).det) = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ i, fun z => M z (σ i) i from
    funext fun z => by simp [det_apply']]
  exact sum_mem fun σ _ => R.smul_mem (prod_mem fun i _ => h _ _) _
theorem w829812.solve {M : A → Matrix n n ℂ} {b η : A → n → ℂ} (h : w829812 (v343061 S c) M) (h' : w829812 (v343061 S c) b)
    (e : ∀ z ∈ S, (M z).det ≠ 0 ∧ M z *ᵥ η z = b z) : w829812 (v343061 S c) η := .v361912 fun i => .v376620 <|
  w636856 (h := fun z => ((M z).updateCol i (b z)).det) (w835024 fun j k => h (entryLinearMap ℂ ℂ j k))
    (w835024 fun j k => by
      simp only [updateCol_apply]
      split_ifs
      exacts [h' (LinearMap.proj j), h (entryLinearMap ℂ ℂ j k)]) fun z m => ⟨(e z m).1, by
    rw [← cramer_apply, ← (e z m).2, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl⟩
end

variable [Fintype ι] [Fintype κ]
theorem v532100 (p v : κ → ℂ) : HasDerivAt (fun t : ℂ => p + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add p
theorem w071764 (p v : κ → ℂ) : Tendsto (fun t : ℂ => p + t • v) (𝓝 0) (𝓝 p) := by
  simpa using (v532100 p v).continuousAt.tendsto
theorem v113546 {φ : (κ → ℂ) → ι → ℂ} {f : ℂ → κ → ℂ} {p v} (a : AnalyticAt ℂ φ p) (h : HasDerivAt f v 0) (e : f 0 = p) :
    HasDerivAt (fun t => φ (f t)) (fderiv ℂ φ p v) 0 := a.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h e.symm
theorem v762676 {φ : (κ → ℂ) → ι → ℂ} {ψ : (ι → ℂ) → κ → ℂ} {f : ℂ → κ → ℂ} {p v q} (a : AnalyticAt ℂ φ p) (b : AnalyticAt ℂ ψ q)
    (h : HasDerivAt f v 0) (e : f 0 = p) (e' : φ p = q) (s : ∀ᶠ t in 𝓝 0, f t = ψ (φ (f t))) : fderiv ℂ ψ q (fderiv ℂ φ p v) = v :=
  ((v113546 b (v113546 a h e) (e ▸ e')).congr_of_eventuallyEq s).unique h
theorem v674953 {W : Submodule ℂ (κ → ℂ)} {v} : v ∈ W ↔ ∀ l : (κ → ℂ) →L[ℂ] ℂ, (∀ w ∈ W, l w = 0) → l v = 0 :=
  ⟨fun h _ a => a v h, fun h => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).1 fun l a =>
    h (LinearMap.toContinuousLinearMap l) ((Submodule.mem_dualAnnihilator l).1 a)⟩
omit [Fintype ι] in
theorem v301926 (L : (κ → ℂ) →ₗ[ℂ] ι → ℂ) (W : Submodule ℂ (κ → ℂ)) :
    Module.finrank ℂ W = Module.finrank ℂ ↥(W ⊓ LinearMap.ker L) + Module.finrank ℂ (W.map L) := by
  rw [← (L.domRestrict W).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq, add_comm]
theorem w973555 {Ω : Set (κ → ℂ)} {β : (κ → ℂ) → A} {𝒳 : Set (Set A)} (o : IsOpen Ω) (k : IsPreconnected Ω) (n : 𝒳.Countable)
    (h : ∀ Z ∈ 𝒳, ∃ 𝓕 : Set ((κ → ℂ) → ℂ), (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f Ω) ∧ ∀ w ∈ Ω, β w ∈ Z ↔ ∀ f ∈ 𝓕, f w = 0)
    (e : ∃ w ∈ Ω, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) : ∃ Z ∈ 𝒳, β '' Ω ⊆ Z := by
  obtain ⟨w, m, e⟩ := e
  obtain ⟨O, s, o', m'⟩ := mem_nhds_iff.1 (e.and (o.mem_nhds m))
  choose! 𝓕 h h' using h
  have := dense_biUnion_interior_of_closed (f := fun Z => {u | u ∈ O → β u ∈ Z}) (fun Z a => ⟨isOpen_iff_mem_nhds.2 fun u b => by
      obtain ⟨b, b'⟩ := Classical.not_imp.1 b
      obtain ⟨f, b'⟩ := not_forall.1 (mt (h' Z a u (s b).2).2 b')
      obtain ⟨d, b'⟩ := Classical.not_imp.1 b'
      filter_upwards [o'.mem_nhds b, (h Z a f d u (s b).2).continuousAt.eventually_ne b'] with u' i j l
      exact j ((h' Z a u' (s i).2).1 (l i) f d)⟩) n (Set.eq_univ_of_forall fun u => by
      by_cases b : u ∈ O
      · obtain ⟨Z, a, d⟩ := (s b).1
        exact Set.mem_biUnion a fun _ => d
      · obtain ⟨Z, a, -⟩ := (s m').1
        exact Set.mem_biUnion a fun d => absurd d b)
  obtain ⟨u, b, d⟩ := this.inter_open_nonempty O o' ⟨w, m'⟩
  obtain ⟨Z, a, d⟩ := Set.mem_iUnion₂.1 d
  refine ⟨Z, a, Set.image_subset_iff.2 fun v i => (h' Z a v i).2 fun f j =>
    (h Z a f j).eqOn_zero_of_preconnected_of_eventuallyEq_zero k (s b).2 ?_ i⟩
  filter_upwards [o'.mem_nhds b, mem_interior_iff_mem_nhds.1 d] with u' i l
  exact (h' Z a u' (s i).2).1 (l i) f j

structure w013798 (S : Set A) (x : A) (c : A → ι → ℂ) (ch : A → κ → ℂ) (V₀ : Submodule ℂ (ι → ℂ)) (V : Submodule ℂ (κ → ℂ))
    (φ : (κ → ℂ) → ι → ℂ) : Prop where
  mem : x ∈ S
  zero : ch x = 0
  inj : S.InjOn ch
  w026007 : Convex ℝ (ch '' S)
  op : ∀ z ∈ S, ch z ∈ V ∧ ∀ᶠ v in 𝓝 (ch z), v ∈ V → v ∈ ch '' S
  w138748 : (∀ z ∈ S, c z ∈ V₀) ∧ ∀ᶠ u in 𝓝 (c x), u ∈ V₀ → u ∈ c '' S
  rat : w829812 (v343061 S c) ch
  w464246 : ∀ z ∈ S, AnalyticAt ℂ φ (ch z) ∧ φ (ch z) = c z
namespace w013798
variable {x : A} {ch : A → κ → ℂ} {V₀ V φ} (h : w013798 S x c ch V₀ V φ) {W : Submodule ℂ (κ → ℂ)}
include h
theorem v034202 : ∃ ψ : (ι → ℂ) → κ → ℂ, ∀ z ∈ S, AnalyticAt ℂ ψ (c z) ∧ ψ (c z) = ch z := w027559 fun k => h.rat (LinearMap.proj k)
theorem w617739 {z} (m : z ∈ S) {v} (a : v ∈ V) : ∀ᶠ t : ℂ in 𝓝 0, ch z + t • v ∈ ch '' S :=
  ((w071764 _ v).eventually (h.op z m).2).mono fun t b => b (V.add_mem (h.op z m).1 (V.smul_mem t a))
theorem le {W' : Submodule ℂ (κ → ℂ)} (w : W ≤ V) (e : ∀ z ∈ S, ch z ∈ W → ch z ∈ W') : W ≤ W' := fun v a => by
  obtain ⟨t, ⟨z, i, j⟩, n⟩ := (((h.w617739 h.mem (w a)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  rw [h.zero, zero_add] at j
  exact (W'.smul_mem_iff n).1 (j ▸ e z i (j ▸ W.smul_mem t a))
theorem w999990 {z} (m : z ∈ S) {v} (a : v ∈ V) (e : fderiv ℂ φ (ch z) v = 0) : v = 0 := by
  obtain ⟨ψ, p⟩ := h.v034202
  rw [← v762676 (h.w464246 z m).1 (p z m).1 (v532100 (ch z) v) (by simp) (h.w464246 z m).2 ((h.w617739 m a).mono fun t ⟨u, i, j⟩ => by
    rw [← j, (h.w464246 u i).2, (p u i).2]), e, map_zero]
theorem w667821 {m : ℕ} (w : W ≤ V) (r : Module.finrank ℂ W = m) : ∃ (Ω : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → A),
    IsOpen Ω ∧ Convex ℝ Ω ∧ 0 ∈ Ω ∧ Φ 0 = x ∧ Φ '' Ω = {z ∈ S | ch z ∈ W} ∧ AnalyticOnNhd ℂ (fun w => c (Φ w)) Ω ∧
    (∀ w ∈ Ω, Function.Injective (fderiv ℂ (fun w => c (Φ w)) w)) ∧
    ∃ b : Fin m → κ → ℂ, ∀ w, ∀ z ∈ S, (w ∈ Ω ∧ Φ w = z) ↔ ch z = ∑ i, w i • b i := by
  have := Nonempty.intro x
  let b := Module.finBasisOfFinrankEq ℂ W r
  let L := LinearMap.toContinuousLinearMap (W.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have l1 : ∀ u, L u ∈ W := fun u => (b.equivFun.symm u).2
  have o : IsOpen (L ⁻¹' (ch '' S)) := isOpen_iff_mem_nhds.2 fun u ⟨z, i, j⟩ =>
    ((L.continuous.tendsto' u _ j.symm).eventually (h.op z i).2).mono fun u' k => k (w (l1 u'))
  have k : ∀ u, ∀ z ∈ S, (u ∈ L ⁻¹' (ch '' S) ∧ Function.invFunOn ch S (L u) = z) ↔ ch z = L u := fun u z i =>
    ⟨fun ⟨j, e⟩ => e ▸ Function.invFunOn_eq j, fun e => ⟨⟨z, i, e⟩, e ▸ h.inj.leftInvOn_invFunOn i⟩⟩
  have w450000 := (k 0 x h.mem).2 (h.zero.trans L.map_zero.symm)
  have e : ∀ u ∈ L ⁻¹' (ch '' S), (fun u => φ (L u)) =ᶠ[𝓝 u] fun u => c (Function.invFunOn ch S (L u)) := fun u i =>
    mem_of_superset (o.mem_nhds i) fun u' j => ((congrArg φ (Function.invFunOn_eq j)).symm.trans
      (h.w464246 _ (Function.invFunOn_mem j)).2 :)
  refine ⟨_, fun u => Function.invFunOn ch S (L u), o, h.w026007.linear_preimage (L.toLinearMap.restrictScalars ℝ), w450000.1, w450000.2,
    Set.ext fun z => ⟨fun ⟨u, j⟩ => ?_, fun ⟨i, j⟩ => ⟨b.equivFun ⟨_, j⟩, (k _ z i).2 (by simp [L])⟩⟩,
    fun u i => .congr ?_ (e u i), fun u i => ?_, fun i => b i, fun u z i => (k u z i).trans (by simp [L])⟩
  · have i : z ∈ S := j.2.subst (motive := (· ∈ S)) (Function.invFunOn_mem j.1)
    exact ⟨i, (k u z i).1 j ▸ l1 u⟩
  · obtain ⟨z, i, j⟩ := i
    exact (h.w464246 z i).1.comp_of_eq (L.analyticAt u) j.symm
  · rw [← (e u i).fderiv_eq]
    obtain ⟨z, i, j⟩ := i
    have d : HasFDerivAt φ (fderiv ℂ φ (ch z)) (L u) := j ▸ (h.w464246 z i).1.differentiableAt.hasFDerivAt
    rw [show fderiv ℂ (fun u => φ (L u)) u = _ from (d.comp u L.hasFDerivAt).fderiv]
    exact (injective_iff_map_eq_zero _).2 fun v e => b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (h.w999990 i (w (l1 v)) e))
theorem v833398 (w : W ≤ V) : Submodule.span ℂ {Δ | ∃ β : ℂ → A, β 0 = x ∧ (∀ᶠ t in 𝓝 0, β t ∈ {z ∈ S | ch z ∈ W}) ∧
    HasDerivAt (fun t => c (β t)) Δ 0} = W.map (fderiv ℂ φ (ch x)).toLinearMap := by
  have := Nonempty.intro x
  obtain ⟨ψ, p⟩ := h.v034202
  refine le_antisymm (Submodule.span_le.2 fun Δ ⟨β, a, b, d⟩ => ⟨fderiv ℂ ψ (c x) Δ, v674953.2 fun l e => ?_, ?_⟩)
    (Submodule.map_le_iff_le_comap.2 fun v a => Submodule.subset_span ⟨fun t => Function.invFunOn ch S (ch x + t • v), ?_, ?_, ?_⟩)
  · exact (l.hasFDerivAt.comp_hasDerivAt 0 (v113546 (p x h.mem).1 d (congrArg c a))).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (b.mono fun t i => e _ ((p _ i.1).2.symm.subst (motive := (· ∈ W)) i.2)))
  · exact v762676 (p x h.mem).1 (h.w464246 x h.mem).1 d (congrArg c a) (p x h.mem).2 (b.mono fun t i => by rw [(p _ i.1).2, (h.w464246 _ i.1).2])
  · simpa using h.inj.leftInvOn_invFunOn h.mem
  · exact (h.w617739 h.mem (w a)).mono fun t i => ⟨Function.invFunOn_mem i, by
      rw [Function.invFunOn_eq i, h.zero, zero_add]; exact W.smul_mem t a⟩
  · exact (v113546 (h.w464246 x h.mem).1 (v532100 (ch x) v) (by simp)).congr_of_eventuallyEq ((h.w617739 h.mem (w a)).mono fun t i =>
      (h.w464246 _ (Function.invFunOn_mem i)).2.symm.trans (congrArg φ (Function.invFunOn_eq i)))
theorem w228561 {Δ} (e : ∀ P : MvPolynomial ι ℂ, (∀ z ∈ S, ch z ∈ W → eval (c z) P = 0) →
    deriv (fun t : ℂ => eval (c x + t • Δ) P) 0 = 0) : Δ ∈ W.map (fderiv ℂ φ (ch x)).toLinearMap := by
  classical
  obtain ⟨ψ, p⟩ := h.v034202
  have v : Δ ∈ V₀ := v674953.2 fun l a => by
    have i : ∀ u, eval u (∑ i, X i * C (l (Pi.single i 1))) = l u := fun u => by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp
    have := e _ fun z m _ => (i _).trans (a _ (h.w138748.1 z m))
    simp only [i] at this
    exact (l.hasFDerivAt.comp_hasDerivAt 0 (v532100 (c x) Δ)).deriv.symm.trans this
  have r : ∀ᶠ t : ℂ in 𝓝 0, c x + t • Δ ∈ c '' S :=
    ((w071764 _ Δ).eventually h.w138748.2).mono fun t b => b (V₀.add_mem (h.w138748.1 x h.mem) (V₀.smul_mem t v))
  refine ⟨fderiv ℂ ψ (c x) Δ, v674953.2 fun l a => ?_, v762676 (p x h.mem).1 (h.w464246 x h.mem).1 (v532100 (c x) Δ) (by simp) (p x h.mem).2
    (r.mono fun t ⟨u, i, j⟩ => by rw [← j, (p u i).2, (h.w464246 u i).2])⟩
  obtain ⟨P, Q, q⟩ := h.rat l.toLinearMap
  have d := ((l.hasFDerivAt.comp_hasDerivAt 0 (v113546 (p x h.mem).1 (v532100 (c x) Δ) (by simp))).mul
    ((AnalyticOnNhd.eval_mvPolynomial Q _ trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (v532100 (c x) Δ))).congr_of_eventuallyEq
      (f₁ := fun t => eval (c x + t • Δ) P) (r.mono fun t ⟨u, i, j⟩ => by
        simp only [Pi.mul_apply, Function.comp_apply, ← j, (p u i).2]; exact (q u i).2.symm)
  have := d.deriv.symm.trans (e P fun z m i => (q z m).2.symm.trans (mul_eq_zero_of_left (a _ i) _))
  simpa [(p x h.mem).2, h.zero, (q x h.mem).1] using this
theorem w499379 {σ : Type} [Fintype σ] {Ω : Set (σ → ℂ)} {β : (σ → ℂ) → A} (a : AnalyticOnNhd ℂ (fun w => c (β w)) Ω)
    (b : β '' Ω ⊆ S) : ∃ 𝓕 : Set ((σ → ℂ) → ℂ), (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f Ω) ∧
      ∀ w ∈ Ω, β w ∈ {z ∈ S | ch z ∈ W} ↔ ∀ f ∈ 𝓕, f w = 0 := by
  obtain ⟨ψ, p⟩ := h.v034202
  refine ⟨(fun (l : (κ → ℂ) →L[ℂ] ℂ) w => l (ψ (c (β w)))) '' {l | ∀ w ∈ W, l w = 0}, Set.forall_mem_image.2 fun l _ w m =>
    (l.analyticAt _).comp ((p _ (b ⟨w, m, rfl⟩)).1.comp (f := fun w => c (β w)) (a w m)), fun w m => ?_⟩
  simp only [Set.forall_mem_image, (p _ (b ⟨w, m, rfl⟩)).2]
  exact (and_iff_right (b ⟨w, m, rfl⟩)).trans v674953
end w013798
end w175273.w129794
