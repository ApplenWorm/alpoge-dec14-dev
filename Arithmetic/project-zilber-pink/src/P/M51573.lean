import P.M48262

set_option autoImplicit false
noncomputable section
namespace w581521.G
open MvPolynomial Filter Topology

section
variable {K τ : Type} [CommRing K] [Algebra K ℂ]

theorem v113546 {γ : ℂ → τ → ℂ} {s : ℂ} (Δ : Derivation K (MvPolynomial τ K) (MvPolynomial τ K))
    (h : ∀ i, HasDerivAt (fun s => γ s i) (aeval (γ s) (Δ (X i))) s) (f : MvPolynomial τ K) :
    HasDerivAt (fun s => aeval (γ s) f) (aeval (γ s) (Δ f)) s := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C, derivation_C, map_zero] using hasDerivAt_const s (algebraMap K ℂ a)
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, aeval_X]
    exact (hp.fun_mul (h i)).congr_deriv (by ring)

theorem w332353 {μ : Type} [Fintype μ] {γ : ℂ → τ → ℂ} {s : ℂ} (D : μ → Derivation K (MvPolynomial τ K) (MvPolynomial τ K))
    (c : μ → ℂ) (h : ∀ i, HasDerivAt (fun s => γ s i) (∑ k, c k * aeval (γ s) (D k (X i))) s) (f : MvPolynomial τ K) :
    HasDerivAt (fun s => aeval (γ s) f) (∑ k, c k * aeval (γ s) (D k f)) s := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C, derivation_C, map_zero, mul_zero, Finset.sum_const_zero] using hasDerivAt_const s (algebraMap K ℂ a)
  | add p q hp hq => simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, aeval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem w324956 {γ : ℂ → τ → ℂ} (Δ : Derivation K (MvPolynomial τ K) (MvPolynomial τ K))
    (h : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, HasDerivAt (fun s => γ s i) (aeval (γ s) (Δ (X i))) s) (f : MvPolynomial τ K) :
    (∀ᶠ s in 𝓝 (0 : ℂ), aeval (γ s) f = 0) ↔ ∀ k, aeval (γ 0) (Δ^[k] f) = 0 := by
  have it : ∀ k, iteratedDeriv k (fun s => aeval (γ s) f) =ᶠ[𝓝 0] fun s => aeval (γ s) (Δ^[k] f) := fun k => by
    induction k with
    | zero => exact EventuallyEq.rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, Function.iterate_succ_apply']
      exact ih.deriv.trans (h.mono fun s hs => (v113546 Δ hs _).deriv)
  have w464246 : AnalyticAt ℂ (fun s => aeval (γ s) f) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (h.mono fun s hs => (v113546 Δ hs f).differentiableAt)
  rw [← analyticOrderAt_eq_top, ENat.eq_top_iff_forall_ge]
  simp only [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero w464246, fun k => (it k).eq_of_nhds]
  exact ⟨fun u k => u (k + 1) k k.lt_succ_self, fun u _ k _ => u k⟩

theorem w007236 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : E → τ → ℂ} {s : E}
    (h : ∀ i, AnalyticAt ℂ (fun s => γ s i) s) (f : MvPolynomial τ K) : AnalyticAt ℂ (fun s => aeval (γ s) f) s := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticAt_const
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, aeval_X] using hp.fun_mul (h i)
end

theorem w571496 {R ρ μ : Type} [CommRing R] [IsDomain R] [Fintype ρ] [Fintype μ] (A : μ → ρ → R) (b : ρ → R)
    (h : ∀ r : ρ → R, (∀ k, ∑ i, r i * A k i = 0) → ∑ i, r i * b i = 0) :
    ∃ (d : R) (c : μ → R), d ≠ 0 ∧ ∀ i, ∑ k, c k * A k i = d * b i := by
  classical
  have inj := IsFractionRing.injective R (FractionRing R)
  have cl : ∀ {ν : Type} [Fintype ν] (x : ν → FractionRing R), ∃ (d : R) (y : ν → R), d ≠ 0 ∧
      ∀ i, algebraMap R _ (y i) = algebraMap R _ d * x i := fun x => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
    choose y hy using hd
    exact ⟨d, y, nonZeroDivisors.ne_zero d.2, fun i => (hy i).trans (Algebra.smul_def _ _)⟩
  have m : (fun i => algebraMap R (FractionRing R) (b i)) ∈
      Submodule.span (FractionRing R) (Set.range fun k i => algebraMap R (FractionRing R) (A k i)) := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro l hl
    obtain ⟨d, r, d0, hr⟩ := cl fun i => l fun j => if i = j then 1 else 0
    have e : ∀ v : ρ → R, algebraMap R _ (∑ i, r i * v i) = algebraMap R _ d * l fun i => algebraMap R _ (v i) := fun v => by
      rw [l.pi_apply_eq_sum_univ, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hr, smul_eq_mul]; ring
    have := e b
    rw [h r fun k => inj (by
      rw [e, (Submodule.mem_dualAnnihilator l).1 hl _ (Submodule.subset_span ⟨k, rfl⟩), mul_zero, map_zero]), map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left ((map_ne_zero_iff _ inj).2 d0)
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
  obtain ⟨d, c, d0, hc⟩ := cl x
  refine ⟨d, c, d0, fun i => inj ?_⟩
  rw [map_mul, ← congrFun hx i, Finset.sum_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hc, mul_assoc]; rfl

theorem v602423 (aut : w810138.F.w781405) (K : Subfield ℂ) (hK : Countable K) (R : Type) [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] : ∃ ι : R →ₐ[K] ℂ, Function.Injective ι := by
  obtain ⟨s, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg K R
  obtain ⟨t, ht⟩ := (aut K hK).2 s
  let _ := g.toRingHom.toAlgebra
  let _ := (aeval t : MvPolynomial (Fin s) K →ₐ[K] ℂ).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) R := ⟨g2⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) R := (faithfulSMul_iff_algebraMap_injective _ _).2 g1
  have : FaithfulSMul (MvPolynomial (Fin s) K) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  let ψ : R →ₐ[MvPolynomial (Fin s) K] ℂ := IsAlgClosed.lift
  refine ⟨⟨ψ.toRingHom, fun a => ((congrArg ψ (g.commutes a).symm).trans (ψ.commutes _)).trans ((aeval t).commutes a)⟩,
    (RingHom.injective_iff_ker_eq_bot ψ.toRingHom).2 (Ideal.eq_bot_of_comap_eq_bot (R := MvPolynomial (Fin s) K) ?_)⟩
  exact eq_bot_iff.2 fun x hx => ht (((ψ.commutes x).symm.trans hx).trans (map_zero _).symm)

theorem w455979 {ν : Type} [Countable ν] (f : ν → ℂ → ℂ) (h : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 1)) :
    ∃ t₀ ∈ Metric.ball (0 : ℂ) 1, ∀ i, f i t₀ = 0 → ∀ t ∈ Metric.ball (0 : ℂ) 1, f i t = 0 := by
  have : LocallyCompactSpace (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.locallyCompactSpace
  have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
  obtain ⟨t, ht⟩ := (dense_iInter_of_isOpen (f := fun i : {i // ¬ ∀ t ∈ Metric.ball (0 : ℂ) 1, f i t = 0} =>
    {t : Metric.ball (0 : ℂ) 1 | f i.1 t ≠ 0}) (fun i => isOpen_ne_fun (h i.1).continuousOn.restrict continuous_const)
    fun i => dense_iff_inter_open.2 fun O o ⟨x, hx⟩ => by_contra fun n => i.2 ((h i.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected x.2 (mem_of_superset ((Metric.isOpen_ball.isOpenMap_subtype_val O o).mem_nhds
        ⟨x, hx, rfl⟩) fun _ ⟨y, u, e⟩ => e ▸ by_contra fun v => n ⟨y, u, v⟩))).nonempty
  exact ⟨t, t.2, fun i e => by_contra fun n => Set.mem_iInter.1 ht ⟨i, n⟩ e⟩

theorem w596545 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (o : IsOpen U) (c : IsPreconnected U)
    {f g : E → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (h : ∀ x ∈ U, f x * g x = 0) :
    (∀ x ∈ U, f x = 0) ∨ ∀ x ∈ U, g x = 0 := or_iff_not_imp_right.2 fun n => by
  obtain ⟨x, hx, u⟩ : ∃ x ∈ U, g x ≠ 0 := by simpa using n
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero c hx ((((hg x hx).continuousAt.eventually_ne u).and
    (o.mem_nhds hx)).mono fun y v => (mul_eq_zero.1 (h y v.2)).resolve_right v.1)

theorem w731288 {K τ α T : Type} [Field K] [Algebra K ℂ] [Finite τ] (I : Ideal (MvPolynomial τ K)) {F : Filter α}
    {z : α → T → τ → ℂ} (h : ∀ f ∈ I, ∀ᶠ x in F, ∀ t, aeval (z x t) f = 0) : ∀ᶠ x in F, ∀ t, ∀ f ∈ I, aeval (z x t) f = 0 := by
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian I
  exact ((eventually_all_finset S).2 fun f u => h f (Submodule.subset_span u)).mono fun x u t f v =>
    (Ideal.span_le (I := RingHom.ker (aeval (z x t)))).2 (fun f v => u f v t) v

theorem w361913 (E : Type) [Field E] [Algebra E ℂ] [Countable E] {s : Set ℂ} (hs : s.Countable) :
    Countable (IntermediateField.adjoin E s) := Cardinal.mk_le_aleph0_iff.1
  ((IntermediateField.cardinalMk_adjoin_le E s).trans (max_le (max_le Cardinal.mk_le_aleph0 hs.le_aleph0) le_rfl))

theorem w072893 {κ : Type} [Fintype κ] (f : ℂ → κ → ℂ) : w810138.w890648 (Fintype.card κ) f := fun j => by
  obtain ⟨a, a', u, v⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  exact ⟨X a - X a', sub_ne_zero.2 (X_injective.ne u), fun t _ => by simp [v]⟩

theorem v857391 {κ : Type} [Fintype κ] (f : ℂ → κ → ℂ) : ∃ (b : ℕ) (i : Fin b → κ), w810138.w890648 b f ∧ ∀ P : MvPolynomial (Fin b) ℂ,
    (∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun a => f t (i a)) P = 0) → P = 0 := by
  classical
  have ex : ∃ b, w810138.w890648 b f := ⟨_, w072893 f⟩
  have h1 := Nat.find_spec ex
  have h2 := fun m => Nat.find_min ex (m := m)
  generalize Nat.find ex = b at h1 h2
  cases b with
  | zero => exact ⟨0, Fin.elim0, h1, fun P u => MvPolynomial.funext fun x =>
      (congrArg (eval · P) (Subsingleton.elim _ _)).trans ((u 0 (Metric.mem_ball_self one_pos)).trans (map_zero _).symm)⟩
  | succ b =>
    obtain ⟨i, u⟩ := not_forall.1 (h2 b b.lt_succ_self)
    exact ⟨b + 1, i, h1, fun P v => by_contra fun n => u ⟨P, n, v⟩⟩

theorem v094498 {w : ℕ} {d : (Fin w → ℂ) → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ) (d0 : ∃ t, d t ≠ 0) (p : Fin (w + 1) → ℂ)
    (g : MvPolynomial (Fin (w + 1)) ℂ) (h : ∀ t, ∃ ψ : ℂ → ℂ, ψ 0 = 0 ∧ HasDerivAt ψ (d t) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun i => p i + (Fin.cons 1 t : Fin (w + 1) → ℂ) i * ψ s) g = 0) : g = 0 := by
  have c : ∀ (t : Fin w → ℂ) i, AnalyticAt ℂ (fun t : Fin w → ℂ => (Fin.cons 1 t : Fin (w + 1) → ℂ) i) t := fun t i => by
    refine Fin.cases ?_ (fun i => ?_) i
    exacts [analyticAt_const, analyticAt_pi_iff.1 analyticAt_id i]
  have a : ∀ r t, aeval (fun i => p i + (Fin.cons 1 t : Fin (w + 1) → ℂ) i * r) g = 0 := fun r t =>
    (w596545 (g := fun t => aeval (fun i => p i + (Fin.cons 1 t : Fin (w + 1) → ℂ) i * r) g) isOpen_univ isPreconnected_univ hd
      (fun t _ => w007236 (γ := fun t i => p i + (Fin.cons 1 t : Fin (w + 1) → ℂ) i * r)
        (fun i => analyticAt_const.add ((c t i).mul analyticAt_const)) g) fun t _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      obtain ⟨ψ, u1, w780697, w991243⟩ := h t
      exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (U := Set.univ)
        (f := fun r => aeval (fun i => p i + (Fin.cons 1 t : Fin (w + 1) → ℂ) i * r) g)
        (fun r _ => w007236 (γ := fun r i => p i + (Fin.cons 1 t : Fin (w + 1) → ℂ) i * r)
          (fun i => analyticAt_const.add (analyticAt_const.mul analyticAt_id)) g) isPreconnected_univ
        (Set.mem_univ (ψ 0)) ((w780697.tendsto_nhdsNE n).frequently (w991243.filter_mono nhdsWithin_le_nhds).frequently)
        (Set.mem_univ r))).resolve_left (fun u => d0.elim fun t v => v (u t trivial)) t trivial
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := (X 0 - C (p 0)) * g) fun y => ?_)).resolve_left fun e => ?_
  · rw [map_mul, map_zero, map_sub, eval_X, eval_C]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => Eq.trans (congrArg (eval · g) (funext fun i => ?_))
      (a (y 0 - p 0) fun i => (y i.succ - p i.succ) / (y 0 - p 0)))
    exact Fin.cases (by simp) (fun i => by rw [Fin.cons_succ, div_mul_cancel₀ _ n, add_sub_cancel]) i
  · simpa using congrArg (eval fun _ => p 0 + 1) e

end w581521.G
