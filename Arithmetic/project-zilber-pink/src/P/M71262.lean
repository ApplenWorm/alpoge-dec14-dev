import P.M64320

set_option autoImplicit false
noncomputable section
namespace w399838.w891328.w027281
open MvPolynomial Function Finset Filter Topology
open scoped ContDiff
variable {κ μ : Type} [Fintype μ] {N : ℕ} {Φ : MvPolynomial (κ ⊕ Option μ) ℂ} {x : κ → ℂ} {u : Fin N → μ → ℂ}
theorem w691979 {ι : Type} [Finite ι] {w : ι → μ → ℂ} (h : ∀ i, w i ≠ 0) : ∃ t, ∀ i, t ⬝ᵥ w i ≠ 0 := by
  classical
  exact (Module.Dual.exists_forall_ne_zero_of_forall_exists (fun i => dotProductBilin ℂ ℂ (w i)) fun i => (ne_iff.1 (h i)).elim
    fun a z => ⟨Pi.single a 1, (dotProduct_single_one _ _).trans_ne z⟩).imp fun t u i => (dotProduct_comm _ _).trans_ne (u i)
theorem v485831 (h : w682678 Φ x u) (v : μ → ℂ) : (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = u q :=
  ⟨fun a => by_contra fun n => let ⟨t, b⟩ := w691979 (w := fun q => v - u q) fun q z => n ⟨q, sub_eq_zero.1 z⟩
    prod_ne_zero_iff.2 (fun q _ => (dotProduct_sub t v (u q)).symm.trans_ne (b q)) ((h _ t).symm.trans (a t)),
    fun ⟨q, e⟩ t => (h _ t).trans (prod_eq_zero (mem_univ q) (by rw [e, sub_self]))⟩
theorem w078086 (h : w682678 Φ x u) (e : Equiv.Perm (Fin N)) : w682678 Φ x (u ∘ e) := fun t₀ t =>
  (h t₀ t).trans (Equiv.prod_comp e fun q => t₀ - t ⬝ᵥ u q).symm
omit [Fintype μ] in
theorem w111951 (T : Option μ → ℂ) : eval T (aeval (Sum.elim (C ∘ x) X) Φ) = eval (Sum.elim x T) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o h => simp only [map_mul, h]; cases o <;> simp
omit [Fintype μ] in
theorem w576575 (o : Option μ) : aeval (Sum.elim (C ∘ x) X) (pderiv (.inr o) Φ) =
    pderiv o (aeval (Sum.elim (C ∘ x) X) Φ : MvPolynomial (Option μ) ℂ) := by
  classical
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q h =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, h]
    cases q <;> simp [Pi.single_apply]
theorem w107538 : w951829 := fun κ μ _ N Φ x u h => by
  classical
  refine ⟨v485831 h, fun i => ⟨?_, fun u' => ⟨fun h' => ?_, fun ⟨e, a⟩ => a ▸ w078086 h e⟩⟩, fun t q => ?_⟩
  · obtain ⟨t, b⟩ := w691979 (w := fun p : {p : Fin N × Fin N // p.1 ≠ p.2} => u p.1.1 - u p.1.2) fun p z => p.2 (i (sub_eq_zero.1 z))
    exact ⟨t, fun p p' e => by_contra fun n => b ⟨(p, p'), n⟩ ((dotProduct_sub _ _ _).trans (sub_eq_zero.2 e))⟩
  · choose f hf using fun q => (v485831 h' (u q)).1 ((v485831 h (u q)).2 ⟨q, rfl⟩)
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun a b e => i ((hf a).trans ((congrArg u' e).trans (hf b).symm)))
    exact ⟨e.symm, funext fun q => ((hf (e.symm q)).trans (congrArg u' (e.apply_symm_apply q))).symm⟩
  obtain ⟨L, hL⟩ : ∃ L : Fin N → MvPolynomial (Option μ) ℂ, ∀ q, L q = X none - ∑ a, C (u q a) * X (some a) := ⟨_, fun _ => rfl⟩
  have eL : ∀ T q, eval T (L q) = T none - (fun a => T (some a)) ⬝ᵥ u q := fun T q => by simp [hL, dotProduct, mul_comm]
  have e : aeval (Sum.elim (C ∘ x) X) Φ = L q * ∏ p ∈ univ.erase q, L p := MvPolynomial.funext fun T => by
    rw [w111951, mul_prod_erase _ _ (mem_univ q), map_prod, prod_congr rfl fun p _ => eL T p, ← h]
    exact congrArg (fun z => eval (Sum.elim x z) Φ) (funext fun o => by cases o <;> rfl)
  have k : ∀ o c, pderiv o (L q) = C c → ev (pderiv (.inr o) Φ) x (t ⬝ᵥ u q) t = c * ∏ p ∈ univ.erase q, (t ⬝ᵥ u q - t ⬝ᵥ u p) :=
    fun o c a => by
      rw [ev, ← w111951, w576575, e, pderiv_mul, a, map_add, map_mul, map_mul, eval_C, map_prod, prod_congr rfl fun p _ => eL _ p, eL]
      exact (congrArg _ (mul_eq_zero_of_left (sub_self _) _)).trans (add_zero _)
  have w450000 := (k none 1 (by simp [hL])).trans (one_mul _)
  exact ⟨w450000, fun a => by rw [w450000, k (some a) (-u q a) (by simp [hL, Pi.single_apply]), neg_mul]⟩

theorem w022064 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {F : E × ℂ → ℂ} {w : E} {l c : ℂ}
    (a : AnalyticAt ℂ F (w, l)) (d : HasDerivAt (fun s => F (w, s)) c l) (c0 : c ≠ 0) :
    ∃ g, AnalyticAt ℂ g w ∧ g w = l ∧ ∀ᶠ v in 𝓝 w, F (v, g v) = F (w, l) := by
  have c1 : ContDiffAt ℂ ω F (w, l) := a.contDiffAt
  have i : (fderiv ℂ F (w, l) ∘L .inr ℂ E ℂ).IsInvertible :=
    ⟨_, (d.hasFDerivAt_equiv c0).unique (a.differentiableAt.hasFDerivAt.comp l (hasFDerivAt_prodMk_right w l))⟩
  have n : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨_, (c1.contDiffAt_implicitFunction n i).analyticAt, c1.implicitFunction_apply_self n i, c1.eventually_apply_implicitFunction n i⟩
theorem val (h : w682678 Φ x u) {t : μ → ℂ} (i : Injective fun q => t ⬝ᵥ u q) (p : Fin N) : ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u p) t ≠ 0 ∧
    ∀ a, -ev (pderiv (.inr (some a)) Φ) x (t ⬝ᵥ u p) t / ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u p) t = u p a := by
  obtain ⟨a, b⟩ := (w107538 _ _ _ _ _ _ h).2.2 t p
  have n := a.trans_ne (prod_ne_zero_iff.2 fun q m z => ne_of_mem_erase m (i (sub_eq_zero.1 z)).symm)
  exact ⟨n, fun c => by rw [b, neg_neg, mul_div_cancel_right₀ _ n]⟩
theorem w464246 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] {z : E} {f : E → κ → ℂ} {g : E → ℂ} (a : AnalyticAt ℂ f z)
    (b : AnalyticAt ℂ g z) (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (t : μ → ℂ) : AnalyticAt ℂ (fun z => ev Φ (f z) (g z) t) z :=
  AnalyticAt.aeval_mvPolynomial (f := fun z => Sum.elim (f z) fun o : Option μ => o.elim (g z) t)
    (Sum.rec (analyticAt_pi_iff.1 a) (Option.rec b fun _ => analyticAt_const)) Φ
theorem w766155 {E V : Type} [TopologicalSpace E] [TopologicalSpace V] [T2Space V] {g : Fin N → E → V} {w : E}
    (c : ∀ q, ContinuousAt (g q) w) (i : Injective (g · w)) : ∀ᶠ v in 𝓝 w, Injective (g · v) :=
  (eventually_all.2 fun p : {p : Fin N × Fin N // p.1 ≠ p.2} => ((c p.1.1).prodMk (c p.1.2)).eventually
    (isClosed_diagonal.isOpen_compl.mem_nhds fun e => p.2 (i e))).mono fun _ h p p' e => by_contra fun n => h ⟨(p, p'), n⟩ e
theorem v807956 : w025473 := fun e κ μ _ _ N Φ x w u₀ a h i ex => by
  classical
  obtain ⟨t, w109547⟩ := ((w107538 _ _ _ _ _ _ h).2.1 i).1
  choose g g1 g2 w731638 using fun q => w022064 (F := fun z => ev Φ (x z.1) z.2 t) (w := w) (l := t ⬝ᵥ u₀ q)
    (w464246 (a.comp_of_eq analyticAt_fst rfl) analyticAt_snd Φ t)
    ((((hasDerivAt_id' (t ⬝ᵥ u₀ q)).sub_const (t ⬝ᵥ u₀ q)).fun_mul (show DifferentiableAt ℂ
      (fun s => ∏ p ∈ univ.erase q, (s - t ⬝ᵥ u₀ p)) (t ⬝ᵥ u₀ q) by fun_prop).hasDerivAt).congr_of_eventuallyEq (.of_forall fun s =>
        (h s t).trans (mul_prod_erase univ (fun p => s - t ⬝ᵥ u₀ p) (mem_univ q)).symm)) (by
      rw [sub_self, zero_mul, add_zero, one_mul, ← ((w107538 _ _ _ _ _ _ h).2.2 t q).1]; exact (val h w109547 q).1)
  refine ⟨fun v q c => -ev (pderiv (.inr (some c)) Φ) (x v) (g q v) t / ev (pderiv (.inr none) Φ) (x v) (g q v) t,
    analyticAt_pi_iff.2 fun q => analyticAt_pi_iff.2 fun c => (w464246 a (g1 q) _ t).neg.div (w464246 a (g1 q) _ t) (by rw [g2]; exact (val h w109547 q).1),
    funext fun q => funext fun c => by beta_reduce; rw [g2]; exact (val h w109547 q).2 c, ?_⟩
  filter_upwards [ex, eventually_all.2 w731638, w766155 (fun q => (g1 q).continuousAt) (by simpa only [g2] using w109547)] with v ⟨u', h'⟩ z gi
  choose f _ hf using fun q => prod_eq_zero_iff.1 ((h' (g q v) t).symm.trans ((z q).trans ((v485831 h _).2 ⟨q, rfl⟩ t)))
  simp only [sub_eq_zero] at hf
  have h2 := w078086 h' (Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun p p' e => gi (by simp only [hf, e])))
  have gj : Injective fun q => t ⬝ᵥ u' (f q) := by simpa only [hf] using gi
  exact (congrArg (w682678 Φ (x v)) (funext fun q => funext fun c => by beta_reduce; rw [hf]; exact (val h2 (t := t) gj q).2 c)).mpr h2

end w399838.w891328.w027281
