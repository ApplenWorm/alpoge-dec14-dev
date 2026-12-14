import P.M28162
import P.M34023

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.C
open Filter Topology Polynomial w920401

theorem v616128 {K : Type} [Field K] [Algebra ℝ K] (t : K) (a : Fin 2 → K) (H : Fin 2 → ℝ[X][X])
    (h : ∀ i, (¬ ∀ j, aeval t ((H i).coeff j) = 0) ∧ ∑ j ∈ (H i).support, aeval t ((H i).coeff j) * a i ^ j = 0) :
    ¬ AlgebraicIndependent ℝ a := fun hi => by
  have h2 := (AlgebraicIndependent.matroid_indep_iff.2 hi.to_subtype_range).encard_le_eRk_of_subset
    (X := (AlgebraicIndependent.matroid ℝ K).closure {t}) (by
      rintro _ ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      refine ⟨(H i).map ((aeval t).codRestrict _ fun _ => aeval_mem_adjoin_singleton ℝ _).toRingHom,
        fun e => (h i).1 fun j => congrArg Subtype.val ((coeff_map _ j).symm.trans (congrArg (coeff · j) e)), ?_⟩
      rw [aeval_def, eval₂_map, eval₂_eq_sum]
      exact (h i).2)
  rw [Matroid.eRk_closure_eq] at h2
  simpa using hi.injective.encard_range.ge.trans (h2.trans ((Matroid.eRk_le_encard _ _).trans_eq (Set.encard_singleton _)))

theorem elim {α : Type} (U : Ultrafilter α) (t : α → ℝ) (a : α → Fin 2 → ℝ) (H : Fin 2 → ℝ[X][X])
    (h : ∀ i, ∀ᶠ n in U, (H i).map (evalRingHom (t n)) ≠ 0 ∧ (H i).evalEval (t n) (a n i) = 0) :
    ∃ R : MvPolynomial (Fin 2) ℂ, R ≠ 0 ∧ ∀ᶠ n in U, MvPolynomial.eval (fun i => (a n i : ℂ)) R = 0 := by
  obtain ⟨K, _, _, π, z⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (π : (α → ℝ) →ₐ[ℝ] K),
      ∀ f, π f = 0 ↔ ∀ᶠ n in U, f n = 0 := by
    let _ : Algebra ℝ (Germ (U : Filter α) ℝ) := ((Germ.coeRingHom _).comp (Pi.constRingHom α ℝ)).toAlgebra
    exact ⟨Germ (U : Filter α) ℝ, inferInstance, _, { Germ.coeRingHom _ with commutes' := fun _ => rfl },
      fun f => Germ.coe_eq⟩
  have h1 := v616128 (π t) (fun i => π fun n => a n i) H fun i => by
    simp only [aeval_algHom_apply, ← map_pow, ← map_mul, ← map_sum, z]
    refine ⟨fun e => ?_, (h i).mono fun n c => Eq.trans ?_ c.2⟩
    · obtain ⟨n, c1, c2⟩ := ((h i).and ((eventually_all_finset (H i).support).2 fun j _ => e j)).exists
      refine c1.1 (Polynomial.ext fun j => (coeff_map _ _).trans ?_)
      by_cases hj : j ∈ (H i).support
      exacts [by simpa [aeval_fn_apply] using c2 j hj, by simp [notMem_support_iff.1 hj]]
    · rw [← eval₂_evalRingHom, eval₂_eq_sum]
      simp [Polynomial.sum, aeval_fn_apply]
  rw [algebraicIndependent_iff] at h1
  push Not at h1
  obtain ⟨R, r1, r2⟩ := h1
  rw [← MvPolynomial.comp_aeval_apply, z] at r1
  refine ⟨R.map (algebraMap ℝ ℂ), (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective)).2 r2,
    r1.mono fun n c => ?_⟩
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact (MvPolynomial.comp_aeval_apply (fun i n => a n i) (Complex.ofRealAm.comp (Pi.evalAlgHom ℝ (fun _ => ℝ) n))
    R).symm.trans (congrArg Complex.ofReal c)

theorem w145791 {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (fun i => s * x i) P = s ^ k * MvPolynomial.eval x P := by
  simp only [MvPolynomial.eval_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun d hd => by rw [← h.degree_eq_sum_deg_support hd, mul_left_comm]

theorem w446852 {σ : Type} [Finite σ] (𝒢 : Set (MvPolynomial σ ℂ)) : ∃ F : Finset (MvPolynomial σ ℂ), ↑F ⊆ 𝒢 ∧
    ∀ x, (∀ n : F, MvPolynomial.eval x n.1 = 0) → ∀ P ∈ 𝒢, MvPolynomial.eval x P = 0 := by
  obtain ⟨F, a, b⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒢).1 (IsNoetherian.noetherian (Ideal.span 𝒢))
  exact ⟨F, a, fun x h _ hP => (Submodule.span_le (p := RingHom.ker (MvPolynomial.eval x))).2 (fun P hP => h ⟨P, hP⟩)
    (b.le (Submodule.subset_span hP))⟩

theorem v952775 (al : w655437) {g b : ℕ} (δ e : ℕ) (h : w731930 3 (g + 8) ≤ b) : ∃ X, 16 * g ^ 4 + b ≤ X ∧ 2 * (δ * b) ≤ X ∧
    1 + 4 * b + (1 + 4 * b) ≤ X ∧ e ≤ X ∧ w731930 (16 * g ^ 4 + 14 + 11) X = w731930 (16 * g ^ 4 + 27) (δ + e + b) := by
  have h1 : 256 ≤ b := (show 256 = w731930 1 8 from rfl).trans_le (((al.2.2 1 3 8 (g + 8)).2.1 (by norm_num) (by omega)).trans h)
  have h2 : g + 8 ≤ b := (show g + 8 = w731930 0 (g + 8) from rfl).trans_le
    (((al.2.2 0 3 _ (g + 8)).2.1 (by norm_num) le_rfl).trans h)
  clear h
  obtain ⟨x, hx⟩ : ∃ x, x = δ + e + b := ⟨_, rfl⟩
  have h3 := (al.2.2 0 0 x 0).2.2 (by omega)
  have h4 : x < 2 ^ x := Nat.lt_two_pow_self
  have h5 := (al.2.2 0 0 (2 ^ x) 0).2.2 (by omega)
  have w911673 : 256 * 2 ^ x ≤ (2 ^ x) ^ 4 := (Nat.mul_le_mul_right _ (by omega)).trans ((sq _).ge.trans
    (Nat.pow_le_pow_right (by omega) (by norm_num)))
  have h7 := Nat.pow_le_pow_left (show g ≤ x by omega) 4
  have w376869 : δ * b ≤ x ^ 4 := (Nat.mul_le_mul (show δ ≤ x by omega) (by omega)).trans ((sq _).ge.trans
    (Nat.pow_le_pow_right (by omega) (by norm_num)))
  have w004267 := (al.2.2 (16 * g ^ 4 + 14 + 11) 2 x 0).1
  rw [show w731930 2 x = 2 ^ 2 ^ x from rfl, show 16 * g ^ 4 + 14 + 11 + 2 = 16 * g ^ 4 + 27 by ring] at w004267
  rw [← hx]
  generalize 2 ^ x = y at *
  generalize 2 ^ y = z at *
  exact ⟨z, by omega, by omega, by omega, by omega, w004267⟩

variable {I A B N J : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype N] [Fintype J]
  {φ : N → (B → ℂ) → ℂ} {cf : J → A → (B → ℂ) → ℂ}

variable (φ cf) in
def w141995 (v : A → ℂ) (p : B → ℂ) : Prop := ∃ (d : ℂ → A → ℂ) (ζ : ℂ → B → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
  ζ 0 = p ∧ d 0 = v ∧ (¬ ∀ᶠ s in 𝓝 0, ζ s = p) ∧
  (∀ᶠ s in 𝓝 0, (∀ n, φ n (ζ s) = 0) ∧ ∀ l, ∑ a, d s a * cf l a (ζ s) = 0) ∧
  ∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![d s e, d s e'] H = 0

theorem w261044 (wd : w260169) {y : (I → ℝ) → B → ℂ} (w223984 : Continuous y) (y2 : y.Injective) {G : w523590 (A ⊕ I)}
    {p : A ⊕ I → ℝ} (h1 : ∀ n, AnalyticAt ℂ (φ n) (y (p ∘ .inr))) (h2 : ∀ l a, AnalyticAt ℂ (cf l a) (y (p ∘ .inr)))
    (h3 : ∀ x, G x = 0 → (∀ n, φ n (y (x ∘ .inr)) = 0) ∧ ∀ l, ∑ a, (x (.inl a) : ℂ) * cf l a (y (x ∘ .inr)) = 0)
    (h : ¬ w510821.w233083 G (Finset.univ.map .inl) p) : w141995 φ cf (fun a => p (.inl a)) (y (p ∘ .inr)) := by
  obtain ⟨H, hH⟩ := not_forall.1 h
  have := frequently_iff_neBot.1 (not_eventually.1 hH)
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ _ this
  have u1 := eventually_iff.2 (le_principal_iff.1 (hU.trans inf_le_right))
  have w780697 := hU.trans inf_le_left
  obtain ⟨t, ht⟩ := (u1.mono fun x c => of_not_imp (not_of_not_imp c)).choice
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (u1.mono fun x c => Function.ne_iff.1 (y2.ne (a₁ := x ∘ .inr)
    (a₂ := p ∘ .inr) fun e => not_of_not_imp (not_of_not_imp c) (by
      rintro (i | i) hi
      exacts [absurd (by simp) hi, congrFun e i])))
  choose R r1 r2 using fun e : A × A => elim U t (fun x i => x (.inl (![e.1, e.2] i))) (fun i => H (.inl (![e.1, e.2] i)))
    fun i => ht.mono fun x c => c _ (by simp)
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : A ⊕ B → ℂ))) o
  have a1 := fun a => (analyticAt_const (v := (p (.inl a) : ℂ))).add (c (.inl a))
  have a2 := (analyticAt_const (v := y (p ∘ .inr))).add (analyticAt_pi_iff.2 fun b => c (.inr b))
  obtain ⟨γ, g1, g2, w731638, w969539⟩ := w062348 wd (A ⊕ B) (N ⊕ J ⊕ A × A) (fun i z => i.elim
    (fun n => φ n (y (p ∘ .inr) + fun b => z (.inr b))) (Sum.elim (fun l => ∑ a, (p (.inl a) + z (.inl a)) *
      cf l a (y (p ∘ .inr) + fun b => z (.inr b))) fun e => MvPolynomial.eval (fun i =>
        (p (.inl (![e.1, e.2] i)) : ℂ) + z (.inl (![e.1, e.2] i))) (R e))) (fun z => z (.inr j)) (by
      rintro (n | l | e)
      exacts [(h1 n).comp_of_eq a2 (add_zero _), Finset.analyticAt_fun_sum _ fun a _ => (a1 a).mul
        ((h2 l a).comp_of_eq a2 (add_zero _)), (AnalyticOnNhd.eval_mvPolynomial (R e) _ trivial).comp
          (analyticAt_pi_iff.2 fun i => a1 _)]) (c _)
    (Tendsto.frequently (f := fun x : A ⊕ I → ℝ => Sum.elim (fun a => (x (.inl a) : ℂ) - p (.inl a))
      (y (x ∘ .inr) - y (p ∘ .inr))) (Tendsto.mono_left (Continuous.tendsto' (continuous_pi (by
        rintro (a | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] <;> fun_prop)) p 0 (by
          ext o; cases o <;> simp)) w780697) (((u1.and hj).and (eventually_all.2 r2)).mono fun x c => ⟨sub_ne_zero.2 c.1.2, by
      have := h3 x (of_not_imp c.1.1)
      rintro (n | l | e) <;> simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel]
      exacts [this.1 n, this.2 l, c.2 e]⟩).frequently)
  refine ⟨_, _, (analyticAt_pi_iff.2 a1).comp_of_eq g1 g2, a2.comp_of_eq g1 g2, by ext; simp [g2], by ext; simp [g2],
    fun d => w969539 (d.mono fun s e => add_eq_left.1 (congrFun e j)), (eventually_all.2 w731638).mono fun s d =>
      ⟨fun n => d (.inl n), fun l => d (.inr (.inl l))⟩, fun e e' => ⟨R (e, e'), r1 _, (w731638 (.inr (.inr (e, e')))).mono
        fun s d => Eq.trans (congrArg (MvPolynomial.eval · _) (funext fun i => by fin_cases i <;> rfl)) d⟩⟩

theorem v655071 [DecidableEq I] [DecidableEq A] (wd : w260169) (al : w655437) (w364621 : w510821.w549130) {c S D : ℕ} (K : w263970 c)
    {L : List (w523590 I)} {y : (I → ℝ) → B → ℂ} (w223984 : Continuous y) (y2 : y.Injective) (h1 : ∀ n t, AnalyticAt ℂ (φ n) (y t))
    (h2 : ∀ l a t, AnalyticAt ℂ (cf l a) (y t)) {u : w523590 I} (u1 : u ∈ W L ^ S) (w780697 : ∀ t, 0 ≤ u t)
    (w991243 : ∀ t, u t = 0 ↔ ∀ n, φ n (y t) = 0) (h3 : ∀ l a, (fun t => (cf l a (y t)).re) ∈ W L ^ D ∧
      (fun t => (cf l a (y t)).im) ∈ W L ^ D) (hD : 1 + D + (1 + D) ≤ S) (ok : K.ok S (L.map (pull (.inr : I → A ⊕ I))))
    {T : ℝ} (hT : 1 ≤ T) (P : Finset (I → ℝ)) (v : (I → ℝ) → A → ℤ) (hP : ∀ t ∈ P, (∀ n, φ n (y t) = 0) ∧
      (∀ l, ∑ a, (v t a : ℂ) * cf l a (y t) = 0) ∧ ∀ a, |(v t a : ℝ)| ≤ T)
    (hc : w731930 (Fintype.card A + c + 11) S * T ^ (1 / (S : ℝ)) < P.card) :
    ∃ t ∈ P, ∃ t' ∈ P, w141995 φ cf (fun a => v t' a) (y t) := by
  classical
  by_contra hn
  obtain ⟨r, r1, r2⟩ : ∃ r : J ⊕ J → A → w523590 I, (∀ l a, r l a ∈ W L ^ D) ∧ ∀ (x : A → ℝ) t,
      (∀ l, ∑ a, x a * r l a t = 0) ↔ ∀ l, ∑ a, (x a : ℂ) * cf l a (y t) = 0 :=
    ⟨Sum.elim (fun l a t => (cf l a (y t)).re) fun l a t => (cf l a (y t)).im, by
      rintro (l | l) a
      exacts [(h3 l a).1, (h3 l a).2], fun x t => by simp [Complex.ext_iff, forall_and]⟩
  obtain ⟨G, hG⟩ : ∃ G : w523590 (A ⊕ I), G = pull .inr u + ∑ l, (∑ a, (fun x => x (.inl a)) * pull .inr (r l a)) *
    ∑ a, (fun x => x (.inl a)) * pull .inr (r l a) := ⟨_, rfl⟩
  have g1 : ∀ x, G x = 0 ↔ (∀ n, φ n (y (x ∘ .inr)) = 0) ∧ ∀ l, ∑ a, (x (.inl a) : ℂ) * cf l a (y (x ∘ .inr)) = 0 :=
    fun x => by
      simp only [hG, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, pull]
      rw [add_eq_zero_iff_of_nonneg (w780697 _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _),
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _, w991243, ← r2]
      simp
  have w857491 : ∀ x p : A ⊕ I → ℝ, (Finset.univ.map .inl).piecewise x p = Sum.elim (x ∘ .inl) (p ∘ .inr) := fun x p => by
    ext o; cases o <;> simp [Finset.piecewise]
  have := w364621 c K _ S _ G (Finset.univ.map .inl) T (P.image fun t => Sum.elim (fun a => (v t a : ℝ)) t) ⟨ok, ?_, hT,
    fun p => ?_, Finset.forall_mem_image.2 fun t ht => ⟨(g1 _).2 ⟨(hP t ht).1, by simpa using (hP t ht).2.1⟩,
      fun l hl => ?_, Finset.forall_mem_image.2 fun t' ht' => ⟨fun _ => by_contra fun d => hn ⟨t, ht, t', ht', ?_⟩,
        fun d => by rw [show t = t' from funext fun i => d (.inr i) (by simp)]⟩⟩⟩
  · rw [Finset.card_image_of_injective (f := fun t => Sum.elim (fun a => (v t a : ℝ)) t) _ fun t t' e =>
      congrArg (· ∘ Sum.inr) e, Finset.card_map,
      Finset.card_univ] at this
    exact hc.not_ge this
  · have m : ∀ l, (∑ a, (fun x => x (.inl a)) * pull .inr (r l a) : w523590 (A ⊕ I)) ∈ W (L.map (pull .inr)) ^ (1 + D) :=
      fun l => sum_mem fun a _ => by
        rw [pow_add, pow_one]
        exact Submodule.mul_mem_mul (Submodule.subset_span (.inl (.inr ⟨_, rfl⟩))) ((al.1 I L 0 D).2.2.1 _ _ _ (r1 l a))
    exact hG ▸ add_mem ((al.1 I L 0 S).2.2.1 _ _ _ u1) (sum_mem fun l _ => (al.1 _ _ 0 _).1 S hD
      (by rw [pow_add]; exact Submodule.mul_mem_mul (m l) (m l)))
  · have m : ∀ l, (∑ a, .X (.inl a) * .C (r l a (p ∘ .inr)) : MvPolynomial (A ⊕ I) ℝ).totalDegree ≤ 1 := fun l =>
      MvPolynomial.totalDegree_finsetSum_le fun a _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    exact ⟨.C (u (p ∘ .inr)) + _, (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le (s := .univ) fun l _ => (MvPolynomial.totalDegree_mul _ _).trans
        ((add_le_add (m l) (m l)).trans (by omega)))), fun x => by simp [hG, w857491, pull]⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hl
    exact ⟨(hP t ht).2.2 a, _, rfl⟩
  · rw [w857491] at d
    simpa using w261044 wd w223984 y2 (fun n => h1 n _) (fun l a => h2 l a _) (fun x => (g1 x).1) d

end w299695.C
