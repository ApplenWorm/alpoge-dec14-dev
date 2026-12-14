import P.M31695

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem w203803 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w478944 y x :=
  let ⟨s, a, b⟩ := h
  ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem w368519 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.v556251 X 𝓕 W) : W ⊆ X :=
  let ⟨_, _, e⟩ := h
  e ▸ Set.sep_subset _ _
theorem w418514 {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {K : Set ℂ} (h : F.v556251 X (F.w704162 θ K) W) {a b : A}
    (ha : a ∈ W) (hb : b ∈ X) (e : w478944 (θ a) (θ b)) : b ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨hb, fun f hf => (w858241 (hT hf) e).2 (ha.2 f hf)⟩

theorem w899827 {κ : Type} {f : ℂ → κ → ℂ} (h : w750543 f) (i : κ) : AnalyticOnNhd ℂ (f · i) (ball 0 1) :=
  (h i).analyticOnNhd isOpen_ball
theorem w690205 {κ : Type} {f : ℂ → κ → ℂ} (h : w750543 f) (P : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun t => eval (f t) P) (ball 0 1) := fun t ht => AnalyticAt.aeval_mvPolynomial (w899827 h · t ht) P
theorem v092244 {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ ρ : ℂ, (∀ t ∈ ball (0 : ℂ) 1, P (ρ * t) ∧ ρ * t ∈ ball (0 : ℂ) 1) ∧
    ∀ Q : ℂ → Prop, (∀ t ∈ ball (0 : ℂ) 1, Q (ρ * t)) → ∀ᶠ t in 𝓝 0, Q t := by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ball_mem_nhds 0 one_pos))
  refine ⟨ε, fun t ht => he _ (by simpa [abs_of_pos e0, e0] using ht), fun Q hQ => Metric.eventually_nhds_iff_ball.2
    ⟨ε, e0, fun t ht => ?_⟩⟩
  rw [← mul_div_cancel₀ t (ofReal_ne_zero.2 e0.ne')]
  exact hQ _ (by simpa [abs_of_pos e0, div_lt_one e0] using ht)
theorem w903852 {κ : Type} {f : ℂ → κ → ℂ} (h : w750543 f) {ρ : ℂ} (hρ : ∀ t ∈ ball (0 : ℂ) 1, ρ * t ∈ ball (0 : ℂ) 1) :
    w750543 fun t => f (ρ * t) := fun i => (h i).comp (by fun_prop) hρ
theorem w377637 {T : ℂ → w300491 (g + r)} (h : w481202 T) :
    AnalyticOnNhd ℂ (fun t i j => T t i j) (ball 0 1) := fun t ht =>
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => w899827 h.1 (i, j) t ht
theorem w356429 (b : w920562) {T : ℂ → w300491 (g + r)} (h : w481202 T) (M : ℕ) : w750543 fun t => co M (T t) := fun _ t ht =>
  ((((b.hB1 g r).1 _ (h.2 t ht)).2.2.1 _).comp_of_eq (w377637 h t ht) rfl).differentiableAt.differentiableWithinAt
theorem w811017 {κ κ' : Type} {f : ℂ → κ → ℂ} (h : w750543 f) (α : κ' → κ →₀ ℕ) : w750543 fun t => v454453 α (f t) := fun i => by
  simpa [eval_monomial, v454453] using (w690205 h (monomial (α i) 1)).differentiableOn
theorem w292805 {w : Unit → ℂ} : w ∈ ball (0 : Unit → ℂ) 1 ↔ w () ∈ ball (0 : ℂ) 1 := by
  simp [pi_norm_lt_iff, Unique.forall_iff]
theorem w327066 {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (ball 0 1)) : AnalyticOnNhd ℂ (fun w : Unit → ℂ => f (w ())) (ball 0 1) :=
  fun _ hw => (h _ (w292805.1 hw)).comp_of_eq (analyticAt_pi_iff.1 analyticAt_id ()) rfl
theorem w951425 (l : w326116) {T : ℂ → w300491 (g + r)} (h : w481202 T) {𝒳 : Set (Set (w300491 (g + r)))} (h1 : 𝒳.Countable)
    (h2 : ∀ X ∈ 𝒳, ∃ 𝔩 T, w496948 𝔩 T ∧ X = v460018 𝔩 T) (h3 : ∀ᶠ t in 𝓝 0, T t ∈ ⋃₀ 𝒳) : ∃ X ∈ 𝒳, ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X :=
  (l.w966735 g r Unit (ball 0 1) (fun w => T (w ())) 𝒳 isOpen_ball ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos))
    (fun i j => w327066 (w899827 h.1 (i, j))) h1 h2 (Set.image_subset_iff.2 fun _ hw => h.2 _ (w292805.1 hw))
    ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually h3⟩).imp fun _ a =>
      ⟨a.1, fun t ht => a.2 ⟨fun _ => t, w292805.2 ht, rfl⟩⟩
theorem w250333 (l : w326116) {T : ℂ → w300491 (g + r)} (h : w481202 T) {𝔩 : Lie (g + r)} {p : w300491 (g + r)} (h2 : w496948 𝔩 p)
    (h3 : ∀ᶠ t in 𝓝 0, T t ∈ v460018 𝔩 p) : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ v460018 𝔩 p := by
  obtain ⟨_, rfl, a⟩ := w951425 l h (Set.countable_singleton _) (fun _ e => ⟨𝔩, p, h2, e⟩) (by simpa using h3)
  exact a

def w477691 {κ : Type} {n : ℕ} (w : ℂ → κ → ℂ) (T : ℂ → w300491 n) (Δ : w300491 n) : Prop := ∀ P : MvPolynomial (κ ⊕ v297605 n) ℂ,
  (∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (v676901 (T t))) P = 0) →
    deriv (fun e : ℂ => eval (Sum.elim (w 0) (v676901 (T 0 + e • Δ))) P) 0 = 0
theorem w988986 (G : w486896) {κ : Type} [Fintype κ] {n a : ℕ} {w : ℂ → κ → ℂ} {T : ℂ → w300491 n} (h1 : w750543 w) (h2 : w750543 (w536605 T))
    (h3 : w890648 a w) {U : Submodule ℂ (w300491 n)} (h4 : ∀ Δ, w477691 w T Δ → Δ ∈ U) : w890648 (a + Module.finrank ℂ U) (w536605 T) := by
  let e := Fintype.equivFin (v297605 n)
  let φ : (Fin (Fintype.card (v297605 n)) → ℂ) ≃ₗ[ℂ] w300491 n :=
    ((LinearEquiv.funCongrLeft ℂ ℂ e).trans (LinearEquiv.curry ℂ ℂ _ _)).trans (Matrix.ofLinearEquiv ℂ)
  have := G.f.w316334 κ {P // ∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (v676901 (T t))) P = 0} _ a w (fun t => v676901 (T t) ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 t ht)
    fun y hy => ⟨φ y, h4 _ fun P hP => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, hP⟩)
      rw [eval_rename, Sum.elim_comp_map]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ, v676901]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa [v676901, w536605] using a.2 t ht⟩
theorem w436666 (l : w326116) {κ : Type} {w : ℂ → κ → ℂ} {T : ℂ → w300491 (g + r)} {Δ : w300491 (g + r)} (h : w477691 w T Δ) {𝔩 : Lie (g + r)}
    (h1 : w496948 𝔩 (T 0)) (h2 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ v460018 𝔩 (T 0)) : Δ ∈ w481299 𝔩 (T 0) := by
  obtain ⟨𝒬, a, b⟩ := l.w262752 g r 𝔩 _ h1
  exact b Δ fun P hP => by
    simpa [eval_rename] using h (rename .inr P) fun t ht => by simpa [eval_rename] using a P hP _ (h2 t ht)
theorem w961993 {n : ℕ} {T T' : ℂ → w300491 n} {Δ : w300491 n} (h : w477691 (w536605 T) T' Δ) {U : Submodule ℂ (w300491 n)}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, T' t - T t ∈ U) : Δ ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U Δ).1 fun φ hφ => ?_
  have e : ∀ A B : w300491 n, eval (Sum.elim (v676901 A) (v676901 B)) (∑ p : v297605 n, (X (.inr p) - X (.inl p)) * C (φ (single p.1 p.2 1))) =
      φ (B - A) := fun A B => by
    conv_rhs => rw [matrix_eq_sum_single (B - A)]
    simp only [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one ((B - A) i j), ← smul_eq_mul _ (1 : ℂ), ← smul_single, map_smul]
    simp [v676901]
  have := h _ fun t ht => (e _ _).trans ((Submodule.mem_dualAnnihilator φ).1 hφ _ (h1 t ht))
  rw [show w536605 T 0 = v676901 (T 0) from rfl] at this
  simpa [e, add_sub_right_comm] using this
theorem w182339 (l : w326116) (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, w155687 A) : 𝔩 ≤ (v482476 g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.w057649 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, w747348, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', w583709, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) w583709, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 w747348 (by simp [w238469])).trans (by simp [w601501])⟩
theorem w666415 {n : ℕ} {𝔩 w431854 : Lie n} (h : 𝔩 ≤ w431854) (T : w300491 n) : w481299 𝔩 T ≤ w481299 w431854 T := Submodule.span_mono (Set.image_mono h)

theorem w212789 (k : w582045) {κ : Type} [Fintype κ] {s : ℂ → κ → ℂ} {f : ℂ → ℂ} (hs : w750543 s) (hf : w750543 fun t (_ : Unit) => f t)
    (h : ∀ t ∈ ball (0 : ℂ) 1, IsAlgebraic (Algebra.adjoin ℚ (Set.range (s t))) (f t)) : ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧ ∀ t ∈ ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t) = 0 := by
  have : Countable (MvPolynomial κ ℚ) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have : Countable (Polynomial (MvPolynomial κ ℚ)) :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  obtain ⟨w, w247127, w187560⟩ := k.w966324 Unit (ball 0 1) (Set.range fun (Q : Polynomial (MvPolynomial κ ℚ)) w =>
    ((Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ())))).eval (f (w ()))) isOpen_ball
    ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (Set.countable_range _) (Set.forall_mem_range.2 fun Q => by
      generalize Q.map (map (algebraMap ℚ ℂ)) = P
      simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact w327066 (f := fun t => ∑ i ∈ Finset.range (P.natDegree + 1), eval (s t) (P.coeff i) * f t ^ i) fun t ht =>
        Finset.analyticAt_fun_sum _ fun i _ => (w690205 hs _ t ht).fun_mul ((w899827 hf () t ht).fun_pow i))
  have := h _ (w292805.1 w247127)
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨p, p0, p1⟩ := this
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _) p
  have e : (Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ()))) =
      (Q.map (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom).map (algebraMap _ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (RingHom.ext fun q => eval_map _ _ q)
  exact ⟨_, ⟨_, w292805.1 w247127, e ▸ (Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0⟩, fun t ht => w187560 _ ⟨Q, rfl⟩
    (by rwa [← Polynomial.eval_map_algebraMap, ← e] at p1) (fun _ => t) (w292805.2 ht)⟩
theorem w309104 {κ : Type} {x : κ → ℂ} {c₀ : κ} (h0 : x c₀ ≠ 0) {y : ℂ} (h : IsAlgebraic (w397363 ⊥ x) y) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun c => x c / x c₀)) y := by
  have le : w397363 ⊥ x ≤ (IntermediateField.adjoin ℚ (Set.range fun c => x c / x c₀)).toSubfield :=
    sup_le bot_le (Subfield.closure_le.2 fun _ ⟨a, b, e⟩ => by
      rw [e, ← div_div_div_cancel_right₀ h0]
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩) (IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩))
  exact IntermediateField.isAlgebraic_adjoin_iff.1 (h.ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ)
    (RingHom.injective _) rfl)

theorem w607611 (G : w486896) (b : w920562) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c 𝒯) {𝔲 : Sub r}
    (D : v974137 g r M 𝔲) {γ : w467740 (g + r)} (hγ : w419489 γ) {W : Set (w300491 (g + r))} (hW : F.v556251 (w982834 g r) D.w357546 W) :
    F.v556251 (w982834 g r) D.w357546 (v089970 γ.1 '' W) ∧ (F.w989219 (w982834 g r) D.w357546 W →
      F.w989219 (w982834 g r) D.w357546 (v089970 γ.1 '' W)) ∧ D.w293545 (v089970 γ.1 '' W) = D.w293545 W := by
  obtain ⟨a1, -, -, a2, a3⟩ := (G.f.w127998 _ _ _ _ ((b.w946606 g r M c 𝒯 hg 𝔲 D).2.2 γ hγ)).2 W hW
  rw [show F.w373349 (fun T T' => T ∈ w982834 g r ∧ T' = v089970 γ.1 T) W = v089970 γ.1 '' W from Set.ext fun T' => exists_congr
    fun T => and_congr_right fun h => (and_iff_right (w368519 hW h)).trans eq_comm] at a1 a2 a3
  exact ⟨a1, a2, congrArg sSup a3⟩
def w255345 (K : Type) [Field K] (g r : ℕ) : w599178 r K →ₗ[K] w599178 (g + r) K where
  toFun S := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)
  map_add' S S' := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
  map_smul' c S := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.smul_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
end N

end w228282
