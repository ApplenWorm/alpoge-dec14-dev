import P.M62199
noncomputable section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexOrder
open w341306 w341306.w776185
namespace w675311.w776185.w311857
theorem v023515 {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : w189363 S} {P₀ : w189363 S₀}
    (a : P.w921563) (a₀ : P₀.w921563) {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (i : P.v991277 P₀ e e') (w110838 : w189363.w418408 P₀.d (v978183 e e' P.L - P₀.L))
    {v : S} (w573381 : P.d v = 0) (k : ℕ) : P.Q v ((P.L ^ k) v) = P₀.Q (e v) ((P₀.L ^ k) (e v)) := by
  obtain ⟨w, hw⟩ := w110838
  have h : P.d ((P.L ^ k) v) = 0 ∧ ∃ u, e ((P.L ^ k) v) = (P₀.L ^ k) (e v) + P₀.d u := by
    induction k with
    | zero => exact ⟨w573381, 0, by simp⟩
    | succ k ih =>
      obtain ⟨c, u, hu⟩ := ih
      have h1 : P.L (P.d ((P.L ^ k) v)) = P.d (P.L ((P.L ^ k) v)) := LinearMap.congr_fun a.w449706.eq _
      have h2 : P₀.L (P₀.d u) = P₀.d (P₀.L u) := LinearMap.congr_fun a₀.w449706.eq _
      have h3 : e (P.L (e' (e ((P.L ^ k) v)))) - P₀.L (e ((P.L ^ k) v)) = P₀.d (w (e ((P.L ^ k) v))) + w (P₀.d (e ((P.L ^ k) v))) :=
        LinearMap.congr_fun hw _
      rw [i.left, ← i.d, c, map_zero, map_zero, add_zero, sub_eq_iff_eq_add'] at h3
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      refine ⟨by rw [← h1, c, map_zero], P₀.L u + w (e ((P.L ^ k) v)), ?_⟩
      rw [h3, map_add P₀.d, ← h2, ← add_assoc, ← map_add, ← hu]
  obtain ⟨-, u, hu⟩ := h
  have s := a₀.w821576 (e v) u
  rw [← i.d, w573381, map_zero, w189363.Q, inner_zero_left, zero_eq_neg, w189363.Q] at s
  rw [← i.Q, hu, w189363.Q, w189363.Q, map_add, inner_add_right, s, add_zero]

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : w451715 n V}
theorem nz (H : w056416) (G : w451715 n V) : ∃ k, G.q G.w819849 ((G.L 1 ^ k) G.w819849) ≠ 0 := by
  by_contra! z
  obtain ⟨-, -, d0, -, hN, hh, -⟩ := H.w792351 n V G
  obtain ⟨sl, w110838, -⟩ := H.w172155 n V G 1 Matrix.PosDef.one
  have v0 : G.w819849 ≠ 0 := fun e => by simpa [e] using G.w243277
  let W := Submodule.span ℂ (Set.range fun k => (G.L 1 ^ k) G.w819849)
  have st : ∀ X : V →L[ℂ] V, (∀ k, X ((G.L 1 ^ k) G.w819849) ∈ W) → ∀ u ∈ W, X u ∈ W := fun X h =>
    (Submodule.span_le (p := W.comap X.toLinearMap)).2 (Set.range_subset_iff.2 h)
  have m : ∀ k, (G.L 1 ^ k) G.w819849 ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have w603763 : ∀ k, (G.L 1 ^ (k + 1)) G.w819849 = G.L 1 ((G.L 1 ^ k) G.w819849) := fun k => by rw [pow_succ']; rfl
  have w041028 := st (G.L 1) fun k => w603763 k ▸ m (k + 1)
  have w114542 := st G.N fun k => by
    have : G.N ((G.L 1 ^ k) G.w819849) = (G.L 1 ^ k) (G.N G.w819849) := ContinuousLinearMap.ext_iff.1 (w110838.pow_right k).eq _
    rw [this, hN, ContinuousLinearMap.smul_apply, d0, smul_zero, map_zero]
    exact zero_mem _
  have sh := st G.h fun k => by
    induction k with
    | zero =>
      rw [hh, ContinuousLinearMap.sub_apply]
      exact sub_mem ((d0 _).symm ▸ zero_mem _ : G.w107538 _ G.w819849 ∈ W) (W.smul_mem _ (m 0))
    | succ k ih =>
      have : G.h (G.L 1 ((G.L 1 ^ k) G.w819849)) - G.L 1 (G.h ((G.L 1 ^ k) G.w819849)) = (2 : ℂ) • G.L 1 ((G.L 1 ^ k) G.w819849) :=
        ContinuousLinearMap.ext_iff.1 sl.hL _
      rw [w603763, sub_eq_iff_eq_add.1 this]
      exact add_mem (W.smul_mem _ (w041028 _ (m k))) (w041028 _ ih)
  have w103975 := st (G.Λ 1) fun k => by
    induction k with
    | zero => simp [w451715.Λ, w451715.a', w451715.w136914, G.w657634]
    | succ k ih =>
      have : G.L 1 (G.Λ 1 ((G.L 1 ^ k) G.w819849)) - G.Λ 1 (G.L 1 ((G.L 1 ^ k) G.w819849)) = G.h ((G.L 1 ^ k) G.w819849) :=
        ContinuousLinearMap.ext_iff.1 sl.w921594 _
      rw [w603763, ← sub_eq_iff_comm.1 this]
      exact sub_mem (w041028 _ ih) (sh _ (m k))
  have w605006 : ∀ j, (G.T 1 ^ j) G.w819849 ∈ W := fun j => by
    induction j with
    | zero => exact m 0
    | succ j ih =>
      rw [pow_succ']
      exact add_mem (w114542 _ ih) (W.smul_mem _ (sub_mem (w041028 _ ih) (w103975 _ ih)))
  have sp : ∀ p : Polynomial ℂ, Polynomial.aeval (G.T 1) p G.w819849 ∈ W := fun p => by
    rw [Polynomial.aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (w605006 j)
  have sσ : G.σ 1 G.w819849 ∈ W := by
    rw [w451715.σ, v458770, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (sp _)
  have : G.q G.w819849 (G.σ 1 G.w819849) = 0 := (Submodule.span_le (p := LinearMap.ker (G.q G.w819849).toLinearMap)).2 (Set.range_subset_iff.2 z) sσ
  simpa [this] using (H.w557516 n V G 1 Matrix.PosDef.one).2.2.1 _ v0
theorem v749107 (H : w056416) {g : w427199 n} (hg : g.PosDef) (k : ℕ) : G.q G.w819849 ((G.L g ^ k) G.w819849) / g.det = G.q G.w819849 ((G.L 1 ^ k) G.w819849) := by
  obtain ⟨-, -, A, -, w053395, -, -, -, dA, rfl⟩ := (H.w400965 n).2.1 g hg
  obtain ⟨-, d, l, -⟩ := (H.w172155 n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A w053395 dA.ne'
  have e : G.Γ A ((G.L 1 ^ k) G.w819849) = (G.L (pull A 1) ^ k) (G.Γ A G.w819849) := ContinuousLinearMap.ext_iff.1 (SemiconjBy.pow_right l k) _
  have q := (H.G2 n V G).2.2.2.2.1 A G.w819849 ((G.L 1 ^ k) G.w819849)
  rw [e, G.w586915] at q
  rw [q, d, Matrix.det_one, mul_one, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 dA.ne')]
theorem v791575 (H : v285448) {Z : w990568 n} (K : v827334 G Z) : ∃ v : K.S, (K.ι v = fun _ => G.w819849) ∧ K.P.d v = 0 ∧
    ∀ k, K.P.Q v ((K.P.L ^ k) v) = K.μ.real Set.univ • G.q G.w819849 ((G.L 1 ^ k) G.w819849) := by
  have r : ∀ c : w289150 n Z.M, G.rep (fun _ => G.w819849) c = fun _ => G.w819849 := fun c => funext fun y => G.w586915 _
  obtain ⟨v, w573381⟩ := (K.range fun _ => G.w819849).2 fun x => ⟨_, Z.w499379 x, mem_chart_source _ x, .of_forall fun y => r _ ▸ contDiffAt_const⟩
  obtain ⟨w802905, -, -, -, -, -, -, w538570, -⟩ := H.w655658 n V G Z K
  have w967804 : K.w140551 K.P.L fun x => G.L (Z.g x) := w802905 _ ((H.w033410 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  refine ⟨v, w573381, K.inj ((K.d_eq v).trans (funext fun x => ?_)), fun k => ?_⟩
  · simp [w573381, w451715.w069117, r, w451715.w544493, w451715.w323049, w451715.w317159, w044465, v024928]
  · have a : ∀ x, K.ι ((K.P.L ^ k) v) x = (G.L (Z.g x) ^ k) G.w819849 := fun x => by
      induction k with
      | zero => exact congrFun w573381 x
      | succ k ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, w967804, ih, ContinuousLinearMap.mul_apply]
    simp only [w538570, a, w573381, v749107 H.tow056416 (Z.pos _), integral_const]
theorem v044035 (H : w623878) {Z₀ Z : w990568 n} (K₀ : v827334 G Z₀) (K : v827334 G Z) (Φ : Z₀.M ≃ₜ Z.M) (d : w826695 Φ) (c : w244907 Φ) :
    K₀.μ.real Set.univ = K.μ.real Set.univ := by
  obtain ⟨e, he, -⟩ := H.w260135 n V G Z K Z₀ K₀ Φ d
  obtain ⟨e', w681963, -⟩ := H.w260135 n V G Z₀ K₀ Z K Φ.symm ((H.w047994 n Z₀ Z Φ).1 d).1
  obtain ⟨v, v1, v2, v3⟩ := v791575 H.tov285448 K
  obtain ⟨v₀, w247127, -, w850106⟩ := v791575 H.tov285448 K₀
  obtain ⟨k, hk⟩ := nz H.tov285448.tow056416 G
  have ev : e v = v₀ := K₀.inj (funext fun x => by
    have := he _ ((H.D1 n Z).1 _ (Z.w499379 (Φ x))).1 v (v037707 Φ (chartAt (E n) (Φ x)) x) (mem_chart_target _ (Φ x))
    rw [(((H.D2 n V G Z₀).1 (K₀.ι (e v)) x).2 _ (d (Φ x)) ⟨trivial, mem_chart_source _ (Φ x)⟩).1, this, v1, w247127, w451715.rep, G.w586915, G.w586915])
  have := v023515 ((H.w254642 n V G Z).2 K).1.1 ((H.w254642 n V G Z₀).2 K₀).1.1 (H.w645496 n V G Z K Z₀ K₀ Φ d e e' he w681963).1
    (H.w239012 n V G Z K Z₀ K₀ Φ d e e' he w681963 c) v2 k
  rw [ev, v3, w850106] at this
  exact (smul_left_injective ℝ hk this).symm
end w675311.w776185.w311857
