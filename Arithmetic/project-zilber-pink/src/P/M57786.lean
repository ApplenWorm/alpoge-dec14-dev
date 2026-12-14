import P.M68241
import P.M53113

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.Z.w601201
open Matrix Complex MvPolynomial Filter Topology Metric w581521.H
open w581521.w964983 (w379299 v376252 w731612)
open w581521.v783488 (w122178)
open w581521.N.w019269 (w508730 w863079)

theorem w637437 {D : w063846} (c : w122178 D) : ∃ (d : ℕ) (Q : w427199 D.n ℂ → v288669 c.N), ∀ g, (Q g).totalDegree ≤ d ∧
    ∀ y ∈ D.X, D.w825404 g y = eval (c.cd y) (Q g) := by
  let Φ : MvPolynomial (Fin c.N) (w427199 D.n ℂ → ℂ) →ₐ[ℂ] w427199 D.n ℂ × w779472 c.N → ℂ :=
    Pi.algHom _ _ fun x => aevalTower (Pi.evalAlgHom ℂ (fun _ => ℂ) x.1) x.2
  have a : w508730 Φ.range fun x => x.1 := fun i j => ⟨C fun g => g i j, funext fun x => aevalTower_C _ _ _⟩
  have b : w863079 Φ.range fun x => c.B *ᵥ x.2 := fun i => N.w019269.w496204 (fun j => Φ.range.algebraMap_mem (c.B i j))
    fun j => ⟨X j, funext fun x => aevalTower_X _ _ _⟩
  obtain ⟨Q, hQ⟩ := w964983.Y.w697322 (a.mul (w863079.e2 (D := D) b)) D.y₀
  refine ⟨Q.totalDegree, fun g => map (Pi.evalRingHom _ g) Q, fun g => ⟨Finset.sup_mono (support_map_subset _ _), fun y hy => ?_⟩⟩
  rw [w964983.Y.w917342, ← (c.bij.2 y hy).2.2, eval_map]
  exact (congrFun hQ (g, c.cd y)).symm
theorem w910911 {D : w063846} (c : w122178 D) {W : Set (w295602 D.n ℝ)} (h : W ⊆ D.X) : ∃ (ρ : ℕ) (g : Fin ρ → w427199 D.n ℂ),
    (∀ b : Fin ρ → ℂ, (∀ x ∈ W, ∑ a, b a * D.w825404 (g a) x = 0) → b = 0) ∧
      ∀ g', ∃ b : Fin ρ → ℂ, ∀ x ∈ W, D.w825404 g' x = ∑ a, b a * D.w825404 (g a) x := by
  obtain ⟨d, Q, hQ⟩ := w637437 c
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g (x : W) => D.w825404 g x)) := Submodule.finiteDimensional_of_le
    (S₂ := (restrictTotalDegree _ ℂ d).map (LinearMap.pi fun x : W => (aeval (c.cd x)).toLinearMap)) (Submodule.span_le.2
      (Set.range_subset_iff.2 fun g => ⟨Q g, (mem_restrictTotalDegree _ _ _).2 (hQ g).1, funext fun x => ((hQ g).2 x (h x.2)).symm⟩))
  obtain ⟨f, f1, f2, w207706⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range fun g (x : W) => D.w825404 g x)
  choose g hg using f1
  obtain rfl := funext hg
  exact ⟨_, g, fun b z => funext (Fintype.linearIndependent_iff.1 w207706 b (funext fun x => (Finset.sum_apply x _ _).trans (z x x.2))),
    fun g' => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge (Submodule.subset_span ⟨g', rfl⟩))).imp fun b e x m =>
      (congrFun e ⟨x, m⟩).symm.trans (Finset.sum_apply _ _ _)⟩
theorem fin {W F T x r y κ g m : ℝ} {n ρ : ℕ} (w492572 : 0 ≤ W) (h : W ≤ F * (T * x / r) ^ n * (κ⁻¹ ^ ρ * m)) (hm : m ^ 2 = 1)
    (e : y * κ ^ 2 = g) (w253539 : 0 < y) (w223984 : y ≤ 1) (w450000 : 0 < κ) (w873201 : ρ ≠ 0) :
    W ^ 2 ≤ (F * (T / r) ^ n) ^ 2 / g ^ ρ * y * x ^ (n * 2) := by
  subst e
  refine (pow_le_pow_left₀ w492572 h 2).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one w253539.le w223984 w873201) (by positivity)) (by rw [pow_mul]; positivity)))
  rw [mul_div_right_comm, pow_mul, mul_pow y, pow_right_comm κ, inv_pow]
  simp only [mul_pow, hm]
  field_simp

set_option maxHeartbeats 400000 in
theorem v042171 (cn : w731612) (mid : w670544) (w499379 : w538051) : w442759 := fun D c U y₁ hU => by
  obtain ⟨d, Q, hQ⟩ := w637437 c
  obtain ⟨ρ, g, g1, g2⟩ := w910911 c (W := D.v460018 U y₁) fun _ => And.left
  refine ⟨ρ, g, g1, fun s i ρ' σ P => ?_⟩
  obtain ⟨c1, -, -, -, _, _, c2, -⟩ := cn D
  obtain ⟨n, w555825⟩ := w709505 i c.N
  have pa : ∀ (P : v288669 c.N) v, AnalyticAt ℂ (eval · P) v := fun P v => AnalyticOnNhd.eval_mvPolynomial P v trivial
  obtain ⟨r, w575353, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ball (c.cd y₁) r ⊆ c.Ω := by
    obtain ⟨r, a, b⟩ := isOpen_iff.1 c.op.1 _ (c.bij.2 _ hU.1).1
    exact ⟨min r 1, lt_min a one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  obtain ⟨B, w971503, hB⟩ : ∃ B ≥ 1, ∀ v ∈ c.Ω, ∀ j, ‖eval v (Sum.elim (fun a => Q (g a)) P j)‖ ≤ B := by
    obtain ⟨B, h⟩ := c.op.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun j v _ => (pa (Sum.elim (fun a => Q (g a)) P j) v).continuousAt.continuousWithinAt)
    exact ⟨max B 1, le_max_right _ _, fun v m j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (h v (subset_closure m)))⟩
  have w643057 : B ≤ 2 ^ d * B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  generalize hk : Fintype.card (v327689 s i) = k
  refine ⟨(k.factorial * (2 * (2 ^ d * B) / r) ^ (n * k)) ^ 2 / v376252 D y₁ ^ ρ, n * k * 2, fun y hy => ?_⟩
  obtain ⟨t, w425014, tt, rfl, w731930⟩ := mid D U y₁ hU y hy
  refine ⟨t, w425014, tt, rfl, fun z w A x hz hA e ev x1 hj => ?_⟩
  have t2 : ∀ x, t *ᵥ t *ᵥ x = x := fun x => by rw [mulVec_mulVec, tt, one_mulVec]
  have co := fun x hx => c1 _ (w384949.w731153 w425014.1) x hx _ (w384949.w104969 w425014 hx)
  choose M hM using fun a => g2 (g a * t.map ofReal)
  have M2 : of M * of M = 1 := Matrix.ext fun a => congrFun (sub_eq_zero.1 (g1 ((of M * of M) a - (1 : w427199 ρ ℂ) a) fun x hx => by
    have := (co x hx.1).2.1 (g a * t.map ofReal)
    rw [mul_assoc, w384949.w310978 tt, mul_one, hM a _ (w731930 x hx), Finset.sum_mul] at this
    simp only [mul_assoc, ← (co x hx.1).2.1, hM _ x hx, Finset.mul_sum] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (Finset.sum_comm.trans this.symm)))
  have w064955 : ‖(of M).det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, ← det_mul, M2, det_one, norm_one]
  obtain ⟨w271445, -, w630743⟩ := co y₁ hU.1
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
    inv_eq_right_inv (w384949.w310978 tt), w384949.w310978 tt, mul_one] at w630743
  have w873201 : ρ ≠ 0 := by
    rintro rfl
    exact (g2 _).elim fun b h => w271445 (h y₁ ⟨hU.1, by simp⟩)
  have w934220 := e ▸ (c.bij.2 _ hy.1).1
  have w573381 := (w499379 D c t w425014 _ w934220).1.fun_comp hz
  have v0 : c.cd (t *ᵥ c.pt (z w)) = c.cd y₁ := by rw [e, (c.bij.2 _ hy.1).2.1, t2]
  have w037919 := hz.continuousAt.eventually (c.op.1.mem_nhds w934220)
  have q0 := (hQ (t.map ofReal)).2
  generalize hκ : D.w825404 (t.map ofReal) y₁ = κ at w271445 w630743
  obtain ⟨G, w979360, G2⟩ : ∃ G : Fin ρ ⊕ Fin ρ' → w779472 c.N → ℂ, (∀ a, G (.inl a) = (eval · (Q (g a)))) ∧ ∀ b, G (.inr b) = fun v =>
    eval v (Q (t.map ofReal)) / κ * eval (c.cd (t *ᵥ c.pt v)) (P b) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have w950745 : ∀ j, ∀ v ∈ ball (c.cd y₁) r, AnalyticAt ℂ (G j) v ∧ ‖G j v‖ ≤ 2 ^ d * B := by
    rintro (a | b) v m
    · exact w979360 a ▸ ⟨pa _ _, (hB v (hr m) (.inl a)).trans w643057⟩
    rw [G2]
    refine ⟨(pa _ _).div_const.fun_mul ((pa _ _).fun_comp (w499379 D c t w425014 v (hr m)).1), norm_mul_le_of_le ?_
      (hB _ (c.bij.2 _ (w425014.2 _ (c.bij.1 v (hr m)).1)).1 (.inr b))⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 w271445), ← hκ, q0 _ hU.1]
    exact v456095 (hQ _).1 (fun u m => by
      rw [← (c.bij.1 u (hr m)).2, ← q0 _ (c.bij.1 u (hr m)).1]; exact (co _ (c.bij.1 u (hr m)).1).1) m
  rw [← v0] at w950745 hj
  have := w171733 (h := fun w' => eval (c.cd (t *ᵥ c.pt (z w'))) (Q (t.map ofReal)) / κ) (f := w581994 c g P σ z)
    (g := fun μ w' => G (σ μ) (c.cd (t *ᵥ c.pt (z w')))) (M := (fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1).submatrix σ σ) hA
    ((pa _ _).fun_comp w573381).div_const (by rw [v0, ← q0 _ hU.1, hκ, div_self w271445]) (fun μ => by
      rw [w581994]
      rcases σ μ with a | b
      · exact ((pa (Q (g a)) _).fun_comp hz).congr (w037919.mono fun u m => by
          rw [Sum.elim_inl, (hQ _).2 _ (c.bij.1 _ m).1, (c.bij.1 _ m).2])
      · exact (pa _ _).fun_comp hz) (fun μ => ((w950745 (σ μ) _ (mem_ball_self w575353)).1.comp_of_eq w573381 rfl :)) ((ev.and w037919).mono fun u m μ => by
      have a1 := w731930 _ m.1
      refine .trans ?_ (σ.sum_comp fun l => fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1 l (σ μ) * G l (c.cd (t *ᵥ c.pt (z u)))).symm
      rw [w581994, Fintype.sum_sum_type]
      simp only [w979360, G2, (c.bij.2 _ a1.1).2.1, t2, (c.bij.1 _ m.2).2, ← (hQ _).2 _ a1.1]
      rcases σ μ with a | b
      · have := ((co _ a1.1).2.1 (g a)).symm.trans (hM a _ a1)
        rw [t2] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        ring
      · simp [Matrix.one_apply]) fun μ => (w555825 s A w _ r _ x hA w573381 w575353 r1 (w643057.trans' w971503) x1).1 _ (fun v m => (w950745 _ v m).1)
        (fun v m => (w950745 _ v m).2) hj
  rw [hk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_transpose, Fintype.card_fin, norm_mul,
    norm_pow, norm_inv, ← pow_mul] at this
  exact fin (norm_nonneg _) this w064955 w630743 (c2 _ hy.1).1 (c2 _ hy.1).2.1 (norm_pos_iff.2 w271445) w873201

end w581521.Z.w601201
