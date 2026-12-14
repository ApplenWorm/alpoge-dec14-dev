import P.M91874
import P.M51672

set_option autoImplicit false

open Filter Topology Complex MeasureTheory UniformSpace
open scoped ComplexOrder

namespace w675311.w776185

theorem w129794.w554305 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : w451715 n V)
    (w911673 : w938880) {X : w990568 n} (x : X.M) (c : ℝ) (v : V) (l : List (X.M → E n →L[ℝ] E n))
    (h : ∀ ν ∈ l, ∀ w, w671236 (X.g x) (v034485 (ν x) w) ≤ c ^ 2 * w671236 (X.g x) w) :
    (G.q (G.w554305 l x v) (G.σ (X.g x) (G.w554305 l x v))).re ≤ ((n * c) ^ 2) ^ l.length * (G.q v (G.σ (X.g x) v)).re := by
  induction l with
  | nil =>
    have e : G.w554305 [] x v = v := rfl
    rw [e, List.length_nil, pow_zero, one_mul]
  | cons ν l ih =>
    have e : G.w554305 (ν :: l) x v = G.w076561 (ν x) (G.w554305 l x v) := rfl
    rw [e, List.length_cons, pow_succ' (((n : ℝ) * c) ^ 2), mul_assoc (((n : ℝ) * c) ^ 2)]
    exact (w911673 n V G _ _ c (X.pos x) (h ν (List.mem_cons.2 (Or.inl rfl))) _).trans
      (mul_le_mul_of_nonneg_left (ih fun ν' m => h ν' (List.mem_cons_of_mem _ m)) (sq_nonneg _))

theorem w007910 : w623878 → w676653 → w750898 → v786130 → w108405 := by
  intro H l1 w079641 w166225 n V _ _ _ G
  obtain ⟨C, hC⟩ := (l1 n V G).1
  refine ⟨max C 0, fun Z X K ψ F ho hle r b fr l c hl => ?_⟩
  obtain ⟨s, hs, -, w734129⟩ := w166225 n V G Z K X ψ F ho r b fr l fun q hq => (hl q hq).1
  obtain ⟨-, w745081, hcont, -⟩ := w079641 n V G Z X ψ F ho
  have w794211 := ((H.w254642 n V G Z).2 K).1
  have h1 := ((H.w399263 K.S K.P w794211 r b fr).2.2.2.2.2.2.2.1 (s : Completion K.S)).1
  rw [Completion.norm_coe, ((H.w119529 n V G Z K).1 s).2, w734129] at h1
  rw [← integral_const_mul]
  haveI := K.w907786.1
  refine h1.trans (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    ((hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) (.of_forall fun z => ?_))
  have hp := X.pos (ψ z)
  obtain ⟨d1, d2, -⟩ := (H.w400965 n).2.1 _ hp
  obtain ⟨u, hu⟩ : ∃ u, u = G.w554305 (l.map Prod.snd) (ψ z) (F z • G.top) := ⟨_, rfl⟩
  have e : K.ι s z = G.Γ (v797047 ψ z) u := by
    rw [hs, hu, map_smul, map_smul]
    rfl
  have t : (G.q (F z • G.top) (G.σ (X.g (ψ z)) (F z • G.top))).re = ‖F z‖ ^ 2 := by
    have w020806 : G.q G.top G.top = 1 := G.w243277
    rw [map_smul (G.σ _), w557516.w585566 G H.A1 H.w172155 hp, map_smul (G.q (F z • G.top)), map_smulₛₗ G.q,
      ContinuousLinearMap.smul_apply, w020806, smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re,
      Complex.normSq_eq_norm_sq]
  have k := w129794.w554305 G H.w167404 (ψ z) c (F z • G.top) (l.map Prod.snd) fun ν m w => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
    exact (hl q hq).2 _ w
  rw [← hu, t, List.length_map] at k
  have p : 0 ≤ (G.q u (G.σ (X.g (ψ z)) u)).re := by
    by_cases h0 : u = 0
    · simp [h0]
    · exact ((H.w557516 n V G _ hp).2.2.1 u h0).le
  have a := hC _ _ _ u (Z.pos z) hp (w745081 z) (hle z)
  rw [d2, Complex.div_ofReal_re (G.q u _)] at a
  have m : C * ((G.q u (G.σ (X.g (ψ z)) u)).re / (X.g (ψ z)).det.re) ≤
      max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) := by
    rw [mul_assoc (max C 0), ← mul_div_assoc ((((n : ℝ) * c) ^ 2) ^ l.length)]
    exact mul_le_mul (le_max_left _ _) (div_le_div_of_nonneg_right k d1.le) (div_nonneg p d1.le) (le_max_right _ _)
  have z0 : 0 ≤ max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg (sq_nonneg _) _)) (div_nonneg (sq_nonneg _) d1.le)
  have f : w225675 G Z (K.ι s) z ^ 2 ≤
      max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) := by
    rw [w225675, e, Real.sq_sqrt']
    exact max_le (a.trans m) z0
  exact f

end w675311.w776185
