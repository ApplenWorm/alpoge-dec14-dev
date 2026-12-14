module

public import P.M02369

@[expose] public section

open Bornology Real
noncomputable section
namespace w357961.v174784.w826420

theorem w781505 (θ : ℝ) (p q : v297605) : w295566 θ (p + q) = w295566 θ p + w295566 θ q := by
  simp only [w295566, PiLp.add_apply]; ring

theorem w491865 (θ : ℝ) (p q : v297605) : w295566 θ (p - q) = w295566 θ p - w295566 θ q := by
  simp only [w295566, PiLp.sub_apply]; ring

theorem w477001 (θ t : ℝ) (p : v297605) : w295566 θ (t • p) = t * w295566 θ p := by
  simp only [w295566, PiLp.smul_apply, smul_eq_mul]; ring

theorem w525639 (θ : ℝ) : w295566 θ 0 = 0 := by
  simp [w295566]

theorem w731891 (θ a b : ℝ) : w295566 θ !₂[a, b] = a * cos θ + b * sin θ := by
  simp [w295566]

theorem w579733 (θ : ℝ) (p : v297605) : w295566 (θ + π) p = -w295566 θ p := by
  simp only [w295566, cos_add_pi, sin_add_pi]; ring

theorem v811210 (p : v297605) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem w845169 (p : v297605) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← v811210, sqrt_sq (norm_nonneg p)]

theorem w110923 (θ : ℝ) (p : v297605) : |w295566 θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [v811210, w295566]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem w756400 (θ : ℝ) (p q : v297605) : w295566 θ p ≤ w295566 θ q + dist p q := by
  have h := (abs_le.1 (w110923 θ (p - q))).2
  rw [w491865] at h
  rw [dist_eq_norm]; linarith

theorem w214060 (p : v297605) : Continuous fun θ => w295566 θ p := by
  unfold w295566; fun_prop

theorem w013047 (θ : ℝ) : Continuous (w295566 θ) := by
  unfold w295566; fun_prop

theorem w191981 (θ θ' : ℝ) (p : v297605) :
    w295566 θ p ≤ w295566 θ' p + 2 * ‖p‖ * dist θ θ' := by
  have a := mul_le_mul (PiLp.norm_apply_le p 0) (abs_cos_sub_cos_le θ θ') (abs_nonneg _)
    (norm_nonneg p)
  have b := mul_le_mul (PiLp.norm_apply_le p 1) (abs_sin_sub_sin_le θ θ') (abs_nonneg _)
    (norm_nonneg p)
  rw [Real.norm_eq_abs, ← abs_mul] at a b
  rw [Real.dist_eq]; simp only [w295566]
  linarith [le_abs_self (p 0 * (cos θ - cos θ')), le_abs_self (p 1 * (sin θ - sin θ'))]

section sets
variable {K K' : Set v297605} {θ : ℝ}

theorem v634133 (hK : IsBounded K) (θ : ℝ) : BddAbove (w295566 θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  exact ⟨R, Set.forall_mem_image.2 fun p hp =>
    (le_abs_self _).trans ((w110923 θ p).trans (hR p hp))⟩

theorem w004513 (hK : IsBounded K) {p : v297605} (hp : p ∈ K) (θ : ℝ) : w295566 θ p ≤ v928440 K θ :=
  le_csSup (v634133 hK θ) (Set.mem_image_of_mem _ hp)

theorem w202537 (w713276 : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, w295566 θ p ≤ c) : v928440 K θ ≤ c :=
  csSup_le (w713276.image _) (Set.forall_mem_image.2 h)

theorem w545816 : v928440 ∅ = fun _ => 0 := by
  funext θ; simp [v928440]

theorem w655406 (h : K ⊆ K') (w713276 : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) :
    v928440 K θ ≤ v928440 K' θ :=
  w202537 w713276 fun p hp => w004513 hK' (h hp) θ

theorem w830884 (p : v297605) (θ : ℝ) : v928440 {p} θ = w295566 θ p := by
  simp [v928440]

theorem w073624 (K : Set v297605) : Function.Periodic (v928440 K) (2 * π) := fun θ => by
  have h : w295566 (θ + 2 * π) = w295566 θ := by funext p; simp [w295566]
  simp only [v928440, h]

theorem w107125 (hK : IsBounded K) : Continuous (v928440 K) := by
  rcases K.eq_empty_or_nonempty with rfl | w713276
  · rw [w545816]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' =>
    w202537 w713276 fun p hp => ?_).continuous
  nlinarith [w191981 θ θ' p, w004513 hK hp θ', hR p hp, dist_nonneg (x := θ) (y := θ')]

open Pointwise in
theorem w076490 (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty)
    (θ : ℝ) : v928440 (K + K') θ = v928440 K θ + v928440 K' θ := by
  unfold v928440
  rw [← Set.image2_add, Set.image_image2_distrib (w781505 θ), Set.image2_add]
  exact csSup_add (h.image _) (v634133 hK θ) (h'.image _) (v634133 hK' θ)

open Pointwise in
theorem w379297 (K : Set v297605) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : v928440 (t • K) θ = t * v928440 K θ := by
  have h : w295566 θ '' (t • K) = t • (w295566 θ '' K) := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    simp [w477001]
  rw [v928440, h, Real.sSup_smul_of_nonneg ht, smul_eq_mul, v928440]

theorem w014868 (hK : IsBounded K) : v928440 (convexHull ℝ K) = v928440 K := by
  funext θ
  rcases K.eq_empty_or_nonempty with rfl | w713276
  · simp
  refine le_antisymm (w202537 (w713276.mono (subset_convexHull ℝ K)) fun p hp => ?_)
    (w655406 (subset_convexHull ℝ K) w713276 (isBounded_convexHull.2 hK) θ)
  have hc : Convex ℝ {q : v297605 | w295566 θ q ≤ v928440 K θ} :=
    convex_halfSpace_le ⟨w781505 θ, fun t q => w477001 θ t q⟩ _
  exact convexHull_min (fun q hq => w004513 hK hq θ) hc hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem v192681 (y : V → v297605) : IsBounded (Set.range y) :=
  (Set.finite_range y).isBounded

theorem w859311 (y : V → v297605) (v : V) (θ : ℝ) : w295566 θ (y v) ≤ v928440 (Set.range y) θ :=
  w004513 (v192681 y) (Set.mem_range_self v) θ

omit [Fintype V] in
theorem w275308 [Nonempty V] {y : V → v297605} {c : ℝ} (h : ∀ v, w295566 θ (y v) ≤ c) :
    v928440 (Set.range y) θ ≤ c :=
  w202537 (Set.range_nonempty y) (Set.forall_mem_range.2 h)

theorem w738403 (y : V → v297605) : Continuous (v928440 (Set.range y)) :=
  w107125 (v192681 y)

omit [Fintype V] in
theorem w963258 (y : V → v297605) (θ : ℝ) :
    v928440 (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [v928440, ← Set.range_comp]; rfl

theorem w769349 [Nonempty V] (y : V → v297605) (c : v297605) (θ : ℝ) :
    v928440 (Set.range fun v => y v + c) θ = v928440 (Set.range y) θ + w295566 θ c := by
  refine le_antisymm (w275308 fun v => ?_) (le_sub_iff_add_le.1 (w275308 fun v => ?_))
  · rw [w781505]; linarith [w859311 y v θ]
  · have h := w859311 (fun v => y v + c) v θ
    simp only [w781505] at h; linarith

theorem w219016 [Nonempty V] (y : V → v297605) (b : v297605) (θ : ℝ) :
    v928440 (Set.range fun o : Option V => o.elim b y) θ
      = max (w295566 θ b) (v928440 (Set.range y) θ) := by
  refine le_antisymm (w275308 fun o => ?_) (max_le ?_ ?_)
  · cases o with
    | none => exact le_max_left _ _
    | some v => exact (w859311 y v θ).trans (le_max_right _ _)
  · exact w859311 (fun o : Option V => o.elim b y) none θ
  · exact w275308 fun v => w859311 (fun o : Option V => o.elim b y) (some v) θ

theorem w592932 (p q : v297605) (θ : ℝ) :
    v928440 (Set.range ![p, q]) θ = max (w295566 θ p) (w295566 θ q) := by
  refine le_antisymm (w275308 fun i => ?_)
    (max_le (w859311 ![p, q] 0 θ) (w859311 ![p, q] 1 θ))
  fin_cases i <;> simp

theorem w390878 (p q r : v297605) (θ : ℝ) :
    v928440 (Set.range ![p, q, r]) θ = max (w295566 θ p) (max (w295566 θ q) (w295566 θ r)) := by
  refine le_antisymm (w275308 fun i => ?_)
    (max_le (w859311 ![p, q, r] 0 θ)
      (max_le (w859311 ![p, q, r] 1 θ) (w859311 ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end w357961.v174784.w826420
