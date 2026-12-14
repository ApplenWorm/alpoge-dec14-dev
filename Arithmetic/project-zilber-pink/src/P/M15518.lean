import P.M37063

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : w063846} {y b : w295602 D.n ℝ} {w : w295602 D.n ℂ}

theorem w553901 (h : y ∈ w715738 D.L) (e : D.w046811 y *ᵥ w = -I • w) : w954675 D.L (D.e2 w) ∧ D.e2 w * w651116 (-ad D.L ℂ w) = 1 := by
  have k := w661537 (L := D.L) (v337716 y) w
  rw [show v926915 D.L (v337716 y) *ᵥ w = w by rw [v926915, smul_mulVec, show ad D.L ℂ (v337716 y) *ᵥ w = _ from e, smul_smul]; simp] at k
  have c := w906345 h
  unfold v692636 at c
  have := (v388482 (H := -v926915 D.L (v337716 y)) (W := ad D.L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  exact ⟨w226215 this, w083234 this⟩
theorem w841616 (h : y ∈ w715738 D.L) (m : b ∈ w283160 D.L y) {U : Submodule ℝ (w295602 D.n ℝ)} (s : Lie.Sub D.L U)
    (t : ∀ x ∈ U, ad D.L ℝ y *ᵥ x ∈ U) : w353116 D.L y b - y ∈ U ↔ b ∈ U := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · let V := Submodule.span ℂ (v337716 '' (U : Set (w295602 D.n ℝ)))
    have k : ∀ z, (∀ x ∈ U, ad D.L ℝ z *ᵥ x ∈ U) → ∀ v ∈ V, D.pm z *ᵥ v ∈ V := fun z a v q => by
      have : ∀ v ∈ V, D.w046811 z *ᵥ v ∈ V := (Submodule.span_le (p := V.comap (D.w046811 z).mulVecLin)).2
        (Set.image_subset_iff.2 fun x c => Submodule.subset_span ⟨_, a x c, (w427907 z x).symm⟩)
      rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact V.smul_mem _ (sub_mem (V.smul_mem _ (this v q)) (this _ (this v q)))
    have w456038 := k y t
    have w475049 := k (w353116 D.L y b) fun x c => by
      rw [← sub_add_cancel (w353116 D.L y b) y, w512220, add_mulVec]; exact add_mem (s _ d x c) (t x c)
    have u := (w541253 h m).isUnit
    obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (D.pm (w353116 D.L y b) * D.pm y +
      (1 - D.pm (w353116 D.L y b)) * (1 - D.pm y)).mulVecLin.restrict (p := V) (q := V) fun v q => by
        rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
        exact add_mem (w475049 _ (w456038 v q)) (sub_mem (sub_mem q (w456038 v q)) (w475049 _ (sub_mem q (w456038 v q)))))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (congrArg Subtype.val e)))
      ⟨_, w475049 _ (Submodule.subset_span ⟨_, neg_mem d, rfl⟩)⟩
    replace q : _ *ᵥ v.1 = D.pm (w353116 D.L y b) *ᵥ v337716 (-(w353116 D.L y b - y)) := congrArg Subtype.val q
    rw [neg_sub, w836294, map_sub, mulVec_sub, ← w836294, ← w836294, (w766560 (D := D) (y := w353116 D.L y b)
      ((w567354 _).trans (zero_smul ℂ _).symm)).1, mul_zero, mul_zero, sub_zero, mul_zero, zero_smul, sub_zero] at q
    rw [← w497102 y b, ← w258724 h m, w063846.co, ← q, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]
    refine Submodule.span_induction (p := fun v _ => ∀ c : ℂ, (fun i => ((c • v) i).re) ∈ U) ?_ (fun c => ?_) (fun v v' _ _ a a' c => ?_)
      (fun c' v _ a c => ?_) v.2 I
    · rintro _ ⟨x, a, rfl⟩ c
      exact Set.mem_of_eq_of_mem (funext fun i => by simp [v337716]) (U.smul_mem c.re a)
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) U.zero_mem
    · rw [smul_add]; exact add_mem (a c) (a' c)
    · rw [smul_smul]; exact a _
  · obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (1 - ad D.L ℝ b).mulVecLin.restrict (p := U) (q := U) fun v q => by
        rw [mulVecLin_apply, sub_mulVec, one_mulVec]; exact sub_mem q (s b d v q))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (w581412 m)) (congrArg Subtype.val e)))
      ⟨_, U.smul_mem (-2) (t b d)⟩
    replace q : (1 - ad D.L ℝ b) *ᵥ v.1 = (-2 : ℝ) • ad D.L ℝ y *ᵥ b := congrArg Subtype.val q
    rw [← (w392670 (y' := v.1 + y) m).2 (by rw [mulVec_add, q, sub_mulVec, add_mulVec, w605519 b]; module), add_sub_cancel_right]
    exact v.2

theorem w764984 : Lie.w725101 := fun n L J h => by
  let D : w063846 := ⟨n, L, J, h⟩
  have x : J ∈ D.X := mem_connectedComponentIn h
  rw [w159910 (D := D) h]
  refine ⟨⟨fun b m => (w062206 h).1.ge ⟨b, m, rfl⟩, fun b m b' m' e => ?_, (w062206 h).1.le⟩, w498614,
    (w051491 h).isBounded.subset fun b m => ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, (w062206 h).2, ?_, fun y m => ?_,
    fun b m => ?_⟩
  · rw [← w497102 (D := D) J b, ← w258724 h m, show w353116 D.L J b = w353116 D.L J b' from e, w258724 h m', w497102]
  · have := w396689 (D := D) (U := ⊤) ⟨x, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
    rw [w063846.w457948, show w398963 ⊤ = ⊤ from eq_top_iff.2 fun _ _ => w889875, top_inf_eq] at this
    exact (w926741 D J x).2.1 ▸ this
  · obtain ⟨b, q, rfl⟩ := (w062206 h).1.le m
    obtain ⟨Y, p, e, -⟩ := w858976 h q
    exact ⟨Y, (w287471 (D := D)).2 p, ⟨IsUnit.of_mul_eq_one _ (w426225 _), w206903 Y⟩, e⟩
  obtain ⟨a, i⟩ := w553901 (D := D) h (w916007 m.1)
  obtain ⟨t1, t2⟩ := w648849 x m
  refine ⟨⟨IsUnit.of_mul_eq_one _ i, a⟩, fun B f => ⟨t1, ?_, (rank_mul_eq_right_of_isUnit_det _ (of B)
    (isUnit_det_of_right_inverse i)).trans f.2.2⟩, fun U => w841616 (D := D) h m⟩
  ext k j
  have u : w938593 L (v337716 J) fun k => B k j := (w957593 D J ▸ (w298448 (D := D) h).2 (funext fun k => by
    rw [w063846.w046811, w108612]; exact congrFun₂ f.2.1 k j) :)
  have := (w298448 (w915505 t1)).1 ((congrArg (· *ᵥ _) (w957593 D _)).trans
    ((w938593.w118672 (w906345 (w915505 t1)) (a.w246440 i (w906345 h)) (w957593 D _ ▸ t2 :) _).2 (a.up i u)))
  rw [w063846.w046811, w108612] at this
  exact congrFun this k


end w581521.L
