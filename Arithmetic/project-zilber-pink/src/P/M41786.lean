import P.M24189
import P.M62028

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module
open Filter Topology
open NormedSpace (exp)
variable {D : w063846} {U : w508236 D.n} {x y : w295602 D.n ℝ}

theorem w078064 (h : D.w496948 U y) : D.w496948 (D.w481399 U) y :=
  ⟨h.1, fun z a w b => w860166.2 fun x c => by rw [v511422, w860166.1 a x c, w860166.1 b x c, w611040, zero_mulVec,
    mulVec_zero, add_zero], fun z a => w796401.2 fun x c => by
      rw [v511422, w796401.1 (w663332 a) x c, mulVec_zero, add_zero, w605519 x, w846479, neg_mulVec,
        w796401.1 (w663332 a) _ (w922871 h.2.2 x c), neg_zero]⟩
theorem w776037 (h : D.w107538 U = ⊥) : ∀ x ∈ w398963 U, ∀ z ∈ w398963 U, ad D.L ℝ x *ᵥ z = 0 :=
  fun x a z b => w796401.1 (w156905.2 (fun w c => w860166.2 fun v e =>
    h.le (Submodule.subset_span ⟨v, e, w, c, rfl⟩)) b) x a
theorem w645506 (h : y ∈ D.X) : D.w296332 y ↔ w398963 (D.v804134 y) ⊓ D.pp y = ⊥ := by
  have M := w958473 h
  refine ⟨fun c => eq_bot_iff.2 fun w a => neg_eq_zero.1 (by
    rw [← w769347 h a.2, w776037 c.2 y M.2.2 w a.1, mulVec_zero]), fun c => ⟨h, Submodule.span_eq_bot.2 ?_⟩⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  refine w860166.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ w398963 U}) ⟨(w078064 (w115923 M)).2.1, w796401.2 fun w e => ?_⟩ b) x a
  rw [w605519, neg_eq_zero]
  exact c.le ⟨w922871 (w115923 M).2.2 w e, w, rfl⟩

section
open scoped Matrix.Norms.Operator
theorem w039010 {n : ℕ} {V : Submodule ℝ (w295602 n ℝ)} {A : w427199 n ℝ} (h : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, exp A *ᵥ v ∈ V := by
  let S : Subalgebra ℝ (w427199 n ℝ) := ⟨⟨⟨⟨{A | ∀ v ∈ V, A *ᵥ v ∈ V}, fun a b v c => by
    rw [← mulVec_mulVec]; exact a _ (b v c)⟩, fun v c => (one_mulVec v).symm ▸ c⟩, fun a b v c =>
    (add_mulVec _ _ v).symm ▸ add_mem (a v c) (b v c), fun v _ => (zero_mulVec v).symm ▸ zero_mem V⟩, fun r v c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r c⟩
  exact NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional h
theorem w775315 {n : ℕ} (a : w295602 n ℝ →ₗ[ℝ] w427199 n ℝ) (P : w427199 n ℝ) (y : w295602 n ℝ) : ∃ f : w295602 n ℝ →L[ℝ] w295602 n ℝ,
    (∀ v, f v = P *ᵥ v + a v *ᵥ y) ∧ HasStrictFDerivAt (fun v => exp (a v) *ᵥ (y + P *ᵥ v)) f 0 := by
  let B : w427199 n ℝ →L[ℝ] w295602 n ℝ →L[ℝ] w295602 n ℝ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt exp (1 : w427199 n ℝ →L[ℝ] w427199 n ℝ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  exact ⟨_, fun v => by simp [B, add_comm]; rfl, ((B.hasStrictFDerivAt.comp 0 (h1.comp 0
    a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply ((B P).hasStrictFDerivAt.const_add y) :)⟩
end

theorem w623611 {V : Submodule ℝ (w295602 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) {O} (o : O ∈ 𝓝 y) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ x ∈ O, x ∈ D.X ∧ x ∈ V ∧ ad D.L ℝ t *ᵥ x = 0 := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := w775315 (w447472 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  obtain ⟨g, -, g2⟩ := w775315 (w447472 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) 0 y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← w945512, zero_mulVec, add_zero, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, w605519 (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2 g2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  have e0 : exp (ad D.L ℝ (ad D.L ℝ y *ᵥ 0)) = 1 := by rw [mulVec_zero, w611040, NormedSpace.exp_zero]
  simp only [map_zero, e0, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, w611040,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine ((ContinuousAt.comp (f := V.subtypeL) (x := 0) g2.continuousAt V.subtypeL.continuous.continuousAt).eventually_mem
    (by simpa [w611040] using o)).mono fun v a => ?_
  have k := w039010 (s _ (s y m v v.2))
  refine ⟨_, a, w421469 _ h, k y m, ?_⟩
  rw [hπ _ (by exact k _ (add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))))]
  refine ((w206903 _).w059037 _ _).symm.trans ?_
  rw [w605519 (_ + _), mulVec_add, mulVec_add, w567354, w769347 (x := ad D.L ℝ y *ᵥ _) h ⟨_, rfl⟩]
  simp

theorem w377192 (hc : Lie.w725101) (co : Lie.w264051) : F.w406020 := by
  refine fun D => ⟨?_, fun y h => (w645506 h).trans (by
    rw [← Submodule.finrank_eq_zero, w396689 (w115923 (w958473 h)), w063846.sd]; omega), fun U y h =>
      mem_closure_iff_nhds.2 fun O o => ?_⟩
  · have : Countable (w508236 D.n) := Function.Surjective.countable
      (f := fun s : Finset (w295602 D.n ℚ) => Submodule.span ℚ (s : Set (w295602 D.n ℚ))) fun U => IsNoetherian.noetherian U
    refine Set.MapsTo.countable_of_injOn (Set.mapsTo_univ D.v804134 _) (fun x a y b e => ?_) Set.countable_univ
    obtain ⟨c, c1, c2⟩ := v724479 hc co b.1 a.1
    have M := w958473 b.1
    exact sub_eq_zero.1 ((c2 ⊥ (fun _ _ z k => (congrArg _ k).trans (mulVec_zero _)) fun z k =>
      (congrArg _ k).trans (mulVec_zero _)).2 (((w645506 b.1).1 b).le ⟨(c2 _ (w383338 M.2.1) (w383338 M.2.1 y M.2.2)).1
        (sub_mem (e ▸ (w958473 a.1).2.2) M.2.2), c1⟩))
  have c : Continuous (ad D.L ℝ) := (w447472 D.L ℝ).continuous_of_finiteDimensional
  obtain ⟨p, p1, q, w087246, w837989⟩ := eventually_prod_iff.1 (nhds_prod_eq.ge ((((c.comp continuous_fst).add (continuous_const.add
    ((c.comp continuous_snd).pow 2))).matrix_det.continuousAt (x := (y, y))).eventually_ne (det_ne_zero_of_right_inverse
      (A := ad D.L ℝ y + (1 + ad D.L ℝ y ^ 2)) (B := 1 + ad D.L ℝ y ^ 2 - ad D.L ℝ y) (by
        linear_combination (norm := noncomm_ring) ad D.L ℝ y * (connectedComponentIn_subset _ _ h.1).1))))
  have d : y ∈ closure (w729349 '' (U : Set (w295602 D.n ℚ))) := by
    refine Submodule.span_induction (fun _ a => subset_closure a) (subset_closure ⟨0, U.zero_mem,
      funext fun _ => Rat.cast_zero⟩) (fun _ _ _ _ a b => map_mem_closure₂ continuous_add a b ?_)
      (fun t _ _ a => map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_) h.2.2
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, add_mem a b, w969224 u v⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, U.smul_mem t b, funext fun _ => Rat.cast_mul _ _⟩
  have f := w623611 h.1 (w383338 h.2.1) h.2.2 (inter_mem o w087246)
  rw [nhds_subtype_eq_comap, eventually_comap] at f
  obtain ⟨_, ⟨t1, t2⟩, t, w823203, rfl⟩ := mem_closure_iff_nhds.1 d _ (p1.and f)
  obtain ⟨x, ⟨x0, x1⟩, w838305, w862646, w023185⟩ := t2 ⟨_, w663332 w823203⟩ rfl
  refine ⟨x, x0, ⟨w838305, sub_mem w862646 h.2.2⟩, (w645506 w838305).2 (eq_bot_iff.2 fun w a => eq_zero_of_mulVec_eq_zero (w837989 t1 x1) ?_)⟩
  have z : ∀ w, w ∈ w398963 (Submodule.comap (ad D.L ℚ t).mulVecLin ⊥) ↔ ad D.L ℝ (w729349 t) *ᵥ w = 0 := fun w => by
    rw [w034229, w691207, eq_bot_iff.2 (w934931.2 fun v (e : v = 0) => e ▸ funext fun _ => Rat.cast_zero),
      Submodule.mem_bot]
  show (ad D.L ℝ (w729349 t) + (1 + ad D.L ℝ x ^ 2)) *ᵥ w = 0
  rw [add_mulVec, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, w769347 w838305 a.2, add_neg_cancel, add_zero]
  refine (z w).1 (w156905.2 (sInf_le (s := {U | D.Sub U ∧ x ∈ w398963 U}) ⟨fun u b v e => ?_, (z x).2 w023185⟩) a.1)
  replace b : ad D.L ℚ t *ᵥ u = 0 := b
  replace e : ad D.L ℚ t *ᵥ v = 0 := e
  show ad D.L ℚ t *ᵥ ad D.L ℚ u *ᵥ v = 0
  rw [v511422, b, e, w611040, zero_mulVec, mulVec_zero, add_zero]

end w581521.L
