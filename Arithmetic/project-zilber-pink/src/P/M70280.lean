import P.M37873
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w232605 (R : Type) [Field R] (γ : w467740 g) : w154094 R γ ∈ symplecticGroup (Fin g) R := by
  have h := congrArg (fun x : v460876 g ℤ => x.map (Int.castRingHom R)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, map_J] at h
  exact SymplecticGroup.mem_iff.2 h
theorem w155566 (R : Type) [Field R] (γ : w467740 g) : (w154094 R γ)⁻¹ = w154094 R γ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← w192163, mul_inv_cancel, w081574])

theorem w628025 : w342442 := by
  intro m1 w066881 _ dg g r Γ _ π b c B L A a ha ⟨s₀, t₀, w254759, w574193⟩ x hx S hS
  classical
  let W := ℚ × ↥(w660852 g ℚ) × w772616 g r ℚ × w599178 r ℚ
  let Y : W →ₗ[ℚ] v460876 (g + r) ℚ := w906864 m1 ℚ ∘ₗ LinearMap.id.prodMap ((w660852 g ℚ).subtype.prodMap LinearMap.id)
  have hY : ∀ w : W, Y w = v602622 w.1 w.2.1.1 w.2.2.1 w.2.2.2 := fun _ => rfl
  obtain ⟨n, ⟨β⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℚ W) := ⟨_, ⟨Module.finBasis ℚ W⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : Γ → v460876 (g + r) ℚ, ∀ γ, G γ = v453658 (w154094 ℚ (π γ)) (b γ) (c γ) := ⟨_, fun _ => rfl⟩
  have hc : ∀ γ (w : W), G γ * Y w * (G γ)⁻¹ - Y w = v602622 0 (w919917 ℚ (π γ) w.2.1.1 - w.2.1.1)
      (w154094 ℚ (π γ) * w.2.2.1 - w.2.2.1 + (w.1 • b γ - w919917 ℚ (π γ) w.2.1.1 * b γ))
      (w601501 (b γ) (w154094 ℚ (π γ) * w.2.2.1) - (2 : ℚ)⁻¹ • w601501 (b γ) (w919917 ℚ (π γ) w.2.1.1 * b γ) + (2 * w.1) • c γ) := by
    intro γ w
    obtain ⟨w456038, -, w475049⟩ := (w066881 g r).1 ℚ
    have u := SymplecticGroup.symplectic_det ((w456038 _).2 ⟨_, w232605 ℚ (π γ), b γ, c γ, A.w692588.w419095 γ, hG γ⟩).1
    rw [hY, hG, (w475049 _ (w232605 ℚ (π γ)) (b γ) (c γ)).2.2 _ _ _ _ w.2.1.2, ← hG, Matrix.mul_nonsing_inv_cancel_right _ _ u,
      w979114 m1, w155566, sub_self]
    congr 1 <;> rw [w919917] <;> abel
  have key : (fun k => v602622 0 a x S * Y (β k) - Y (β k) * v602622 0 a x S) ∈
      Submodule.span ℚ (Set.range fun γ k => G γ * Y (β k) * (G γ)⁻¹ - Y (β k)) := by
    refine w540840 _ _ fun φ hφ => ?_
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin n → (ℚ × v460876 g ℚ × w772616 g r ℚ × w599178 r ℚ) →ₗ[ℚ] ℚ,
        ∀ F : Fin n → ℚ × v460876 g ℚ × w772616 g r ℚ × w599178 r ℚ, φ (fun k => w906864 m1 ℚ (F k)) = ∑ k, ψ k (F k) :=
      ⟨fun k => φ ∘ₗ LinearMap.single ℚ (fun _ => v460876 (g + r) ℚ) k ∘ₗ w906864 m1 ℚ, fun F => by
        rw [← Finset.univ_sum_single (fun k => w906864 m1 ℚ (F k)), map_sum]; rfl⟩
    obtain ⟨w155750, w997924, w693812, hψ'⟩ : ∃ (w155750 : Fin n → v460876 g ℚ →ₗ[ℚ] ℚ) (w997924 : Fin n → w772616 g r ℚ →ₗ[ℚ] ℚ)
        (w693812 : Fin n → w599178 r ℚ →ₗ[ℚ] ℚ), ∀ (a' : Fin n → v460876 g ℚ) (v' : Fin n → w772616 g r ℚ) (S' : Fin n → w599178 r ℚ),
        φ (fun k => v602622 0 (a' k) (v' k) (S' k)) = ∑ k, (w155750 k (a' k) + w997924 k (v' k) + w693812 k (S' k)) :=
      ⟨fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _, fun a' v' S' =>
        (hψ fun k => (0, a' k, v' k, S' k)).trans (Finset.sum_congr rfl fun k _ => by
          simp only [LinearMap.comp_apply, ← map_add, LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk_add_mk,
            add_zero, zero_add])⟩
    have w057948 : ∀ z : v460876 g ℚ, w201609 π fun γ => w919917 ℚ (π γ) z := fun z =>
      (w845401.mul (w281734 z)).mul fun i j => w698356 (w383128 (w845401 i j)) fun γ => by simp only [map_inv]
    have hd := dg g r Γ π b c B L A (fun _ => ∑ k, (2 * (β k).1) • w693812 k)
      (fun γ => ∑ k, (-(2 : ℚ)⁻¹) • ((w176804 ℚ).compr₂ (w693812 k)).compl₂
        (mulLeftLinearMap (Fin r) ℚ (w919917 ℚ (π γ) (β k).2.1.1)))
      (fun γ => ∑ k, ((β k).1 • w997924 k - w997924 k ∘ₗ mulLeftLinearMap (Fin r) ℚ (w919917 ℚ (π γ) (β k).2.1.1) +
        w693812 k ∘ₗ (w176804 ℚ).flip (w154094 ℚ (π γ) * (β k).2.2.1)))
      (fun γ => ∑ k, (w155750 k (w919917 ℚ (π γ) (β k).2.1.1 - (β k).2.1.1) + w997924 k (w154094 ℚ (π γ) * (β k).2.2.1 - (β k).2.2.1)))
      (fun _ => w107541 _)
      (fun y z => w698356 (w473002 fun k => w340233 (w107541 (-(2 : ℚ)⁻¹))
        (((w057948 (β k).2.1.1).mul (w281734 z)).v957874 (w693812 k ∘ₗ w176804 ℚ y))) fun γ => by
          rw [LinearMap.sum_apply, LinearMap.sum_apply]; rfl)
      (fun y => w698356 (w473002 fun k => w305053 (w820338 (w107541 ((β k).1 * w997924 k y))
        (((w057948 (β k).2.1.1).mul (w281734 y)).v957874 (w997924 k)))
        ((w845401.mul (w281734 (β k).2.2.1)).v957874 (w693812 k ∘ₗ w176804 ℚ y))) fun γ => by rw [LinearMap.sum_apply]; rfl)
      (w473002 fun k => w305053 (w201609.v957874 (fun i j => w820338 (w057948 (β k).2.1.1 i j) (w107541 _)) (w155750 k))
        (w201609.v957874 (fun i j => w820338 ((w845401.mul (w281734 (β k).2.2.1)) i j) (w107541 _)) (w997924 k)))
      (fun γ => by
        have h1 := hφ _ (Submodule.subset_span ⟨γ, rfl⟩)
        simp only [hc] at h1
        rw [hψ'] at h1
        rw [← h1]
        simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply, w853254,
          mulLeftLinearMap_apply, smul_eq_mul]
        ring)
    have e1 := (hd 1).1 S hS
    have e2 := ((hd 1).2.1 x hx).2
    have w694113 : ∑ k, (w155750 k (a * (β k).2.1.1 - (β k).2.1.1 * a) + w997924 k (a * (β k).2.2.1)) = 0 := by
      have h1 : ∀ v : w772616 g r ℚ, a * v = ∑ γ ∈ s₀, t₀ γ • (w154094 ℚ (π γ) * v - v) := fun v => by
        conv_lhs => rw [w254759]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      simp only [w574193, h1, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun γ _ => by rw [← Finset.smul_sum, (hd γ).2.2, smul_zero]
    have w033666 := fun k => w474558 m1 (c := 0) (v := x) (S := S) (c' := (β k).1) (a' := (β k).2.1.1) (v' := (β k).2.2.1)
      (S' := (β k).2.2.2) ha (β k).2.1.2
    simp only [hY, w033666]
    rw [hψ', ← add_zero (0 : ℚ), ← add_zero (0 + 0 : ℚ)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg₂ _ e1 e2) w694113)
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, w853254, mulLeftLinearMap_apply, smul_eq_mul, map_one, w919917,
      inv_one, w081574, Matrix.one_mul, Matrix.mul_one]
    ring
  obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 key
  refine ⟨t.support, t, fun Z ⟨w512847, c₀, hc₀⟩ => ?_⟩
  obtain ⟨a', v', S', h1, -, rfl⟩ := ((m1 g r).2.1 ℚ Z (-c₀)).1 ⟨w512847, by simpa only [neg_neg] using hc₀⟩
  have hD : (LinearMap.mulLeft ℚ (v602622 0 a x S) - LinearMap.mulRight ℚ (v602622 0 a x S)) ∘ₗ Y =
      ∑ γ ∈ t.support, t γ • (LinearMap.mulRight ℚ (G γ)⁻¹ ∘ₗ LinearMap.mulLeft ℚ (G γ) - LinearMap.id) ∘ₗ Y :=
    β.ext fun k => by
      have h2 := congrFun ht k
      rw [Finsupp.sum, Finset.sum_apply] at h2
      rw [LinearMap.sum_apply]
      exact h2.symm
  have h3 := LinearMap.congr_fun hD (-c₀, ⟨a', h1⟩, v', S')
  rw [LinearMap.sum_apply] at h3
  simp only [← hG]
  exact h3

open scoped MatrixOrder ComplexOrder in
theorem w254369 : w700561 := by
  intro l1 w924829 g r 𝔫 τ N x hn hN
  obtain ⟨hcc, -, hQ, w557112, -⟩ := (l1 g).1 τ hn.1
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have ht : ∀ z : v460876 g ℝ, (v708981 z)ᴴ = v708981 zᵀ := fun z => by ext i j; simp [v708981]
  have hQ' : v708981 (w814766 τ) = (v708981 P)ᴴ * v708981 P := by rw [ht, ← w203413, hP]; rfl
  have w799057 : ∀ z : w772616 g r ℂ, (zᴴ * (v708981 (w814766 τ) * z)).trace = 0 → z = 0 := fun z hz => by
    rw [hQ', Matrix.mul_assoc, ← Matrix.mul_assoc zᴴ, ← conjTranspose_mul, trace_conjTranspose_mul_self_eq_zero_iff] at hz
    have h1 : v708981 (w814766 τ)⁻¹ * v708981 (w814766 τ) = 1 := by
      rw [← w203413, Matrix.nonsing_inv_mul _ (by rw [w557112]; exact isUnit_one)]
      exact Matrix.map_one _ ofReal_zero ofReal_one
    rw [← Matrix.one_mul z, ← h1, hQ', Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]
  have hadj : ∀ a ∈ w228282.v015092 𝔫, ∃ a' ∈ w228282.v015092 𝔫, aᴴ * v708981 (w814766 τ) = v708981 (w814766 τ) * a' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A, hA, rfl⟩ := hz
      refine ⟨_, w173408 ((w924829 g 𝔫 τ hn).1 _ (w884038 (U := 𝔫.toSubmodule) hA)), ?_⟩
      have w217862 := eq_neg_of_add_eq_zero_left (w666946 (Rat.castHom ℝ).toAddMonoidHom (hn.2.1 A hA))
      change (A.map (Rat.cast : ℚ → ℝ))ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * A.map (Rat.cast : ℚ → ℝ)) at w217862
      rw [w228282.toC, ← w276835, ht, ← w203413, ← w203413, w814766, Matrix.mul_neg, ← Matrix.mul_assoc, w217862, Matrix.neg_mul,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc (w040329 τ), Matrix.mul_assoc _ (w040329 τ), ← Matrix.mul_assoc (w040329 τ) (w040329 τ),
        hcc, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', h1, h2⟩ := hy
      obtain ⟨z', h3, h4⟩ := hz
      exact ⟨_, add_mem h1 h3, by rw [conjTranspose_add, Matrix.add_mul, h2, h4, Matrix.mul_add]⟩
    | smul t y _ hy =>
      obtain ⟨y', h1, h2⟩ := hy
      exact ⟨star t • y', Submodule.smul_mem _ _ h1, by rw [conjTranspose_smul, Matrix.smul_mul, h2, Matrix.mul_smul]⟩
  let β : LinearMap.BilinForm ℝ (w772616 g r ℂ) := LinearMap.mk₂ ℝ (fun u w => (wᴴ * (v708981 (w814766 τ) * u)).trace.re)
    (fun _ _ _ => by simp only [Matrix.mul_add, trace_add, add_re])
    (fun _ _ _ => by simp only [Matrix.mul_smul, trace_smul, smul_re])
    (fun _ _ _ => by simp only [conjTranspose_add, Matrix.add_mul, trace_add, add_re])
    (fun _ _ _ => by simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_re])
  have hβ : ∀ u w, β u w = (wᴴ * (v708981 (w814766 τ) * u)).trace.re := fun _ _ => rfl
  have hrefl : β.IsRefl := fun u w h => by
    rw [hβ] at h ⊢
    rw [← h, ← conj_re, ← star_def, ← trace_conjTranspose, hQ']
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have w118788 : ∀ y ∈ β.orthogonal (N.restrictScalars ℝ), ∀ z ∈ N, (yᴴ * (v708981 (w814766 τ) * z)).trace = 0 := by
    intro y hy z hz
    have h1 : β z y = 0 := hy z hz
    have h2 : β (I • z) y = 0 := hy _ (N.smul_mem I hz)
    rw [hβ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at h2
    exact Complex.ext h1 h2
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := N.restrictScalars ℝ) hrefl).2
    (Submodule.disjoint_def.2 fun z h1 h2 => w799057 z (w118788 z h2 z h1))
  obtain ⟨n, hn', y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  refine ⟨y, by rwa [add_sub_cancel_right], fun a ha => w799057 _ ?_⟩
  obtain ⟨a', h1, h2⟩ := hadj a ha
  have h3 : a * y ∈ N := by
    have := N.sub_mem (hN a ha).1 ((hN a ha).2 n hn')
    rwa [Matrix.mul_add, add_sub_cancel_left] at this
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, h2, Matrix.mul_assoc]
  exact w118788 y hy _ ((hN a' h1).2 _ h3)

theorem w082439 (w924829 : w311857) {𝔫 : Lie g} {τ : w300491 g} (hn : w810138.w496948 𝔫 τ) :
    (∀ Y ∈ w228282.v015092 𝔫, (∀ Z ∈ w228282.v015092 𝔫, (Z * Y).trace = 0) → Y = 0) ∧ ∃ p : v460876 g ℂ →ₗ[ℂ] v460876 g ℂ,
      ∀ Y, p Y ∈ w228282.v015092 𝔫 ∧ ∀ Z ∈ w228282.v015092 𝔫, (Z * (Y - p Y)).trace = 0 := by
  have h1 : ∀ Y ∈ w228282.v015092 𝔫, (∀ Z ∈ w228282.v015092 𝔫, (Z * Y).trace = 0) → Y = 0 := fun Y hY h =>
    (Submodule.mem_bot ℂ).1 (w699484 ⊥ Y fun l => by
      have h2 := (w924829 g 𝔫 τ hn).2.1 _ (w884038 (U := 𝔫.toSubmodule) (w210872 hY l)) fun Z w512847 =>
        w144677 (U := 𝔫.toSubmodule) (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ
          LinearMap.mulLeft ℝ ((Y.map l).map Rat.cast))) (fun A hA => by
            change ((Y.map l).map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ)).trace = 0
            have h3 : (Y.map l * A).trace = 0 := by
              rw [trace_mul_comm, ← w869529, ← AddMonoidHom.map_trace l]
              exact (congrArg l (h _ (w338315 hA))).trans (map_zero l)
            rw [← v146168]
            exact (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm.trans (by rw [h3, map_zero])) w512847
      rw [← w276835, h2]
      exact (Submodule.mem_bot ℂ).2 (Matrix.map_zero _ ofReal_zero))
  let β : LinearMap.BilinForm ℂ (v460876 g ℂ) := (LinearMap.mul ℂ (v460876 g ℂ)).compr₂ (Matrix.traceLinearMap _ ℂ ℂ)
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := β) (W := w228282.v015092 𝔫)
    fun u w h => (trace_mul_comm w u).trans h).2 (Submodule.disjoint_def.2 fun z h2 h3 => h1 z h2 h3)
  refine ⟨h1, (w228282.v015092 𝔫).projection _ hc, fun Y => ⟨Submodule.projection_apply_mem hc Y, ?_⟩⟩
  refine (Submodule.projection_apply_eq_zero_iff hc).1 ?_
  rw [map_sub, Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc Y), sub_self]

theorem w810760 {𝔫 : Lie g} {a : v460876 g ℂ}
    (h : ∀ z : v460876 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * w228282.toC z = w228282.toC z * a) (z : v460876 g ℂ)
    (hz : ∀ b ∈ w228282.v015092 𝔫, z * b = b * z) : a * z = z * a :=
  w860166.1 (w699484 (w481399 a) z fun l => w860166.2 (h _ fun b hb => by
    rw [← w973129, ← w869529]
    exact congrArg (fun x : v460876 g ℂ => x.map l) (hz _ (w338315 hb))))

theorem w918265 : w468159 := by
  intro _ w924829 g 𝔫 τ a hn ha h1 h2
  obtain ⟨nd, p, hp⟩ := w082439 w924829 hn
  obtain ⟨w456038, w475049⟩ := hp a
  generalize p a = n at w456038 w475049
  have s1 : w238469 (a - n) := (w660852 g ℂ).sub_mem ha (w551332 hn.2.1 w456038)
  have c1 : ∀ b ∈ w228282.v015092 𝔫, (a - n) * b = b * (a - n) := fun b hb => by
    refine sub_eq_zero.1 (nd _ ?_ fun Z w512847 => ?_)
    · convert (w228282.v015092 𝔫).sub_mem (h2 b hb) (w267521 w456038 hb) using 1
      noncomm_ring
    · rw [← w475049 _ (w267521 hb w512847)]
      generalize a - n = ζ
      simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm b, Matrix.mul_assoc]
  have c2 : ∀ z : v460876 g ℂ, (∀ b ∈ w228282.v015092 𝔫, z * b = b * z) → (a - n) * z = z * (a - n) := fun z hz => by
    rw [Matrix.sub_mul, Matrix.mul_sub, w810760 h1 z hz, hz n w456038]
  refine ⟨a - n, by rwa [sub_sub_cancel], s1, ?_, c1, c2, fun y hy => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := (w924829 g 𝔫 τ hn).2.2.2.2.1
    have h3 := c2 (v708981 (w040329 τ - A)) fun b hb => w860166.1 (w121806 (w481399 _) (fun B hB => w860166.2 (by
      rw [w228282.toC, ← w276835, ← w203413, ← w203413, (hA' _ (w884038 (U := 𝔫.toSubmodule) hB)).1])) hb)
    rw [w199307, Matrix.mul_sub (a - n), Matrix.sub_mul _ _ (a - n), c1 _ (w173408 hA)] at h3
    exact sub_left_injective h3
  · have e : ∀ b : v460876 g ℂ, w238469 b → b * (vecMulVec y y * J (Fin g) ℂ) - vecMulVec y y * J (Fin g) ℂ * b =
        (vecMulVec (b *ᵥ y) y + vecMulVec y (b *ᵥ y)) * J (Fin g) ℂ := fun b hb => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hb, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul y y bᵀ, vecMul_transpose, Matrix.add_mul]
    have h3 := c2 (vecMulVec y y * J (Fin g) ℂ) fun b hb => (sub_eq_zero.1 (by
      rw [e b (w551332 hn.2.1 hb), hy b hb]; simp)).symm
    rw [← sub_eq_zero, e _ s1] at h3
    have h4 := congrArg (fun X : v460876 g ℂ => X * J (Fin g) ℂ) h3
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at h4
    by_cases h0 : y = 0
    · rw [h0, mulVec_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    generalize (a - n) *ᵥ y = u at h4
    have h5 : ∀ i, u i * y j + y i * u j = 0 := fun i => congrFun (congrFun h4 i) j
    have w911673 : u j = 0 := (mul_eq_zero.1 (show u j * y j = 0 by linear_combination h5 j / 2)).resolve_right hj
    ext i
    exact (mul_eq_zero.1 (show u i * y j = 0 by linear_combination h5 i - y i * w911673)).resolve_right hj

end w228282.w468798.w799655
