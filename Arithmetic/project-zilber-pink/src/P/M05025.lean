import P.M46436
import P.M31208

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem w884366 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} (h : DifferentiableAt ℂ f x)
    (y : E) : HasDerivAt (fun t : ℂ => f (x + t • y)) (fderiv ℂ f x y) 0 := h.hasFDerivAt.hasLineDerivAt y

theorem w992608 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : ∀ᶠ T' : w300491 (g + r) in 𝓝 T, T'.IsSymm → T' ∈ w982834 g r := by
  have hc : Continuous fun z : w300491 (g + r) × (Fin g → ℝ) => z.2 ⬝ᵥ ((v918804 z.1).map im) *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_fst.matrix_submatrix _ _).matrix_map continuous_im).matrix_mulVec continuous_snd)
  have := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := T)
    (P := fun T' m => 0 < m ⬝ᵥ ((v918804 T').map im) *ᵥ m) fun m hm =>
      hc.continuousAt.eventually (lt_mem_nhds (by
        have : m ≠ 0 := by rintro rfl; simp at hm
        exact hT.2.2.dotProduct_mulVec_pos this))
  refine this.mono fun T' h hs => ⟨hs, hs.submatrix _, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · exact isHermitian_iff_isSymm.2 ((hs.submatrix _).map _)
  · have n0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have := h (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    have i0 := inv_pos.2 n0
    exact (mul_pos_iff_of_pos_left i0).1 ((mul_pos_iff_of_pos_left i0).1 this)
theorem w815954 {T Δ : w300491 (g + r)} (hT : T ∈ w982834 g r) (hΔ : Δ.IsSymm) :
    Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝[w982834 g r] T) := by
  have c : Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝 T) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 T (by simp)
  exact tendsto_nhdsWithin_iff.2 ⟨c, (c.eventually (w992608 hT)).mono fun t h => h (hT.1.add (hΔ.smul t))⟩
abbrev w989181 (G : ℕ) := Fin G → Fin G → ℂ
theorem w306044 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → w989181 G} {w : E}
    (h : DifferentiableAt ℂ β w) (y : E) (i j : Fin G) : fderiv ℂ β w y i j = fderiv ℂ (fun s => β s i j) w y := by
  rw [((hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h.hasFDerivAt i)) j).fderiv]; rfl
theorem w182555 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → w989181 G} {w : E}
    (h : DifferentiableAt ℂ β w) (hs : ∀ᶠ s in 𝓝 w, (Matrix.of (β s)).IsSymm) (y : E) :
    (Matrix.of (fderiv ℂ β w y)).IsSymm := by
  ext i j
  simp only [transpose_apply, of_apply, w306044 h]
  have e : (fun s => β s j i) =ᶠ[𝓝 w] fun s => β s i j := hs.mono fun s e => e.apply i j
  rw [e.fderiv_eq]
theorem w823431 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → w300491 G} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun s => β s i j) w) : AnalyticAt ℂ (fun s i j => β s i j) w :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j
theorem w722007 (l : w326116) {𝔩 : Lie (g + r)} {T Δ : w300491 (g + r)} (h : w496948 𝔩 T) (hΔ : Δ ∈ w481299 𝔩 T) : Δ.IsSymm := by
  obtain ⟨D, Φ, Ξ, c⟩ := l.w447628 g r 𝔩 T h
  obtain ⟨w802905, -, w179563, w413218, w225275⟩ := c.op
  obtain ⟨y, rfl⟩ := ((c.tan 0 w179563).2 Δ).1 (by rwa [w413218])
  exact w182555 (w823431 fun i j => c.w464246 i j 0 w179563).differentiableAt
    (Filter.mem_of_superset (w802905.mem_nhds w179563) fun s hs => (w225275 ▸ Set.mem_image_of_mem Φ hs : Φ s ∈ v460018 𝔩 T).1.1) y
theorem w341602 (w747348 : w971503) (M : ℕ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (k : w247873 g r M) :
    AnalyticAt ℂ (fun T' : w989181 (g + r) => co M (Matrix.of T') k) T := ((w747348 g r).1 T hT).2.2.1 _
theorem w569780 (w747348 : w971503) {M : ℕ} {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {c₀ : w247873 g r M} (h0 : co M T c₀ ≠ 0) (k : w247873 g r M) :
    AnalyticAt ℂ (fun T' : w989181 (g + r) => F.v343061 (co M) c₀ (Matrix.of T') k) T := (w341602 w747348 M hT k).div (w341602 w747348 M hT c₀) h0
theorem w108093 (w747348 : w971503) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) {T : w300491 (g + r)}
    (hT : T ∈ w982834 g r) {c₀ : w247873 g r M} (h0 : co M T c₀ ≠ 0) : ∃ L : w300491 (g + r) →ₗ[ℂ] w247873 g r M → ℂ,
    (∀ Δ, v680926 (F.v343061 (co M) c₀) T Δ = L Δ) ∧ ∀ Δ : w300491 (g + r), Δ.IsSymm → L Δ = 0 → Δ = 0 := by
  refine ⟨LinearMap.pi fun k => (fderiv ℂ (fun T' : w989181 (g + r) => F.v343061 (co M) c₀ (Matrix.of T') k) T).toLinearMap,
    fun Δ => funext fun k => (w884366 (w569780 w747348 hT h0 k).differentiableAt Δ).deriv, fun Δ hs h => ?_⟩
  have hd : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) _ 0 := fun k => w884366 (w341602 w747348 M hT k).differentiableAt Δ
  refine w841755.w729444 T hT Δ (deriv (fun t : ℂ => co M (T + t • Δ) c₀) 0 / co M T c₀) hs fun k => ?_
  have e1 : HasDerivAt (fun t : ℂ => co M (T + t • Δ) k / co M (T + t • Δ) c₀) 0 0 := by
    have := w884366 (w569780 w747348 hT h0 k).differentiableAt Δ
    rwa [show fderiv ℂ (fun T' : w989181 (g + r) => F.v343061 (co M) c₀ (Matrix.of T') k) T Δ = 0 from congrFun h k] at this
  have e2 := e1.unique ((hd k).fun_div (hd c₀) (by simpa using h0))
  rw [(hd k).deriv, (hd c₀).deriv]
  simp only [zero_smul, add_zero] at e2
  have := (div_eq_zero_iff.1 e2.symm).resolve_right (pow_ne_zero _ h0)
  field_simp
  linear_combination this
def w906326 (g r : ℕ) : w300491 r →ₗ[ℂ] w300491 (g + r) where
  toFun := v394629 g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [v394629]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [v394629]
theorem w669583 {S : w300491 r} (h : v394629 g S = 0) : S = 0 := by
  ext i j
  simpa [v394629] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
def w827376 {M : ℕ} (S : w599178 r ℚ) (k : w247873 g r M) : ℚ := v821038 k.1 ⬝ᵥ S *ᵥ v821038 k.1
theorem w718736 (l : w326116) (w747348 : w971503) {M : ℕ} {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (c₀ : w247873 g r M) {S : w599178 r ℚ}
    (hS : S.IsSymm) (k : w247873 g r M) : v680926 (F.v343061 (co M) c₀) T (v394629 g ((Real.pi * I : ℂ)⁻¹ • v708981 (w343542 S))) k =
      ((w827376 S k - w827376 S c₀ : ℚ) : ℂ) * F.v343061 (co M) c₀ T k := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ (t : ℂ) k, co M (T + t • v394629 g ((Real.pi * I : ℂ)⁻¹ • v708981 (w343542 S))) k = co M T k * cexp (w827376 S k * t) :=
    fun t k => by
      obtain ⟨c1, c2, w915672, w905775⟩ := w949853 l hT (S := t • (Real.pi * I : ℂ)⁻¹ • v708981 (w343542 S)) ((((hS.map _).map _).smul _).smul _)
      have q : (fun j => (v821038 k.1 j : ℂ)) ⬝ᵥ v708981 (w343542 S) *ᵥ (fun j => (v821038 k.1 j : ℂ)) = w827376 S k := by
        simp [w827376, v708981, w343542, dotProduct, mulVec]
      rw [show t • v394629 g ((Real.pi * I : ℂ)⁻¹ • v708981 (w343542 S)) = v394629 g _ from ((w906326 g r).map_smul t _).symm,
        (((w747348 g r).1 _ c1).2.2.2 M k).1, (((w747348 g r).1 _ hT).2.2.2 M k).1, c2, w915672, w905775, add_mulVec, dotProduct_add,
        add_div, w795808, mul_assoc, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, q]
      congr 2
      rw [ex]; congr 1; simp only [smul_eq_mul]; field_simp
  have e2 : (fun t : ℂ => F.v343061 (co M) c₀ (T + t • v394629 g ((Real.pi * I : ℂ)⁻¹ • v708981 (w343542 S))) k) =
      fun t => F.v343061 (co M) c₀ T k * cexp (((w827376 S k - w827376 S c₀ : ℚ) : ℂ) * t) := by
    ext t; simp only [F.v343061, e]; push_cast; rw [sub_mul, Complex.exp_sub, mul_div_mul_comm]
  rw [v680926, e2, ((((hasDerivAt_id' (0 : ℂ)).const_mul _).cexp).const_mul _).deriv]
  simp [mul_comm]

end w228282
