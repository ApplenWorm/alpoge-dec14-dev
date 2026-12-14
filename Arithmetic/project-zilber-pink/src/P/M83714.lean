import Mathlib
import P.M70692
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n]
theorem w965951 (x : Matrix m n ℝ) : ∃ (ι : Type) (s : Finset ι) (b : ι → ℝ) (l : ι → ℝ →ₗ[ℚ] ℚ),
    x = ∑ k ∈ s, b k • w343542 (x.map (l k)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  refine ⟨_, Finset.univ.biUnion fun p : m × n => (b.repr (x p.1 p.2)).support, b, b.coord, ?_⟩
  ext i j
  conv_lhs => rw [← b.linearCombination_repr (x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (x i j))
    (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (x p.1 p.2)).support) (Finset.mem_univ (i, j)))
    (fun k a => a • b k) fun _ _ => zero_smul _ _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, w343542, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
    mul_comm]
theorem w256375 {R : Type} [CommRing R] (a b : Matrix m n R) : (aᵀ * b).trace = (bᵀ * a).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]
theorem w575733 {R : Type} [Field R] (ν : Matrix m n R →ₗ[R] R) : ∃ μ : Matrix m n R, ∀ x, ν x = (μᵀ * x).trace := by
  classical
  refine ⟨of fun i j => ν (single i j 1), fun x => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, trace, diag, Matrix.mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem w523011 (μ x : Matrix m n ℚ) : ((w343542 μ)ᵀ * w343542 x).trace = ((μᵀ * x).trace : ℚ) := by
  simp [trace, w343542, Matrix.mul_apply]
omit [Fintype m] [Fintype n] in
theorem w853007 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ A : Matrix m n ℚ, (w343542 A).map l = A := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  refine ⟨l, fun A => ?_⟩
  ext i j
  have := w323329 l (A i j) 1
  rwa [mul_one, hl, mul_one] at this
def w380324 {R : Type} [CommRing R] (μ : Matrix m n R) : Matrix m n R →ₗ[R] R :=
  traceLinearMap _ R R ∘ₗ mulLeftLinearMap _ R μᵀ
omit [Fintype m] [Fintype n] in
theorem w720038 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → Matrix m n ℝ} {u : E}
    (h : w906474 ℝ f {u}) (h' : w906474 ℝ f' {u}) :
    w906474 ℝ (fun z => f z - f' z) {u} ∧ ∀ w, w069117 ℝ (fun z => f z - f' z) u w = w069117 ℝ f u w - w069117 ℝ f' u w := by
  refine ⟨fun i j => (h i j).sub (h' i j), fun w => ?_⟩
  ext i j
  simp only [w069117, of_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl
end

theorem w407149 : w275361 := by
  intro m n _ _
  have h1 : ∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), (∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) → x ∈ w821985 ℝ K :=
    fun K x h => by
      obtain ⟨ι, s, b, l, e⟩ := w965951 x
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (w706163 (h _))
  refine ⟨fun K x => ⟨fun hx => ?_, h1 K x⟩, fun N hN => ⟨(N.restrictScalars ℚ).comap (w007497 m n), le_antisymm
    (w133187 N LinearMap.id fun _ h => h) fun x hx => h1 _ x fun l => w540840 N (w343542 (x.map l)) fun φ hφ => ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      refine fun l => Set.mem_of_eq_of_mem ?_ (K.smul_mem (l 1) hA)
      ext i j
      exact (congrArg l (mul_one _).symm).trans ((w323329 l (A i j) 1).trans (mul_comm _ _))
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ K.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ K.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · obtain ⟨μ, hμ⟩ := w575733 φ
    obtain ⟨ι, s, b, l', e⟩ := w965951 μ
    rw [hμ, w256375, e, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, w243954, w256375, hN μ (fun y hy => (hμ y).symm.trans (hφ y hy)) _ x hx, map_zero,
      Rat.cast_zero, smul_zero]

theorem w737047 : w084190 := by
  intro w630743 w303567 G g r d e _ _ h S Γ hc hconn X v₀
  have z : ∀ {R : Type} [Field R] (u : w772616 g r R), w176804 R u u = 0 := fun u => sub_self _
  have w573381 := fun p hp => w720038 (f' := fun _ => w343542 v₀) (X.ran p hp).1 fun _ _ => analyticOnNhd_const
  have hb := fun p hp => w877928 ((2 : ℝ)⁻¹ • w176804 ℝ (w343542 v₀)) (X.ran p hp).1
  have hs := fun p hp => w720038 (X.ran p hp).2.1 (hb p hp).1
  refine ⟨⟨X.tow949109, fun x => X.v x - w343542 v₀, fun x => X.s₁ x - (2 : ℝ)⁻¹ • w601501 (w343542 v₀) (X.v x), X.s₂,
    fun γ => X.b γ + w154094 ℚ (X.π γ) * v₀ - v₀, fun γ => X.c γ + (2 : ℚ)⁻¹ • w601501 (X.b γ) (w154094 ℚ (X.π γ) * v₀) -
      (2 : ℚ)⁻¹ • w601501 v₀ (X.b γ + w154094 ℚ (X.π γ) * v₀), ⟨fun γ => ?_, fun γ δ => ?_, fun γ δ => ?_⟩,
    fun p hp => ⟨(w573381 p hp).1, (hs p hp).1, (X.ran p hp).2.2.1,
      (X.ran p hp).2.2.2.1.sub (IsSymm.smul (w573579 _ _) _), (X.ran p hp).2.2.2.2⟩, fun γ p hp => ?_,
    fun p hp w => ?_, fun β hβ => ?_⟩, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ((X.w692588.w419095 γ).add (IsSymm.smul (w573579 _ _) _)).sub (IsSymm.smul (w573579 _ _) _)
  · simp only [X.w692588.w108574, map_mul, w685378, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [← w541725 (X.π γ) (X.b δ), ← w541725 (X.π γ) v₀ (X.b δ + _)]
    simp only [X.w692588.w108574, X.w692588.w040872, map_mul, w685378, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, w968964,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
    module
  · obtain ⟨h1, h2, h3⟩ := X.law γ p hp
    refine ⟨?_, h2, ?_⟩
    · rw [h1, w388003, w283705, w632769, Matrix.mul_sub]
      abel
    · rw [h1, h3, ← w541725 (X.π γ) (w343542 v₀) (X.v p.2.1)]
      simp only [w388003, w283705, w088065, w816794, w632769, Rat.cast_inv, Rat.cast_ofNat]
      simp only [Matrix.mul_sub, w968964, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
      module
  · have h0 : ∀ w, w069117 ℝ (fun x => X.v x - w343542 v₀) p.2.1 w = w069117 ℝ X.v p.2.1 w := fun w => by
      rw [(w573381 p hp).2]
      ext i j
      simp [w069117]
    rw [h0, h0]
    refine ⟨(X.cr p hp w).1, ?_⟩
    rw [(X.cr p hp w).2, show w069117 ℝ (fun x => X.s₁ x - (2 : ℝ)⁻¹ • w601501 (w343542 v₀) (X.v x)) p.2.1 w = _ from (hs p hp).2 w,
      (hb p hp).2 _ rfl]
    simp only [w968964, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  · obtain ⟨C, hC⟩ := X.w609506 β hβ
    obtain ⟨C', hC'⟩ := w303567 g (fun u => X.pr (β u).2.1)
      (fun u hu => AnalyticAt.comp (f := β) (w219284 X.tow949109 (hβ.mem u hu)) (hβ.w464246 u hu))
      fun u hu => (X.w464246 _ (hβ.mem u hu)).2
    let l : v460876 g ℝ →ₗ[ℝ] ℝ := w380324 (w343542 v₀) ∘ₗ mulRightLinearMap _ ℝ (w343542 v₀) ∘ₗ
      (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ))
    refine ⟨max C (2 * C + 2 * (C' * ∑ i, ∑ j, |l (single i j 1)|)), fun u hu => ⟨le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (w996954 hu))), fun i j => ((hC u hu).2 i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have h1 : ((w343542 v₀)ᵀ * (w035300 (X.pr (β u).2.1) * w343542 v₀)).trace ≤ (C' * ∑ i, ∑ j, |l (single i j 1)|) * w927159 u := by
      refine (w593139 l (w990159 (X.pr (β u).2.1))).trans_le ?_
      rw [mul_right_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC' u hu).2 i j) (abs_nonneg _)
    have h2 := (w693779 (M := w035300 (X.pr (β u).2.1)) (w630743 g _ (X.w464246 _ (hβ.mem u hu)).2).2.1.2.2
      (X.v (β u).2.1 + w343542 v₀)).1
    have h3 := (hC u hu).1
    simp only [w978762, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, trace_add, trace_sub] at h2 h3 ⊢
    linarith

theorem w654521 : w387992 := by
  intro co mean w938861 w009343 w812100 G g r d e _ _ h S Γ hc hconn X
  refine ⟨fun μ hμ p hp q hq => ?_, fun μ hμ l => ?_⟩
  · let L : Γ → w772616 g r ℚ →ₗ[ℚ] ℚ := fun γ => w380324 μ ∘ₗ mulLeftLinearMap _ ℚ (w154094 ℚ (X.π γ))
    have hK : ∀ x, x ∈ ⨅ γ, LinearMap.ker (L γ) ↔ ∀ γ, w380324 μ (w154094 ℚ (X.π γ) * x) = 0 := fun x => Submodule.mem_iInf _
    obtain ⟨v₀, h0⟩ := w938861 g r Γ X.π X.b (⨅ γ, LinearMap.ker (L γ)) (mean G d e h S Γ hc hconn g X.tow949109) X.w692588.w108574
      fun ν hν => by
        have h1 := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := ν) hν
        clear hν
        induction h1 using Submodule.span_induction with
        | mem ν hν =>
          obtain ⟨γ, rfl⟩ := hν
          refine Set.mem_of_eq_of_mem (funext fun δ => ?_)
            ((v010477 X.π).sub_mem ((co g Γ X.π _ hμ).2.1 γ 1) ((v010477 X.π).algebraMap_mem (w380324 μ (X.b γ))))
          show w380324 μ _ = w380324 μ _ - w380324 μ _
          rw [mul_one, X.w692588.w108574, map_add, add_sub_cancel_left]
          rfl
        | zero => exact (v010477 X.π).zero_mem
        | add x y _ _ hx hy => exact (v010477 X.π).add_mem hx hy
        | smul c x _ hx => exact (v010477 X.π).smul_mem hx c
    obtain ⟨Y, t1, t2, w823203⟩ := w009343 G g r d e h S Γ hc hconn X v₀
    obtain ⟨y, -, hy⟩ := w812100 G g r d e h S Γ hc hconn Y (⨅ γ, LinearMap.ker (L γ)) (fun δ x hx => (hK _).2 fun γ => by
      rw [show Y.π = X.π from congrArg w949109.π t1, ← Matrix.mul_assoc, ← w685378, ← map_mul]
      exact (hK _).1 hx _) fun γ => (w823203 γ).1 ▸ h0 γ
    have h1 := Submodule.sub_mem _ (hy p hp) (hy q hq)
    rw [(t2 _).1, (t2 _).1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h1
    refine w133187 ⊥ (w380324 (w343542 μ)) (fun x hx => (w523011 μ x).trans (Rat.cast_eq_zero.2 ?_)) _ h1
    have := (hK _).1 hx 1
    rwa [map_one, w747523, Matrix.one_mul] at this
  · obtain ⟨p, hp⟩ := hconn.nonempty
    refine Set.mem_of_eq_of_mem (funext fun γ => ?_) ((v010477 X.π).sub_mem ((v010477 X.π).algebraMap_mem
      (l (w380324 μ (X.v p.2.1)))) (w260733 X.π (l ∘ₗ (w380324 μ ∘ₗ mulRightLinearMap _ ℝ (X.v p.2.1)).restrictScalars ℚ ∘ₗ w007497 _ _)))
    have h1 : w380324 μ (X.v (w177209 γ.1 p.2.1) - _) = 0 := hμ _ (hc.w050415 γ.1 γ.2 p hp) p hp
    have h2 : w343542 (w154094 ℚ (X.π γ)) = w154094 ℝ (X.π γ) := by
      ext i j
      simp [w343542, w154094]
    have h3 := (w523011 _ _).symm.trans (w243954 l μ (X.b γ))
    rw [(X.law γ p hp).1, map_sub, map_add] at h1
    refine (Rat.cast_injective h3).trans ?_
    show l (w380324 μ _) = l _ - l (w380324 μ (w343542 (w154094 ℚ (X.π γ)) * X.v p.2.1))
    rw [← map_sub, h2]
    exact congrArg l (by linarith)

theorem w907830 : w953824 := by
  intro w833574 w764216 G g r d e _ _ h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ N := fun p hp q hq => Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
  have w570428 : ∀ A : v460876 g ℝ, (∀ p ∈ S, ∀ q ∈ S, A * (X.v p.2.1 - X.v q.2.1) ∈ N) → ∀ x ∈ N, A * x ∈ N := fun A hA x hx =>
    Submodule.span_le (p := N.comap (mulLeftLinearMap _ ℝ A)) |>.2 (by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact hA p hp q hq) hx
  have w074350 := fun γ : Γ => w570428 (w154094 ℝ (X.π γ)) fun p hp q hq => by
    have : X.v (w177209 γ.1 p.2.1) - X.v (w177209 γ.1 q.2.1) ∈ N := n1 _ (hc.w050415 γ.1 γ.2 p hp) _ (hc.w050415 γ.1 γ.2 q hq)
    rwa [(X.law γ p hp).1, (X.law γ q hq).1, add_sub_add_right_eq_sub, ← Matrix.mul_sub] at this
  have w691979 := (w867817 X).1
  refine fun x hx => ⟨fun γ => w074350 γ x hx, fun p0 hp0 => w570428 _ (fun p hp q hq => w540840 N _ fun l hl => ?_) x hx⟩
  rw [Matrix.mul_sub, map_sub, sub_eq_zero]
  refine w833574 G d e h S Γ hc hconn.isPreconnected (fun p => (l ∘ₗ mulLeftLinearMap _ ℝ (w990159 (X.pr p0.2.1))) (X.v p.2.1))
    (fun p hp => w976008 _ fun i j => w691979 i j p hp) (fun β hβ hS => ?_) p hp q hq
  have hu := hS.self_of_nhds
  have hd := fun i j => (w096029 w691979 hβ hu i j 0 rfl).differentiableAt
  have hz := w268696 N hd _ (hS.mono fun t ht => n1 _ ht _ hu)
  have h1 := w271671 ((w764216 G d e h S Γ hc hconn g X.tow949109).1 p0 hp0 _ hu) l fun γ =>
    (hl _ (w074350 γ _ (hz 1))).trans (hl _ (hz 1)).symm
  have h2 := hl _ (hz (I * 1))
  rw [(w104524 X hβ hu 1).1, map_neg, neg_eq_zero] at h2
  rw [Matrix.sub_mul, map_sub, h2, sub_zero] at h1
  exact (w232046 _ hd 1).trans h1

theorem w278548 : w775530 := by
  intro mean w039537 w938861 w009343 w812100 d0 w201902 G g r d e _ _ h S Γ hc hconn X
  have hj := w201902 G g r d e h S Γ hc hconn X
  obtain ⟨d1, d2⟩ := d0 G g r d e h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ μ : w772616 g r ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) ↔
      ∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0 := fun μ =>
    ⟨fun h p hp q hq => h _ (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩), fun h x hx =>
      Submodule.span_le (p := LinearMap.ker (w380324 μ)) |>.2 (by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact h p hp q hq) hx⟩
  obtain ⟨B, hB⟩ := (w039537 _ _).2 N fun μ hμ l => (n1 _).2 (d1 _ (d2 μ ((n1 μ).1 hμ) l))
  obtain ⟨w702372, w308160⟩ := w853007 (m := w613553 g) (n := Fin r)
  have hst : Stab X.π B := fun γ x hx => by
    have := ((w039537 _ _).1 B _).1 (hB.ge ((hj _ (hB.le (w706163 hx))).1 γ)) w702372
    rwa [← w632769, w308160] at this
  obtain ⟨v₀, h0⟩ := w938861 g r Γ X.π X.b B (mean G d e h S Γ hc hconn g X.tow949109) X.w692588.w108574 fun ν hν => by
    obtain ⟨μ, hμ⟩ := w575733 ν
    have := d2 (w343542 μ) ((n1 _).1 (hB ▸ w133187 ⊥ (w380324 (w343542 μ)) fun x hx =>
      (w523011 μ x).trans (Rat.cast_eq_zero.2 ((hμ x).symm.trans (hν x hx))))) w702372
    simpa only [w308160, hμ] using this
  obtain ⟨Y, t1, t2, w823203⟩ := w009343 G g r d e h S Γ hc hconn X v₀
  have w059865 : Y.π = X.π := congrArg w949109.π t1
  have f670928 : Y.pr = X.pr := congrArg w949109.pr t1
  obtain ⟨y, w223984, y2⟩ := w812100 G g r d e h S Γ hc hconn Y B (w059865 ▸ hst) fun γ => (w823203 γ).1 ▸ h0 γ
  refine ⟨v₀, Y, B, y, ⟨t1, t2, w823203⟩, w059865 ▸ hst, fun γ => (w823203 γ).1 ▸ h0 γ, fun ν hν x hx => ?_, w223984,
    fun p hp => ⟨y2 p hp, fun x hx => ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := w575733 ν
    have h1 := (d0 G g r d e h S Γ hc hconn Y).1 μ (by simpa only [hμ] using hν)
    simp only [fun x => (t2 x).1, sub_sub_sub_cancel_right] at h1
    have h2 := (n1 _).2 h1 _ (hB ▸ w706163 hx)
    rwa [w523011, Rat.cast_eq_zero, ← hμ] at h2
  · rw [hB] at hx ⊢
    exact f670928 ▸ (hj x hx).2 p hp

end w228282.w468798
