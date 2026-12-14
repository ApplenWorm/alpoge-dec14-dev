import Mathlib
import P.M88794
import P.M95539
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w601398 : w764685 := by
  intro w630743 w030712 w437510 w036782 w896944 w433867 w531508 g d e _ _ h S Γ hcov hconn g' X 𝔫 hn p hp 𝔪 hm
  set L := w600514 (𝔫 : Set (v460876 g' ℚ)) with hL
  let w370980 : w052118 g d e → v460876 g' ℝ := fun q => w990159 (X.pr q.2.1)
  have hsq : ∀ q ∈ S, w370980 q * w370980 q = -1 := fun q hq => (w630743 g' _ (X.w464246 q hq).2).2.1.1
  have w504272 : ∀ q ∈ S, v645707 (w370980 q) L := fun q hq => hn.normal _ ⟨q, hq, rfl⟩
  have w641150 : ∀ q ∈ S, w370980 q - w370980 p ∈ L := fun q hq => hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  obtain ⟨hi1, w264240⟩ := w531508 g' (w370980 p) L (hsq p hp) (w896944 g' 𝔫).1 (w504272 p hp)
  set 𝔦 := (L ⊓ pp (w370980 p)) ⊔ w162415 ((L ⊓ pp (w370980 p) : Submodule ℝ _) : Set (v460876 g' ℝ)) with w485248
  have hle : ∀ L' : Submodule ℝ (v460876 g' ℝ), L ⊓ pp (w370980 p) ≤ L' → (∀ a ∈ L', ∀ b ∈ L', a * b - b * a ∈ L') →
      𝔦 ≤ L' := fun L' h1 h2 => sup_le h1 (Submodule.span_le.2 (by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact h2 a (h1 ha) b (h1 hb)))
  have w935669 := hle L inf_le_left (w896944 g' 𝔫).1
  have w588651 := hle _ hm (w896944 g' 𝔪).1
  have hni : ∀ q ∈ S, v645707 (w370980 q) 𝔦 := fun q hq a ha => by
    have := 𝔦.add_mem (hi1 a ha) (w264240 _ (w641150 q hq) a ha)
    convert this using 1
    noncomm_ring
  have hcont : ContinuousOn w370980 S := fun q hq => ContinuousAt.continuousWithinAt <|
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      ContinuousAt.comp (f := fun q : w052118 g d e => X.pr q.2.1) ((w030712 g').2.1 i j _ (X.w464246 q hq).2).continuousAt
        (ContinuousAt.comp (f := fun q : w052118 g d e => q.2.1) (X.w464246 q hq).1.continuousAt (by fun_prop))
  have w036682 : ∀ q ∈ S, L ⊓ pp (w370980 q) ≤ 𝔦 := fun q hq => by
    have h1 := w433867 g' _ S w370980 L hconn.isPreconnected hcont (fun x hx => ⟨hsq x hx, w504272 x hx⟩) q hq p hp
    have h2 := w433867 g' _ S w370980 𝔦 hconn.isPreconnected hcont (fun x hx => ⟨hsq x hx, hni x hx⟩) q hq p hp
    have h3 : 𝔦 ⊓ pp (w370980 p) = L ⊓ pp (w370980 p) :=
      le_antisymm (inf_le_inf_right _ w935669) (le_inf le_sup_left inf_le_right)
    have h4 : 𝔦 ⊓ pp (w370980 q) = L ⊓ pp (w370980 q) :=
      Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ w935669) (by rw [h1, h2, h3])
    rw [← h4]
    exact inf_le_left
  obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hcov.loc p.1 (hcov.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hc p hp (mem_ball_self hr)
  obtain ⟨han, hS⟩ := hB σ hσ
  have := w036782 g d e h S Γ hcov hconn.isPreconnected g' X (w600514 (𝔪 : Set (v460876 g' ℚ)))
    ⟨p.1, σ, han _ (mem_ball_self hr), Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => ⟨hS w hw, fun z => by
      have hφ : DifferentiableAt ℝ (fun y => X.pr (σ y).1) w :=
        ((AnalyticAt.comp (f := fun y => (σ y).1) (X.w464246 _ (hS w hw)).1
          (analyticAt_fst.comp (han w hw))).differentiableAt).restrictScalars ℝ
      have w513829 : ∀ i j, DifferentiableAt ℝ (fun y => w990159 y i j) (X.pr (σ w).1) := fun i j =>
        ((w030712 g').2.1 i j _ (X.w464246 _ (hS w hw)).2).differentiableAt
      refine w588651 (w036682 _ (hS w hw) ⟨?_, ?_⟩)
      · exact w268696 L (f := fun y => w990159 (X.pr (σ y).1)) (x := w)
          (fun i j => DifferentiableAt.comp (g := fun y => w990159 y i j) w (w513829 i j) hφ) (w370980 p)
          (by
            filter_upwards [isOpen_ball.mem_nhds hw] with y hy
            exact w641150 (y, σ y) (hS y hy)) z
      · rw [w716633 (φ := fun y => X.pr (σ y).1) (x := w) w513829 hφ]
        exact (w437510 g' _ (X.w464246 _ (hS w hw)).2 _).2⟩⟩
  refine hn.least 𝔪 ?_
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  exact this q hq q' hq'

theorem w654595 : w593875 := by
  intro w030712 w958800 w950748 w733111 w216616 w036782 g d e _ _ h S Γ hcov hconn g' X p _ _ R Λ hΛ
  obtain ⟨r, B, hB, hinj, hC⟩ := w958800 p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  obtain ⟨w905566, w915532⟩ := w950748 g' p (Fin r) R B' hinj
  have hinv : ∀ γ : Γ, ∀ v ∈ w624951 g', w544925 (w061024 R.Hp (w990159 (w177209 (X.π γ) v))) B' = w544925 (w061024 R.Hp (w990159 v)) B' := by
    intro γ v w573381
    obtain ⟨C, w821773, w221389⟩ := hC (R.ρ (X.π γ)) (R.ρ (X.π γ⁻¹))
      (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]) (fun b hb => ⟨hΛ γ b hb, hΛ γ⁻¹ b hb⟩)
    have h1 : (R.ρ (X.π γ)).map (Int.cast : ℤ → ℝ) * B' = B' * C.map (Int.cast : ℤ → ℝ) := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) w821773
      simp only [Matrix.map_mul] at this
      exact this
    have h2 : (C.map (Int.cast : ℤ → ℝ)).det ^ 2 = 1 := by
      have := (Int.castRingHom ℝ).map_det C
      rw [show C.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix C from rfl, ← this, ← map_pow, w221389, map_one]
    unfold w544925
    rw [← R.inv (X.π γ) v w573381]
    have h3 : ∀ (H ρ : Matrix p p ℝ) (C' : Matrix (Fin r) (Fin r) ℝ), ρ * B' = B' * C' →
        B'ᵀ * (ρᵀ * H * ρ) * B' = C'ᵀ * (B'ᵀ * H * B') * C' := fun H ρ C' hh => by
      calc B'ᵀ * (ρᵀ * H * ρ) * B' = (ρ * B')ᵀ * H * (ρ * B') := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hh]; simp only [transpose_mul, Matrix.mul_assoc]
    rw [h3 _ _ _ h1, det_mul, det_mul, det_transpose, mul_right_comm, ← sq, h2, one_mul]
  obtain ⟨c, hc⟩ := w733111 g d e h S Γ hcov hconn.nonempty g' X _ w905566 hinv
  obtain ⟨w579066, σ, hσ, w000881⟩ := w216616 g d e h S Γ hcov g' X _ c w905566.w464246.continuousOn hinv hc
  let L : Submodule ℝ (v460876 g' ℝ) :=
    { carrier := {a | ∃ C : Matrix (Fin r) (Fin r) ℝ, R.w832235 a * B' = B' * C}
      add_mem' := by
        rintro a b ⟨C, h1⟩ ⟨C', h2⟩
        exact ⟨C + C', by rw [map_add, Matrix.add_mul, Matrix.mul_add, h1, h2]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t a ⟨C, h1⟩
        exact ⟨t • C, by rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, h1]⟩ }
  have key := w036782 g d e h S Γ hcov hconn.isPreconnected g' X L ⟨w579066, σ, hσ, by
    filter_upwards [w000881.eventually_nhds, hσ.eventually_analyticAt] with w hw w688636
    refine ⟨hw.self_of_nhds.1, fun z => ?_⟩
    have hX := X.w464246 _ hw.self_of_nhds.1
    have hφ : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
      AnalyticAt.comp (f := fun y => (σ y).1) hX.1 (analyticAt_fst.comp w688636)
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have h0 : w + (0 : ℂ) • z = w := by simp
    have hτ : AnalyticAt ℂ (fun t : ℂ => X.pr (σ (w + t • z)).1) 0 :=
      AnalyticAt.comp_of_eq (g := fun y => X.pr (σ y).1) hφ hl h0
    have hcst : (fun t : ℂ => w544925 (w061024 R.Hp (w990159 (X.pr (σ (w + t • z)).1))) B') =ᶠ[𝓝 0] fun _ => c := by
      have := hl.continuousAt.tendsto
      rw [h0] at this
      exact (this.eventually hw).mono fun t ht => ht.2
    have hz : ∀ s : ℂ, (fun u => fderiv ℝ
        (fun t : ℂ => w544925 (w061024 R.Hp (w990159 (X.pr (σ (w + t • z)).1))) B') u s) =ᶠ[𝓝 0] fun _ => 0 := fun s =>
      (hcst.fderiv (𝕜 := ℝ)).mono fun u hu => by simp [hu]
    obtain ⟨C, hC⟩ := w915532 _ 0 hτ (by rw [h0]; exact hX.2) (by
      unfold w183201
      rw [(hz 1).fderiv_eq, (hz I).fderiv_eq]
      simp)
    refine ⟨C, ?_⟩
    have hd : HasFDerivAt (fun t : ℂ => w + t • z)
        (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have := w716633 (𝕜 := ℝ) (f := fun y => w990159 (X.pr (σ y).1)) (φ := fun t : ℂ => w + t • z) (x := 0)
      (fun i j => by
        rw [h0]
        exact DifferentiableAt.comp (g := fun y => w990159 y i j) w ((w030712 g').2.1 i j _ hX.2).differentiableAt
          (hφ.differentiableAt.restrictScalars ℝ))
      hd.differentiableAt 1
    rw [this, hd.fderiv, h0] at hC
    simpa using hC⟩
  intro q hq q' hq' b hb
  obtain ⟨C, hC⟩ := key q hq q' hq'
  obtain ⟨k, rfl⟩ := (hB b).1 hb
  have h1 : (fun i => ((B *ᵥ k) i : ℝ)) = B' *ᵥ fun j => (k j : ℝ) := by
    funext i
    simp [hB', mulVec, dotProduct]
  have h2 : ∀ t : Fin r → ℝ, B' *ᵥ t = ∑ j, t j • fun i => ((B *ᵥ Pi.single j 1) i : ℝ) := fun t => by
    funext i
    simp [hB', mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [h1, mulVec_mulVec, hC, ← mulVec_mulVec, h2]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_image_of_mem (fun (b : p → ℤ) i => (b i : ℝ)) ((hB _).2 ⟨_, rfl⟩)))

theorem w299315 : w072058 := by
  intro w437290 hsum w824431 g d e _ _ h S Γ hcov hconn g' X q hq q' hq'
  obtain ⟨R, hρ, hd⟩ := w437290 g'
  obtain ⟨R', w694965, hd'⟩ := hsum g' _ (w768082 g' × w768082 g') R
  have w465220 : ∀ (K : Type) [CommRing K] (A B : Matrix (w768082 g' × w768082 g') (w768082 g' × w768082 g') K),
      (blockDiagonal fun _ : w768082 g' × w768082 g' => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((w768082 g' × w768082 g') × (w768082 g' × w768082 g') → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => R.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, R'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (R'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, w694965, w465220, map_mul]
  have key := w824431 g d e h S Γ hcov hconn g' X _ R' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  set a := w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1) with ha
  let Φ : ((w768082 g' × w768082 g') × (w768082 g' × w768082 g') → ℝ) →ₗ[ℝ] (v460876 g' ℝ → v460876 g' ℝ) :=
    { toFun := fun t b => of fun i j => ∑ y : w768082 g' × w768082 g', t ((i, j), y) * b y.1 y.2
      map_add' := fun t t' => by
        funext b; ext i j
        simp only [of_apply, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c t => by
        funext b; ext i j
        simp only [of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc] }
  have w023342 : ∀ γ (x y : w768082 g' × w768082 g'), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : w768082 g' × w768082 g' => (single y.1 y.2 1 : v460876 g' ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  let A : Submodule ℝ (v460876 g' ℝ → v460876 g' ℝ) := Submodule.span ℝ (w919917 ℝ '' (X.π.range : Set (w467740 g')))
  have hA : ∀ b ∈ Λ, Φ (fun i => (b i : ℝ)) ∈ A := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      refine Submodule.subset_span ⟨X.π γ, ⟨γ, rfl⟩, ?_⟩
      funext b; ext i j
      simp only [Φ, w919917, w154094, LinearMap.coe_mk, AddHom.coe_mk, of_apply, w023342, Matrix.mul_apply, map_apply,
        Int.cast_mul, Finset.sum_mul]
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    | zero =>
      convert A.zero_mem using 1
      rw [← map_zero Φ]
      congr 1
      funext i
      simp
    | add x y _ _ hx hy =>
      rw [show (fun i => (((x + y) i : ℤ) : ℝ)) = (fun i => (x i : ℝ)) + fun i => (y i : ℝ) from
        funext fun i => by simp, map_add]
      exact A.add_mem hx hy
    | smul t x _ hx =>
      rw [show (fun i => (((t • x) i : ℤ) : ℝ)) = (t : ℝ) • fun i => (x i : ℝ) from
        funext fun i => by simp, map_smul]
      exact A.smul_mem _ hx
  have h1 := Submodule.span_le (p := A.comap Φ) |>.2 (by rintro _ ⟨b, hb, rfl⟩; exact hA b hb) key
  have h2 : (fun x : (w768082 g' × w768082 g') × (w768082 g' × w768082 g') => ((R.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h2, hd', w465220, mul_one] at h1
  obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).1 h1
  classical
  refine ⟨s, fun γ => if h : γ ∈ s then c ⟨γ, h⟩ else 0, fun γ hγ => hs hγ, fun b => ?_⟩
  have := congrFun hc b
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply] at this
  rw [← Finset.sum_coe_sort]
  simp only [Finset.coe_mem, dif_pos]
  rw [this]
  ext i j
  exact (congrFun (hd a b) (i, j)).symm

end w810138.w468798
