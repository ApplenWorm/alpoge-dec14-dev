import Mathlib
import P.M74077
import P.M92900
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}
theorem w192163 (R : Type) [CommRing R] (γ δ : w467740 g) : w154094 R (γ * δ) = w154094 R γ * w154094 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem w081574 (R : Type) [CommRing R] : w154094 R (1 : w467740 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
def w447472 (R : Type) [Field R] (γ : w467740 g) : Module.End R (v460876 g R) :=
  LinearMap.mulRight R (w154094 R γ⁻¹) ∘ₗ LinearMap.mulLeft R (w154094 R γ)
theorem w561404 (R : Type) [CommRing R] (γ δ : w467740 g) (b : v460876 g R) : w919917 R γ (w919917 R δ b) = w919917 R (γ * δ) b := by
  simp only [w919917, _root_.mul_inv_rev, w192163, Matrix.mul_assoc]
theorem w903492 (R : Type) [CommRing R] (b : v460876 g R) : w919917 R 1 b = b := by
  simp only [w919917, inv_one, w081574, Matrix.one_mul, Matrix.mul_one]
theorem w238173 (R : Type) [CommRing R] (γ : w467740 g) (a b : v460876 g R) : w919917 R γ (a * b) = w919917 R γ a * w919917 R γ b := by
  simp only [w919917, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (w154094 R γ⁻¹), ← w192163, inv_mul_cancel, w081574, Matrix.one_mul]
theorem w134252 (γ : w467740 g) : (w154094 ℚ γ).map (Rat.castHom ℝ) = w154094 ℝ γ := by
  ext i j
  simp [w154094]
theorem w823298 (γ : w467740 g) (b : v460876 g ℚ) : (w919917 ℚ γ b).map (Rat.castHom ℝ) = w919917 ℝ γ (b.map (Rat.castHom ℝ)) := by
  simp only [w919917, Matrix.map_mul, w134252]

theorem w337588 : w793563 := by
  intro w630743 w030712 w896944 a3 w983705 G d e _ _ h S Γ hcov hconn g X 𝔫 hn
  constructor
  · have hle : ∀ a ∈ w162415 (𝔫 : Set (v460876 g ℚ)), a ∈ 𝔫 := fun a ha => Submodule.span_le (p := 𝔫.toSubmodule) |>.2 (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact 𝔫.lie_mem hx hy) ha
    let 𝔡 : Lie g := { w162415 (𝔫 : Set (v460876 g ℚ)) with
      lie_mem' := fun hx hy => Submodule.subset_span ⟨_, hle _ hx, _, hle _ hy, rfl⟩ }
    obtain ⟨p, hp⟩ := hconn.nonempty
    refine w983705 G d e h S Γ hcov hconn g X 𝔫 hn p hp 𝔡 ((a3 g _ _ (w630743 g _ (X.w464246 p hp).2).2.1 ((w896944 g 𝔫).2 hn.sp)
      (w896944 g 𝔫).1 (hn.normal _ ⟨p, hp, rfl⟩)).trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * y - y * x ∈ w600514 (𝔡 : Set (v460876 g ℚ))
    clear hp hn
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        refine Submodule.subset_span ⟨a * b - b * a, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
        ext i j
        simp [Matrix.mul_apply]
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
      | smul t y _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add x z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
    | smul t x _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
  · intro γ
    let 𝔪 : Lie g := { 𝔫.toSubmodule.comap (w447472 ℚ (X.π γ)) with
      lie_mem' := fun {x y} hx hy => by
        show w447472 ℚ (X.π γ) (x * y - y * x) ∈ 𝔫
        rw [map_sub]
        show w919917 ℚ _ _ - w919917 ℚ _ _ ∈ 𝔫
        rw [w238173, w238173]
        exact 𝔫.lie_mem hx hy }
    refine hn.least 𝔪 ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := Submodule.span_le (p := (w600514 𝔪).comap (w447472 ℝ (X.π γ)⁻¹)) |>.2 (by
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨w919917 ℚ (X.π γ)⁻¹ a, ?_, w823298 _ a⟩
      show w919917 ℚ _ _ ∈ 𝔫
      rwa [w561404, mul_inv_cancel, w903492])
      (hn.diff _ ⟨_, hcov.w050415 γ.1 γ.2 p hp, rfl⟩ _ ⟨_, hcov.w050415 γ.1 γ.2 q hq, rfl⟩)
    rw [Submodule.mem_comap, map_sub] at h1
    have h2 : ∀ p ∈ S, w447472 ℝ (X.π γ)⁻¹ (w990159 (X.pr (w177209 γ.1 p.2.1))) = w990159 (X.pr p.2.1) := fun p hp => by
      show w919917 ℝ _ _ = _
      rw [X.w163620 γ p hp, ((w030712 g).2.2 _).2 _ (X.w464246 p hp).2, w561404, inv_mul_cancel, w903492]
    rw [← h2 p hp, ← h2 q hq]
    exact h1

theorem w001750 : w341041 := by
  intro w573381 ht w824431 G d e _ _ h S Γ hcov hconn g X p _ _ R q hq q' hq'
  obtain ⟨w588463, h1, w860464⟩ := (w573381 g).2
  obtain ⟨Z, hρ, hd⟩ := ((ht g p Unit R).1 w588463).1
  obtain ⟨Z', w694965, hd', -⟩ := (ht g _ (p ⊕ Unit) Z).2
  have w465220 : ∀ (K : Type) [CommRing K] (A B : Matrix (p ⊕ Unit) (p ⊕ Unit) K),
      (blockDiagonal fun _ : p ⊕ Unit => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => Z.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, Z'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (Z'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, w694965, w465220, map_mul]
  have key := w824431 G d e h S Γ hcov hconn g X _ Z' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  let Φ : ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) →ₗ[ℝ] Matrix p p ℝ :=
    { toFun := fun t => (of fun i j => t (.inl i, .inl j)) - t (.inr (), .inr ()) • 1
      map_add' := fun t t' => by ext i j; simp; ring
      map_smul' := fun c t => by ext i j; simp; ring }
  set A := Submodule.span ℝ (Set.range fun γ : Γ => w283547 (R.ρ (X.π γ)) - 1) with hA
  let ι : ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) →ₗ[ℤ] ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) :=
    (Int.castAddHom ℝ).toIntLinearMap.compLeft _
  have h2 := Submodule.span_le (p := A.comap Φ) |>.2 (by
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.span_le (p := ((A.comap Φ).restrictScalars ℤ).comap ι) |>.2 ?_ hb
    rintro _ ⟨γ, rfl⟩
    refine Submodule.subset_span ⟨γ, ?_⟩
    ext i j
    simp [Φ, ι, hρ, h1, w283547]) key
  have h3 : (fun x : (p ⊕ Unit) × (p ⊕ Unit) => ((Z.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h3, hd', w465220, mul_one, hd, w860464] at h2
  convert h2 using 1
  ext i j
  simp [Φ]

theorem w884880 {Γ : Type} [Group Γ] (π : Γ →* w467740 g) (R : Type) [Field R] (a : v460876 g R) : w626047 π R a ↔
    (a, LieAlgebra.ad R _ a) ∈ Submodule.span R (Set.range fun γ => (w154094 R (π γ), w447472 R (π γ)) - 1) := by
  have h : ∀ (s : Finset Γ) (t : Γ → R), (a, LieAlgebra.ad R _ a) = ∑ γ ∈ s, t γ • ((w154094 R (π γ), w447472 R (π γ)) - 1) ↔
      a = ∑ γ ∈ s, t γ • (w154094 R (π γ) - 1) ∧ ∀ b, a * b - b * a = ∑ γ ∈ s, t γ • (w919917 R (π γ) b - b) := fun s t => by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, LinearMap.ext_iff]
    simp only [LinearMap.sum_apply]
    rfl
  refine ⟨fun ⟨s, t, h1⟩ => (h s t).2 h1 ▸ sum_mem fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩),
    fun h1 => ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  exact ⟨c.support, c, (h _ _).1 hc.symm⟩

theorem w443924 : w846295 := by
  intro w437290 w573381 ht w836210 w717715 G d e _ _ h S Γ hcov hconn g X
  obtain ⟨R, hρ, hd⟩ := w437290 g
  obtain ⟨V, hV, hV', -⟩ := (w573381 g).1
  obtain ⟨Z, w512847, hZ'⟩ := ((ht g _ _ V).1 R).1
  have w023342 : ∀ γ (x y : w768082 g × w768082 g), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : w768082 g × w768082 g => (single y.1 y.2 1 : v460876 g ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have w887066 : ∀ γ (b : v460876 g ℝ) i j, (w283547 (R.ρ γ) *ᵥ fun e => b e.1 e.2) (i, j) = w919917 ℝ γ b i j := fun γ b i j => by
    simp only [w283547, mulVec, dotProduct, w919917, w154094, w023342, Matrix.mul_apply, map_apply, Int.cast_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∀ q ∈ S, ∀ q' ∈ S, w626047 X.π ℝ (w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1)) := fun q hq q' hq' => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (w717715 G d e h S Γ hcov hconn g X _ Z q hq q' hq')
    rw [hZ', hV', Finsupp.sum] at hc
    refine ⟨c.support, c, ?_, fun b => ?_⟩
    · ext i j
      have := congrFun (congrFun hc (.inl i)) (.inl j)
      simpa [Matrix.sum_apply, w512847, hV, w283547, w154094, one_apply] using this.symm
    · have h2 : R.w832235 (w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1)) = ∑ γ ∈ c.support, c γ • (w283547 (R.ρ (X.π γ)) - 1) := by
        ext i j
        have := congrFun (congrFun hc (.inr i)) (.inr j)
        simpa [Matrix.sum_apply, w512847, w283547, one_apply] using this.symm
      ext i j
      rw [← congrFun (hd _ b) (i, j), h2, sum_mulVec]
      simp only [Finset.sum_apply, Matrix.sum_apply, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
        w887066, Matrix.smul_apply, Matrix.sub_apply]
  refine ⟨h1, fun 𝔫 hn a ha => (w884880 _ _ _).2 ?_⟩
  set I := Submodule.span ℚ (Set.range fun γ : Γ => (w154094 ℚ (X.π γ), w447472 ℚ (X.π γ)) - 1) with hI
  have hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun x hx y hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [hI, Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩
    have h2 : (w154094 ℚ (X.π (γ * δ)), w447472 ℚ (X.π (γ * δ))) =
        (w154094 ℚ (X.π γ), w447472 ℚ (X.π γ)) * (w154094 ℚ (X.π δ), w447472 ℚ (X.π δ)) := by
      rw [map_mul]
      exact Prod.ext (w192163 _ _ _) (LinearMap.ext fun b => (w561404 ℚ _ _ b).symm)
    have h3 := I.sub_mem (I.sub_mem (Submodule.subset_span ⟨γ * δ, rfl⟩) (Submodule.subset_span ⟨γ, rfl⟩))
      (Submodule.subset_span ⟨δ, rfl⟩)
    beta_reduce at h3 ⊢
    rw [h2] at h3
    have h4 : ∀ u w : v460876 g ℚ × Module.End ℚ (v460876 g ℚ), (u - 1) * (w - 1) = u * w - 1 - (u - 1) - (w - 1) :=
      fun u w => by noncomm_ring
    rw [h4]
    exact h3
  let 𝔪 : Lie g := { I.comap (LinearMap.id.prod (LieAlgebra.ad ℚ (v460876 g ℚ)).toLinearMap) with
    lie_mem' := fun {x y} hx hy => by
      show (⁅x, y⁆, LieAlgebra.ad ℚ _ ⁅x, y⁆) ∈ I
      rw [LieHom.map_lie]
      exact I.sub_mem (hmul _ hx _ hy) (hmul _ hy _ hx) }
  refine hn.least 𝔪 ?_ ha
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  refine (w836210 g _ _).2 fun l => Submodule.subset_span ((w884880 _ _ (Matrix.map _ l)).1 ?_)
  obtain ⟨s, t, h2, h3⟩ := h1 q hq q' hq'
  have hl : ∀ (x : ℝ) (y : ℚ), l (x * y) = l x * y := fun x y => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hs : ∀ F : Γ → v460876 g ℚ, (∑ γ ∈ s, t γ • (F γ).map (Rat.castHom ℝ)).map l = ∑ γ ∈ s, l (t γ) • F γ := fun F => by
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Rat.coe_castHom, hl]
  have hsub : ∀ A B : v460876 g ℚ, (A - B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) - B.map (Rat.castHom ℝ) :=
    fun A B => by ext i j; simp
  beta_reduce
  generalize w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1) = a at h2 h3
  clear * - hl hs hsub h2 h3
  refine ⟨s, fun γ => l (t γ), ?_, fun b => ?_⟩
  · rw [← hs, h2]
    simp only [hsub, w134252, Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))]
  · rw [← hs]
    simp only [hsub, w823298]
    rw [← h3]
    ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, Rat.coe_castHom, mul_comm ((b i _ : ℚ) : ℝ),
      hl, mul_comm (b i _)]

end w228282.w468798
