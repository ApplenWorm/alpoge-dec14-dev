import P.M26974

set_option autoImplicit false
noncomputable section
namespace w174642.w484517
open Matrix Complex v805736 Finset w174642.B w174642.w370419
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w814766 w496948 v460018)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

open w810138 (toC w596062 w237774 co w840275 w199037 slice w073643 w805591)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {κ μ ν ι : Type}
def w964983 (f : E → Matrix κ μ ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℂ (fun y => f y i j) x
theorem w964983.const (A : Matrix κ μ ℂ) : w964983 (fun _ => A) x := fun _ _ => analyticAt_const
theorem w964983.add {f f' : E → Matrix κ μ ℂ} (h : w964983 f x) (h' : w964983 f' x) : w964983 (fun y => f y + f' y) x :=
  fun i j => (h i j).add (h' i j)
theorem w964983.v121055 {f f' : E → Matrix κ μ ℂ} (h : w964983 f x) (h' : w964983 f' x) : w964983 (fun y => f y - f' y) x :=
  fun i j => (h i j).sub (h' i j)
theorem w964983.smul {f : E → Matrix κ μ ℂ} (z : ℂ) (h : w964983 f x) : w964983 (fun y => z • f y) x :=
  fun i j => (analyticAt_const (v := z)).mul (h i j)
theorem w964983.mul [Fintype μ] {f : E → Matrix κ μ ℂ} {f' : E → Matrix μ ν ℂ} (h : w964983 f x) (h' : w964983 f' x) :
    w964983 (fun y => f y * f' y) x := fun i j => Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem w964983.v011996 [Fintype κ] [Fintype μ] (x : κ → μ → ℂ) : w964983 (fun y : κ → μ → ℂ => of y) x := fun i j =>
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => μ → ℂ) i)).analyticAt x
theorem w964983.v361912 [Fintype κ] [Fintype μ] {f : E → Matrix κ μ ℂ} (h : w964983 f x) : AnalyticAt ℂ (fun y i j => f y i j) x :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j
theorem w964983.v957874 [Fintype κ] [Fintype μ] (l : Matrix κ μ ℂ →ₗ[ℂ] Matrix ν ι ℂ) {f : E → Matrix κ μ ℂ} (h : w964983 f x) :
    w964983 (fun y => l (f y)) x := fun i j => ((LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j ∘ₗ l) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp h.v361912
variable [Fintype κ] [DecidableEq κ] {f : E → Matrix κ κ ℂ}
theorem w964983.det (h : w964983 f x) : AnalyticAt ℂ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem w964983.v308409 (h : w964983 f x) (d : (f x).det ≠ 0) : w964983 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℂ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (w964983.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (Filter.Eventually.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℂ) b)).congr
      (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
end

theorem w209888 (h : J₀ ∈ w715738 L) : w732858 L J₀ * (w732858 L J₀ * w732858 L J₀) = -w732858 L J₀ := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [pow_three, map_mul, map_mul, map_neg] at this
  rw [w732858, ← w085627]
  exact this

theorem v469795 (h : J₀ ∈ w715738 L) : ∃ (B : Matrix (Fin n) (Fin (w293545 L J₀)) ℂ) (C : Matrix (Fin (w293545 L J₀)) (Fin n) ℂ),
    C * B = 1 ∧ ∀ v, w732858 L J₀ *ᵥ v = I • v ↔ ∃ w, B *ᵥ w = v := by
  let F := LinearMap.ker ((w732858 L J₀).mulVecLin - I • LinearMap.id)
  have hF : ∀ v, v ∈ F ↔ w732858 L J₀ *ᵥ v = I • v := fun v => sub_eq_zero
  have re : ∀ (l : ℂ →ₗ[ℝ] ℝ) (v : Fin n → ℂ), (ad L ℝ J₀ *ᵥ fun i => l (v i)) = fun i => l ((w732858 L J₀ *ᵥ v) i) :=
    fun l v => funext fun i => by
      rw [w732858, ← w085627]
      simp only [mulVec, dotProduct, map_sum, map_apply]
      exact sum_congr rfl fun k _ => (l.map_smul _ _).symm.trans (congrArg l real_smul)
  let ψ : F →ₗ[ℝ] (Fin n → ℝ) := (imLm.compLeft (Fin n)).comp (F.subtype.restrictScalars ℝ)
  have w674330 : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (funext fun i => by
    have a := congrFun (re imLm v.1) i
    rw [show (fun i => imLm (v.1 i)) = 0 from e, mulVec_zero, (hF _).1 v.2] at a
    exact Complex.ext (by simpa using a.symm) (congrFun e i))
  have w399631 : ψ.range = (ad L ℝ J₀).mulVecLin.range := le_antisymm (by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i => (-reLm) (v.1 i), (re _ _).trans (funext fun i => ?_)⟩
    rw [(hF _).1 v.2]
    show _ = (v.1 i).im
    simp) (by
    rintro _ ⟨y, rfl⟩
    have w093081 : ∀ y : Fin n → ℝ, (w732858 L J₀ *ᵥ fun i => (y i : ℂ)) = fun i => ((ad L ℝ J₀ *ᵥ y) i : ℂ) := fun y =>
      funext fun i => by rw [w732858, ← w085627]; simp [mulVec, dotProduct]
    refine ⟨⟨w732858 L J₀ *ᵥ w732858 L J₀ *ᵥ (fun i => (y i : ℂ)) + I • w732858 L J₀ *ᵥ fun i => (y i : ℂ), (hF _).2 ?_⟩, funext fun i => ?_⟩
    · rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
        w209888 h, neg_mulVec]
    · show ((w732858 L J₀ *ᵥ w732858 L J₀ *ᵥ (fun i => (y i : ℂ)) + I • w732858 L J₀ *ᵥ fun i => (y i : ℂ)) i).im = _
      rw [w093081, w093081]
      simp)
  have d : Module.finrank ℂ F = w293545 L J₀ := by
    rw [w293545, Matrix.rank, ← w399631, LinearMap.finrank_range_of_inj w674330, finrank_real_of_complex]
    omega
  let b := (Module.finBasisOfFinrankEq ℂ F d).equivFun.symm
  obtain ⟨l, hl⟩ := (F.subtype ∘ₗ b.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.injective))
  refine ⟨LinearMap.toMatrix' (F.subtype ∘ₗ b.toLinearMap), LinearMap.toMatrix' l, by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id], fun v => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, ← hF]
  exact ⟨fun u => ⟨b.symm ⟨v, u⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩, fun ⟨w, e⟩ => e ▸ (b w).2⟩

theorem w231635 {k l : Type} [Fintype l] [DecidableEq l] {A B : Matrix k l ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i

theorem w676138 (pt : w188430) (w069986 : w242089) : w846000 := by
  intro g n m L J₀ c h
  obtain ⟨B, C, w246440, hB⟩ := v469795 h
  have e0 : w732858 L J₀ * B = I • B := w231635 fun v => by rw [← mulVec_mulVec, smul_mulVec]; exact (hB _).2 ⟨v, rfl⟩
  obtain ⟨l, hl⟩ := (w258383 ℂ c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (w884941 c))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : w300491 g →ₗ[ℂ] (Fin n → ℂ), ∀ s ∈ slice c.v674267 c.τ₀, w258383 ℂ c (ζ s) = w596062 c.τ₀ s ∧
      w732858 L J₀ *ᵥ ζ s = -(I • ζ s) :=
    ⟨l ∘ₗ mulRightLinearMap _ ℂ (w805591 (w199037 c.τ₀)) ∘ₗ mulLeftLinearMap _ ℂ (w073643 (w199037 c.τ₀)), fun s hs => by
      obtain ⟨-, z, _, r, -, -, -, e⟩ := split c hs
      obtain rfl : l (w596062 c.τ₀ s) = z := (congrArg l r.symm).trans (LinearMap.congr_fun hl z)
      exact ⟨r, e⟩⟩
  have w012955 : w825663 L ℂ * w732858 L J₀ = -((w732858 L J₀)ᵀ * w825663 L ℂ) := eq_neg_of_add_eq_zero_right (w650301 _)
  obtain ⟨μ, hμ⟩ := ((mulRightLinearMap _ ℂ B ∘ₗ w447472 L ℂ ∘ₗ ζ).domRestrict (slice c.v674267 c.τ₀)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun s e => by
      obtain ⟨r, z⟩ := hζ s.1 s.2
      have a : ∀ v, ζ s.1 ⬝ᵥ w825663 L ℂ *ᵥ w732858 L J₀ *ᵥ v = I * ζ s.1 ⬝ᵥ w825663 L ℂ *ᵥ v := fun v => by
        rw [mulVec_mulVec, w012955, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec, vecMul_transpose, z,
          neg_dotProduct, neg_neg, smul_dotProduct, smul_eq_mul]
      have b : ∀ v, ζ s.1 ⬝ᵥ w825663 L ℂ *ᵥ v = 0 := fun v => by
        obtain ⟨w, u⟩ := (hB (w732858 L J₀ *ᵥ w732858 L J₀ *ᵥ v + I • w732858 L J₀ *ᵥ v)).1 (by
          rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
            w209888 h, neg_mulVec])
        have z0 : ad L ℂ (ζ s.1) *ᵥ B *ᵥ w = 0 := by rw [mulVec_mulVec, show ad L ℂ (ζ s.1) * B = 0 from e, zero_mulVec]
        have w617143 := a (B *ᵥ w)
        rw [w605519, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (w650301 (B *ᵥ w)), neg_mulVec, neg_neg,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w605519, z0, neg_zero, zero_dotProduct, u, mulVec_add,
          mulVec_smul, dotProduct_add, dotProduct_smul, a, a, smul_eq_mul] at w617143
        linear_combination (-I / 2) * w617143 - (I ^ 2 - 1) * (ζ s.1 ⬝ᵥ w825663 L ℂ *ᵥ v) * I_sq
      have w020316 : ζ s.1 = 0 := eq_zero_of_vecMul_eq_zero (w084195 h) (funext fun i => by
        have := b (Pi.single i 1)
        rwa [dotProduct_mulVec, dotProduct_single_one] at this)
      rw [w020316, map_zero] at r
      exact Subtype.ext (((w810138.w070936 g _ c.mem).2.1 0 (zero_mem _) (by simp [w238469])).unique
        ⟨(split c s.2).1, by rw [w237774, ← r]; exact Matrix.ext fun _ _ => by simp⟩
        ⟨isSymm_zero, Matrix.ext fun _ _ => by simp [w237774, w596062]⟩))
  obtain ⟨l1, w079641, w166225, -⟩ := w810138.w083142 g _ c.mem
  let U : w196953 L J₀ → Matrix (Fin (w293545 L J₀)) (Fin (w293545 L J₀)) ℂ := fun F =>
    C * (-(2 : ℂ)⁻¹ • (w732858 L J₀ * w732858 L J₀ + I • w732858 L J₀)) * of F
  let S : w196953 L J₀ → w300491 g := fun F => ((slice c.v674267 c.τ₀).subtype ∘ₗ μ) ((1 + w732858 L J₀ * w732858 L J₀) * of F * (U F)⁻¹)
  have w277002 : w240417 L (ζ (co c.τ₀ c.τ₀)) * B = B := by
    rw [w166225, map_zero, w240417, w945512, map_zero, mul_zero, smul_zero, add_zero, add_zero, Matrix.one_mul]
  have key : ∀ τ x, c.w878349 τ x → w012146 L J₀ x (w240417 L (ζ (co c.τ₀ τ)) * B :) ∧
      Bᴴ * w825663 L ℂ * (w240417 L (ζ (co c.τ₀ τ)) * B) = Bᴴ * w825663 L ℂ * B ∧ ∀ F, w012146 L J₀ x F → S F = co c.τ₀ τ ∧
        (U F).det ≠ 0 ∧ of F = w240417 L (ζ (co c.τ₀ τ)) * B * U F := fun τ x o => by
    obtain ⟨hs, hc⟩ := w667821 o
    obtain ⟨r, z⟩ := hζ _ hs
    obtain ⟨w674330, hc⟩ := hc _ r
    have mu : ((slice c.v674267 c.τ₀).subtype ∘ₗ μ) (ad L ℂ (ζ (co c.τ₀ τ)) * B) = co c.τ₀ τ :=
      congrArg Subtype.val (LinearMap.congr_fun hμ ⟨_, hs⟩)
    have cm : w732858 L J₀ * ad L ℂ (ζ (co c.τ₀ τ)) = ad L ℂ (ζ (co c.τ₀ τ)) * w732858 L J₀ - I • ad L ℂ (ζ (co c.τ₀ τ)) := by
      rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← w343292, z, w945512, w945512, map_neg, map_smul]
    have ex : w240417 L (ζ (co c.τ₀ τ)) * B = B + ad L ℂ (ζ (co c.τ₀ τ)) * B +
        (2 : ℂ)⁻¹ • (ad L ℂ (ζ (co c.τ₀ τ)) * (ad L ℂ (ζ (co c.τ₀ τ)) * B)) := by
      rw [w240417, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have e1 : w732858 L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B) = 0 := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e0, Matrix.mul_smul, Matrix.smul_mul, sub_self]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B = B₁ at mu ex e1
    have e2 : w732858 L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) = -I • (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e1, Matrix.mul_zero, Matrix.smul_mul, zero_sub, neg_smul]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B₁ = B₂ at ex e2
    generalize w240417 L (-ζ (co c.τ₀ τ)) = X' at w674330
    generalize w240417 L (ζ (co c.τ₀ τ)) = X at w674330 hc ex
    have p1 : (-(2 : ℂ)⁻¹ • (w732858 L J₀ * w732858 L J₀ + I • w732858 L J₀)) * (X * B) = B := by
      simp only [ex, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2,
        Matrix.mul_zero]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (-B p q) * I_mul_I
    have p0 : (1 + w732858 L J₀ * w732858 L J₀) * (X * B) = B₁ := by
      simp only [ex, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2, Matrix.mul_zero,
        Matrix.one_mul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (B p q + 2⁻¹ * B₂ p q) * I_mul_I
    have w601501 : Bᴴ * w825663 L ℂ * w732858 L J₀ = I • (Bᴴ * w825663 L ℂ) := by
      rw [Matrix.mul_assoc, w012955, Matrix.mul_neg, ← Matrix.mul_assoc, show (w732858 L J₀)ᵀ = (w732858 L J₀)ᴴ by
        rw [w732858, ← w085627]; exact Matrix.ext fun _ _ => (conj_ofReal _).symm, ← conjTranspose_mul, e0, conjTranspose_smul,
        Matrix.smul_mul, ← neg_smul, star_def, conj_I, neg_neg]
    refine ⟨⟨(pt g n m L J₀ c h τ o.1).elim fun y u => w785766 c (u.2.2.symm.trans o.2) ▸ u.1, ?_, ?_⟩, ?_, fun F f => ?_⟩
    · show (ad L ℝ x).map ofReal * (X * B) = I • (X * B)
      exact w231635 fun v => by
        rw [w085627, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact (hc _).1 ((hB _).2 ⟨v, rfl⟩)
    · refine le_antisymm (rank_le_width (X * B)) (le_trans ?_ (rank_mul_le_right (C * X') (X * B)))
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', mul_eq_one_comm.1 w674330, Matrix.one_mul, w246440, rank_one, Fintype.card_fin]
    · refine Eq.trans (Eq.symm ?_) (congrArg (fun M => Bᴴ * w825663 L ℂ * M) p1)
      beta_reduce
      generalize X * B = Z
      generalize Bᴴ * w825663 L ℂ = K at w601501
      rw [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc K, w601501,
        Matrix.smul_mul I K, w601501, ← two_smul ℂ, smul_smul, smul_smul, smul_smul,
        show -(2 : ℂ)⁻¹ * 2 * I * I = 1 by linear_combination -I_mul_I, one_smul]
    have w351761 : ∀ v, X *ᵥ X' *ᵥ v = v := fun v => by rw [mulVec_mulVec, w674330, one_mulVec]
    have f1 : of F = X * B * (C * X' * of F) := w231635 fun v => by
      obtain ⟨w, u⟩ := (hB _).1 ((hc (X' *ᵥ of F *ᵥ v)).2 (by
        rw [w351761, mulVec_mulVec, w732858, ← w085627, f.2.1, smul_mulVec]))
      simp only [← mulVec_mulVec]
      rw [← u, mulVec_mulVec w C, w246440, one_mulVec, u, w351761]
    generalize C * X' * of F = u at f1
    have f2 : U F = u := by
      show C * _ * of F = u
      rw [f1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (X * B), p1, ← Matrix.mul_assoc, w246440, Matrix.one_mul]
    have w207706 : u.det ≠ 0 := fun e => by
      obtain ⟨v, v1, v2⟩ := exists_mulVec_eq_zero_iff.2 e
      have := v193183 f.2.2 (u := vecMulVec v v) (v := 0) (by
        rw [f1, Matrix.mul_assoc, mul_vecMulVec, v2, zero_vecMulVec, Matrix.mul_zero, Matrix.mul_zero])
      exact v1 (funext fun i => mul_self_eq_zero.1 (congrFun (congrFun this i) i))
    refine ⟨Eq.trans ?_ mu, f2.symm ▸ w207706, f2.symm ▸ f1⟩
    show ((slice c.v674267 c.τ₀).subtype ∘ₗ μ) (_ * of F * (U F)⁻¹) = _
    rw [f2, f1, ← Matrix.mul_assoc, p0, mul_nonsing_inv_cancel_right _ _ w207706.isUnit]
  have w714672 : ∀ F, w964983 U F := fun F => (w964983.const _).mul (w964983.v011996 F)
  refine ⟨fun τ => (w240417 L (ζ (co c.τ₀ τ)) * B :), fun F => w840275 c.τ₀ (S F), fun F => (U F).det, fun p q τ u => ?_,
    fun F ⟨x, f⟩ => ?_, fun F _ => (w714672 F).det.analyticWithinAt, fun τ x o => ⟨(key τ x o).1, ?_, fun F f => ?_⟩⟩
  · have d : (of τ - w199037 c.τ₀).det ≠ 0 := fun e => (w079641 _ (l1 _ u.1).1).2.2 (by
      rw [co, add_sub_cancel, det_nonsing_inv, e, Ring.inverse_zero])
    have a := w964983.v957874 (w447472 L ℂ ∘ₗ ζ) (((((w964983.v011996 τ).v121055 (w964983.const _)).v308409 d)).v121055 (w964983.const (c.τ₀ - w199037 c.τ₀)⁻¹))
    exact (((((w964983.const 1).add a).add ((a.mul a).smul (2 : ℂ)⁻¹)).mul (w964983.const B)) p q).differentiableAt.differentiableWithinAt
  · obtain ⟨τ, o⟩ := w069986 g n m L J₀ c h x f.1
    obtain ⟨e1, e2, -⟩ := (key τ x o).2.2 F f
    have a : w964983 S F := w964983.v957874 _ (((w964983.const _).mul (w964983.v011996 F)).mul ((w714672 F).v308409 e2))
    exact ((w964983.const (w199037 c.τ₀)).add (((w964983.const _).add a).v308409
      (by rw [e1]; exact (w079641 _ (l1 _ o.1.1).1).2.2))).v361912.analyticWithinAt
  · show (w240417 L _ * B)ᴴ * _ * (w240417 L _ * B) = (w240417 L _ * B)ᴴ * _ * (w240417 L _ * B)
    rw [w277002]
    exact (key τ x o).2.1
  · obtain ⟨e1, e2, w694113⟩ := (key τ x o).2.2 F f
    exact ⟨(congrArg (w840275 c.τ₀) e1).trans (l1 _ o.1.1).2, _, e2, w694113, rfl⟩

end w174642.w484517
