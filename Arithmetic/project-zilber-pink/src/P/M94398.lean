import P.M86423

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Top.U
open Matrix Complex w581521.L w581521.Lie
variable {n m r : ℕ} {L : w148367 n} {L' : w148367 m} {α : Matrix (Fin m) (Fin n) ℚ} {J : w295602 n ℝ} {J' : w295602 m ℝ} {E : w559729}
  {A : Matrix (Fin r) (Fin r) ℤ} {U : w508236 n}

theorem v458770 (σ : ℂ ≃+* ℂ) (v : w295602 n ℂ) : σ ∘ (w246276 ℂ α *ᵥ v) = w246276 ℂ α *ᵥ (σ ∘ v) :=
  funext fun i => by simp [w246276, mulVec, dotProduct]
theorem v512875 (v : w295602 n ℂ) : star (w246276 ℂ α *ᵥ v) = w246276 ℂ α *ᵥ star v := funext fun i => by simp [w246276, mulVec, dotProduct]
theorem w590988 {R : Type} [Field R] [CharZero R] : Submodule.span R (w972854 R '' (U.map α.mulVecLin : w508236 m)) =
    (Submodule.span R (w972854 R '' U)).map (w246276 R α).mulVecLin := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [mulVecLin_apply, w172034]
theorem v653279 (P : w290982 L J E A U) (h : w949582 L L' α) (w513829 : w343542 α * ad L ℝ J = ad L' ℝ J' * w343542 α) (ne : ∀ i, w246276 ℂ α *ᵥ P.e i ≠ 0)
    {U' : w508236 m} (e : U.map α.mulVecLin = U') : ∃ P' : w290982 L' J' E A U', P'.μ = P.μ ∧ (P.v359527 → P'.v359527) := by
  subst e
  have b : ∀ x y, w059037 L' ℂ (w246276 ℂ α *ᵥ x) (w246276 ℂ α *ᵥ y) = w246276 ℂ α *ᵥ w059037 L ℂ x y := fun x y => ((h.v508012 ℂ).w059037 x y).symm
  have j : ∀ y, w059037 L' ℂ (v337716 J') (w246276 ℂ α *ᵥ y) = w246276 ℂ α *ᵥ w059037 L ℂ (v337716 J) y := fun y => by
    have q : w246276 ℂ α = (w343542 α).map ofRealHom := Matrix.ext fun _ _ => by simp [w246276, w343542]
    have := congrArg (fun M => M.map ofRealHom) w513829
    simp only [Matrix.map_mul, ← q] at this
    rw [w059037, w059037, mulVec_mulVec, mulVec_mulVec, w108612, w108612]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : w295602 n ℂ, (∀ k, v k ∈ E) → ∀ k, (w246276 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (w246276 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => w246276 ℂ α *ᵥ P.e i, fun i => w246276 ℂ α *ᵥ P.f i, P.c, P.μ, P.w133764, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_⟩
  · rw [v512875, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [v458770, j, P.w375690, mulVec_smul]
  · rw [b, b, v458770, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (w590988 (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (v458770 σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (v458770 σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [v458770, b]
    exact P.w001567 _ (c W a) u σ k l
  · simp only [v458770, b, a k l, mulVec_zero, and_self]

namespace w369169
variable (P : w290982 L J E A U)
include P
theorem v121055 : ∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U := fun x a y b => by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have := P.gen.1.1 (w972854 ℂ x) (Submodule.subset_span ⟨x, a, rfl⟩) (w972854 ℂ y) (Submodule.subset_span ⟨y, b, rfl⟩)
  rw [w059037, w824640, w172034] at this
  exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e _)).mp (w395428.1 this φ)
theorem v062926 {β : w427199 n ℚ} (h : ∀ x ∈ U, β *ᵥ x = x) (i : Fin r) : w246276 ℂ β *ᵥ P.e i = P.e i :=
  Submodule.span_le (p := LinearMap.eqLocus (w246276 ℂ β).mulVecLin LinearMap.id).2
    (by rintro _ ⟨x, a, rfl⟩; exact (w172034 β x).trans (congrArg _ (h x a))) (P.gen.1.2 (RingEquiv.refl ℂ) i)
theorem v164908 (σ : ℂ ≃+* ℂ) (i : Fin r) : σ ∘ P.e i ≠ 0 := fun h =>
  (P.mem i).1 (funext fun k => σ.map_eq_zero_iff.1 (congrFun h k))
theorem conj (σ σ' : ℂ ≃+* ℂ) (h : ∀ a ∈ E, σ' a = star (σ a)) : P.μ σ' = -P.μ σ := funext fun i => by
  have e : σ' ∘ P.e i = star (σ ∘ P.e i) := funext fun k => h _ ((P.mem i).2.1 k).1
  have s : w059037 L ℂ (v337716 J) (star (σ ∘ P.e i)) = star (w059037 L ℂ (v337716 J) (σ ∘ P.e i)) := funext fun k => by
    simp [w059037, w108612, mulVec, dotProduct]
  rw [P.w375690, star_smul, ← e, P.w375690] at s
  have := smul_left_injective ℂ (v164908 P σ' i) s
  have t : I * (P.μ σ' i : ℂ) = I * ((-P.μ σ i : ℤ) : ℂ) := by simpa using this
  exact Int.cast_injective (mul_left_cancel₀ I_ne_zero t)
end w369169
theorem w653426 (P : w290982 L J E A ⊤) (a : J ∈ w715738 L) (b : J ≠ 0) : ∃ σ, P.μ σ ≠ 0 := not_forall.1 fun h => b (by
  have : _ ≤ LinearMap.ker (ad L ℂ (v337716 J)).mulVecLin := P.gen.2 ⟨fun x u y v => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [w059037, v511422, u, v, w611040, zero_mulVec, mulVec_zero, add_zero], fun σ i => (P.w375690 σ i).trans (by simp [h])⟩
  have z : v337716 J = 0 := w128633 a (ext_of_mulVec_single fun i =>
    (LinearMap.mem_ker.1 (this (w395428.2 fun _ => trivial))).trans (zero_mulVec _).symm)
  exact funext fun i => ofReal_eq_zero.1 (congrFun z i))
end w581521.Top.U
