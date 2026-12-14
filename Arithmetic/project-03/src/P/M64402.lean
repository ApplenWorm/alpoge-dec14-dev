import P.M38405
import P.M92043
import P.M12865
import P.M66894

namespace w439130.w611278.Dual.w750708

open w595962 w242173.K w242173.K.w561525 Matrix Complex w439130.w611278

variable {g M : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem w726251 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (a : V (Fin g))
    (b : w529675 (Fin g) M) :
    w304546 M Ω (w242173.K.w443008 Ω a) b = ex (-(w040329 a.1 ⬝ᵥ w242173.K.w443008 Ω a)) * w855666 b * v159054 1 (v749107 b) (w385834 Ω) a := by
  have e := congrFun (w177509 (P := (Ω, w242173.K.w443008 Ω a)) h b) (.inl (.inl true))
  simp only [w899672, w457676, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, w393588,
    w485562, one_mul] at e
  rw [e, w284339 h.1, mul_mul_mul_comm, ← w340837, neg_add_cancel, w340790, one_mul]

theorem w570146 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (w : Fin g → ℂ) (b : w529675 (Fin g) M) :
    w304546 M Ω ((M : ℂ) • w) b = w855666 b * w619250 M Ω w b := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨a, rfl⟩ := P.surjective w
  rw [hP]
  have e₁ : (M : ℂ) • w242173.K.w443008 Ω a = w242173.K.w443008 Ω ((M : ℝ) • a) := by
    rw [w371225, Complex.ofReal_natCast]
  have e₂ : v159054 1 (v749107 b) (w385834 Ω) ((M : ℝ) • a) = v821038 M Ω a b := rfl
  rw [e₁, w726251 h, e₂, w421579.w176660 h, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, w024670,
    w371225, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_natCast]
  have e₃ : ex (-((M : ℂ) * ((M : ℂ) * (w040329 a.1 ⬝ᵥ w242173.K.w443008 Ω a)))) * ex ((M : ℂ) ^ 2 * (w040329 a.1 ⬝ᵥ w242173.K.w443008 Ω a)) = 1 := by
    rw [← w340837, show -((M : ℂ) * ((M : ℂ) * (w040329 a.1 ⬝ᵥ w242173.K.w443008 Ω a))) + (M : ℂ) ^ 2 * (w040329 a.1 ⬝ᵥ w242173.K.w443008 Ω a) = 0 by ring,
      w340790]
  linear_combination (w855666 b * w619250 M Ω (w242173.K.w443008 Ω a) b) * e₃

private theorem w767631 (h : w100347 f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : w100347 (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.w808836 z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem w661859 {c : ℂ} (hc : c ≠ 0) (z : Fin g → ℂ) :
    z ∈ Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c) ↔ c⁻¹ • z ∈ Λ := by
  simp only [AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · exact fun hz => ⟨_, hz, smul_inv_smul₀ hc z⟩

private theorem w080912 (h : w100347 f Λ) {c : ℂ} (hc : c ≠ 0) :
    w100347 (fun z => f (c⁻¹ • z)) (Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c)) := by
  refine ⟨h.differentiable.comp (by fun_prop), fun z => h.ne_zero _, fun z t a k => ?_,
    fun z w => ?_, ?_⟩
  · have d : fderiv ℂ (fun z => f (c⁻¹ • z)) z t = fderiv ℂ f (c⁻¹ • z) (c⁻¹ • t) := by
      have hd : HasFDerivAt (fun z => f (c⁻¹ • z))
          ((fderiv ℂ f (c⁻¹ • z)).comp (c⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
        (h.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c⁻¹)
      rw [hd.fderiv]
      rfl
    have := h.w808836 _ _ a (d.symm.trans k)
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hc)
  · rw [h.fibre, w661859 hc, smul_sub]
  · obtain ⟨K, hK, hK'⟩ := h.compact
    refine ⟨(c • ·) '' K, hK.image (continuous_const_smul c), fun z => ?_⟩
    obtain ⟨w, hw, hzw⟩ := hK' (c⁻¹ • z)
    exact ⟨c • w, ⟨w, hw, rfl⟩, (w661859 hc _).2 (by rwa [smul_sub, inv_smul_smul₀ hc])⟩

def w322484 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : AddSubgroup (Fin g → ℂ) :=
  (v610481 τ).map (DistribSMul.toAddMonoidHom (Fin g → ℂ) (M : ℂ))

theorem w265595 {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) :
    z ∈ w322484 τ M ↔ w836993 τ M z := by
  simp only [w322484, AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply, v610481,
    AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply, w836993, Dual.w443008]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp

variable [Algebra w687479 ℂ]

theorem tor {τ : Matrix (Fin g) (Fin g) ℂ} (hM : 0 < M) (hE : Even M) (hτ : w208862 τ) :
    w123946.v261831 (algebraMap w687479 ℂ) (w322484 τ M) (w304546 M τ) := by
  have s : w421579 τ := hτ.1
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let L : (w529675 (Fin g) M → ℂ) ≃L[ℂ] (w529675 (Fin g) M → ℂ) :=
    .piCongrRight fun b => .unitsEquivAut ℂ (Units.mk0 (w855666 b) (w384488 _))
  have hf : (fun z => (L ∘ w619250 M τ) ((M : ℂ)⁻¹ • z)) = w304546 M τ := by
    funext z b
    conv_rhs => rw [← smul_inv_smul₀ M₀ z]
    rw [w570146 s]
    exact mul_comm _ _
  have E : w100347 (w304546 M τ) (w322484 τ M) := by
    rw [← hf]
    exact w080912 (w767631 (w037338 s hE hM.ne') L) M₀
  refine ⟨E.differentiable, E.ne_zero, E.fibre, E.w808836, E.compact, fun z n n₀ hz => ?_⟩
  obtain ⟨m, hm⟩ := (w265595 _).1 hz
  obtain ⟨y, κ, hκ⟩ := hτ.2 M (fun j => (M * m j : ℚ) / n) hM
  refine ⟨κ, y, ?_⟩
  have hz' : z = Dual.w443008 τ (fun j => (M * m j : ℚ) / n) := by
    have n₀' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [← inv_smul_smul₀ n₀' z, Nat.cast_smul_eq_nsmul ℂ, hm]
    simp only [Dual.w443008, ← mulVec_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hz']
  exact hκ

end w439130.w611278.Dual.w750708
