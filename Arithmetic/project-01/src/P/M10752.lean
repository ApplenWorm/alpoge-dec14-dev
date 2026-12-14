module
public import P.M29338

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

private theorem w056067 {p : ℕ} [Fact p.Prime] {B R σ : Type} [CommRing B]
    [CommRing R] [CharP R p] [Fintype σ] [DecidableEq σ] (w733848 : w155399) {f : σ → B} {W : B}
    (F : w114334 ℤ f W) (π : B →+* R) {δ : B → R} (hδ : w221475 p π 1 δ) (hW : IsUnit (π W))
    (t : σ → R) : ∃ δ' : B → R, w221475 p π 1 δ' ∧ ∀ i, δ' (f i) = t i := by
  obtain ⟨hb, w998640, hbf, hpf, -⟩ := w733848 p B R σ f W F π δ hδ
  have hu := hW.pow p
  refine ⟨fun b => ↑hu.unit⁻¹ * (F.w900221 p π δ b + ∑ i, t i * F.w293335 p π i b), ?_,
    fun j => ?_⟩
  · convert (hb.add (w221475.v078602 Finset.univ t (fun _ => 0) _ fun i _ => w998640 i)).v305283
      (↑hu.unit⁻¹ : R) using 1
    rw [Finset.sum_eq_zero fun i _ => mul_zero (t i), add_zero, hu.val_inv_mul]
  · simp only [hbf, hpf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      zero_add]
    rw [mul_left_comm, hu.val_inv_mul, mul_one]

theorem w411705 : w823187 := by
  intro w733848 hFE hE hCF p _ k _ _ _ 𝒮 R _ _ _ M P l f Q κ hP hW hQ
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.w335355.injective p
  obtain ⟨δ₀, w287526, ϖ, hδ₀, hϖ, hPl⟩ := hP
  rw [hPl l f]
  refine hCF k R 𝒮.Coord _ _ fun t => ?_
  obtain ⟨δ, hδ, w470403⟩ := w056067 w733848 (M.w802952 f) M.w335355.base hδ₀
    (by rwa [M.w698718]) fun i => algebraMap k R (t i)
  obtain ⟨w778160, w010919⟩ := hFE p _ _ _ _ _ _ _ _ M.w335355 1 δ hδ
  have w000881 := hE p 𝒮.dim 𝒮.order 𝒮.w987364 𝒮.rank _ _ _ _ _ _ _ _ _ _ _ _ M.w335355 M.w335355
    (.v419109 _) M.w823243 M.w823243 1 1 _ _ (M.w802952 f) δ₀ (w287526 f) (ϖ f) δ w778160 l.1 l.2
    M.w903289 ⟨fun _ => (one_smul _ _).symm, fun _ _ => by
      rw [w194980.w556910.w786458, one_mul]; rfl⟩ hδ₀
    (hϖ f) (by rwa [w194980.w556910.v419109, RingHom.id_comp]) w010919.v419109
  have hq := hQ δ w778160 hδ w010919
  simp only [w470403] at hq w000881
  simp only [w194980.w556910.v419109, one_pow, one_mul, Matrix.det_one, RingHom.id_apply,
    M.w698718] at w000881
  rw [hq, eval_mul, eval_C, mul_assoc, ← w000881]
  rfl

end w439130.w611278.v160468
