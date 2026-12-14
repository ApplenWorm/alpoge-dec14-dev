import P.M35447

noncomputable section

namespace w439130.w902588.w647378

namespace w858906

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem w548955 (P : w877358 k F) : P.v121985 (0 : F) = 0 := by
  have w181343 : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    exact ⟨fun _ => trivial, fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩⟩
  have hn : P.w600707 0 = 0 := by
    unfold w877358.w600707
    rw [w181343]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [w877358.v121985, P.R.zero_mem, hn]

theorem w721711 [w030724 k F] (hL : w325526) (P : w877358 k F) {z : F}
    (hz : P.v121985 z = 1) (c : k) : z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, w548955] at hz
    exact absurd hz (by norm_num)
  · rw [hL.w041664 k F P c hc] at hz
    exact absurd hz (by norm_num)

theorem w605126 [w030724 k F] (hL : w325526) (X : Frame k F) (P : w877358 k F)
    {z : F} (hz : P.v121985 z = 1) : X.D z ≠ 0 := by
  intro h0
  obtain ⟨D', hD'⟩ := hL.w348956 k F z (w721711 hL P hz)
  have hD := hL.w302471 k F D' X.D z hD'
  rw [h0, zero_smul] at hD
  have := X.hD
  rw [hD] at this
  simp at this

def w801046 (j : F ≃ₐ[k] F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk' (j.toLinearMap ∘ₗ D.toLinearMap ∘ₗ j.symm.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, map_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl

theorem w429126 (j : F ≃ₐ[k] F) (D : Derivation k F F) (f : F) :
    w801046 j D f = j (D (j.symm f)) := rfl

theorem w702426 [w030724 k F] (hL : w325526) (X : Frame k F) (j : F ≃ₐ[k] F) (f : F) :
    X.D (j f) = X.D (j X.x) * j (X.D f) := by
  have h1 : w801046 j X.D (j X.x) = 1 := by
    rw [w429126, AlgEquiv.symm_apply_apply, X.hD, map_one]
  have hD := hL.w302471 k F (w801046 j X.D) X.D (j X.x) h1
  conv_lhs => rw [hD]
  rw [Derivation.smul_apply, w429126, AlgEquiv.symm_apply_apply, smul_eq_mul]

theorem w567474 [w030724 k F] (hL : w325526) (X : Frame k F) (j : F ≃ₐ[k] F) :
    X.D (j X.x) ≠ 0 := by
  intro h0
  have h := w702426 hL X j (j.symm X.x)
  rw [AlgEquiv.apply_symm_apply, X.hD, h0, zero_mul] at h
  exact one_ne_zero h

theorem w722058 [w030724 k F] (hL : w325526) (X : Frame k F) (j : F ≃ₐ[k] F) {q : F}
    (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 ∈ X.R 2 0 := by
  unfold Frame.R at hq ⊢
  rw [hL.w335429] at hq ⊢
  intro Q
  let ψ : w205338 k F F := ⟨j.symm.toRingEquiv, RingEquiv.refl k, fun c => by simp⟩
  set P := Q.v412612 ψ
  have w472461 : ∀ g, Q.v121985 g = P.v121985 (j.symm g) := fun g =>
    ((hL.w716734 k F F ψ Q g).1).symm
  obtain ⟨z, hz⟩ := hL.w477299 k F P
  have hz' : Q.v121985 (j z) = 1 := by rw [w472461, AlgEquiv.symm_apply_apply, hz]
  have w552198 := hL.w381394 k F X Q (j z) hz'
  have hKP := hL.w381394 k F X P z hz
  set c := X.D (j X.x)
  have hc0 : c ≠ 0 := w567474 hL X j
  set u := j.symm c with hu
  have hu0 : u ≠ 0 := by simpa [hu] using hc0
  have hDz := w605126 hL X P hz
  have w681560 := hq P
  by_cases w190203 : q = 0
  · left
    simp [w190203]
  right
  have e1 : Q.v121985 (X.D (j z)) = P.v121985 u + P.v121985 (X.D z) := by
    rw [w702426 hL X j z, w472461, map_mul, AlgEquiv.symm_apply_apply,
      hL.w633397 k F P _ _ hu0 hDz]
  have e2 : Q.v121985 (j q * c ^ 2) = P.v121985 q + 2 * P.v121985 u := by
    rw [w472461, map_mul, map_pow, AlgEquiv.symm_apply_apply, pow_two,
      hL.w633397 k F P _ _ w190203 (mul_ne_zero hu0 hu0), hL.w633397 k F P _ _ hu0 hu0]
    ring
  rcases w681560 with h | h
  · exact absurd h w190203
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at h ⊢
  rw [e2]
  rw [hKP] at h
  rw [w552198, e1]
  linarith

theorem w245718 [w030724 k F] (hL : w325526) (hP : v436139) (X : Frame k F) (hV : w546972 X)
    (j : F ≃ₐ[k] F) {q : F} (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 = q := by
  obtain ⟨-, θ, w099518, -, -, hlast⟩ := hP k F X
  have hq' := w722058 hL X j hq
  have hθ : ∀ d : Derivation ℤ k k,
      θ d ⟨j q * X.D (j X.x) ^ 2, hq'⟩ = θ d ⟨q, hq⟩ := fun d =>
    hlast j.toRingEquiv (RingEquiv.refl k) (fun c => by simp) d d (fun c => rfl) ⟨q, hq⟩
      ⟨j q * X.D (j X.x) ^ 2, hq'⟩ rfl
  have hsub := Submodule.sub_mem _ hq' hq
  have h0 := hV _ hsub fun d a ha => by
    rw [w099518 d a ha ⟨_, hsub⟩]
    have : (⟨j q * X.D (j X.x) ^ 2 - q, hsub⟩ : X.R 2 0) =
        ⟨j q * X.D (j X.x) ^ 2, hq'⟩ - ⟨q, hq⟩ := rfl
    rw [this, map_sub, hθ, sub_self]
  exact sub_eq_zero.mp h0

end w858906

open w858906 in
theorem w961877 : w417878 := by
  intro hL hP k F _ _ _ _ X hg hV j
  have w009678 : X.D (j X.x) ^ 2 ≠ 0 := pow_ne_zero 2 (w567474 hL X j)
  have hgen := hL.w592436 k F X 2 (Or.inl ⟨rfl, hg⟩)
  have key : ∀ f ∈ IntermediateField.adjoin k
      {f : F | ∃ q ∈ X.R 2 0, ∃ q' ∈ X.R 2 0, q' ≠ 0 ∧ f = q / q'}, j f = f := fun f hf => by
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨q, hq, q', hq', -, rfl⟩ := hx
      rw [map_div₀, eq_div_of_mul_eq w009678 (w245718 hL hP X hV j hq),
        eq_div_of_mul_eq w009678 (w245718 hL hP X hV j hq'), div_div_div_cancel_right₀ w009678]
    | algebraMap x => exact j.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  ext f
  rw [AlgEquiv.one_apply]
  exact key f (hgen ▸ IntermediateField.mem_top)

end w439130.w902588.w647378
