import Mathlib
import P.M76433
set_option autoImplicit false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798

namespace w286666
variable {g : ℕ}

lemma w636942 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [det_neg]; intro hu; apply h
      rw [isUnit_iff_ne_zero] at hu ⊢; exact right_ne_zero_of_mul hu
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

def w299072 (γ : w467740 g) : w467740 g :=
  ⟨-γ.1, by
    have h := γ.2
    rw [SymplecticGroup.mem_iff] at h ⊢
    simp only [transpose_neg, neg_mul, mul_neg, neg_neg]; exact h⟩

lemma w189613 (A : v460876 g ℤ) : (-A).map (Int.cast : ℤ → ℂ) = -(A.map (Int.cast : ℤ → ℂ)) := by
  ext i j; simp

lemma v807688 (A : v460876 g ℤ) (τ : w300491 g) : den (-A) τ = -den A τ := by
  unfold den; rw [w189613]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, neg_add]

lemma w680580 (A : v460876 g ℤ) (τ : w300491 g) : v089970 (-A) τ = v089970 A τ := by
  unfold v089970; rw [v807688, w636942, w189613]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, ← neg_add, neg_mul_neg]

lemma w628060 {N d : ℕ} {A B : v460876 g ℤ} (h : w217070 N A B) (hd : d ∣ N) : w217070 d A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)

lemma shift (M : ℕ) (hM : 0 < M) (A : v460876 g ℤ) (hA : w217070 (2 * M ^ 2) A 1) (c : w529675 g M) :
    ∃ k : w768082 g → ℤ, A.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (((c i : ℕ) : ℤ) : ℂ) / M) =
      fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
  choose q hq using hA
  have w646646 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA' : ∀ i j, (A i j : ℂ) = (((1 : v460876 g ℤ) i j : ℤ) : ℂ) + 2 * (M : ℂ) ^ 2 * (q i j : ℂ) := by
    intro i j
    have h := hq i j
    rw [Matrix.sub_apply] at h
    have h' : A i j = (1 : v460876 g ℤ) i j + 2 * (M : ℤ) ^ 2 * q i j := by push_cast at h; linarith
    rw [h']; push_cast; ring
  refine ⟨fun i => ∑ j, q i j * ((c j : ℕ) : ℤ), ?_⟩
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hA', add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, (((1 : v460876 g ℤ) i j : ℤ) : ℂ) * ((((c j : ℕ) : ℤ) : ℂ) / M) = (((c i : ℕ) : ℤ) : ℂ) / M := by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end w286666

open w286666 in
theorem w346427 (w403607 : w806478) (w026017 : w585534) (w617111 : w438868) {g M : ℕ} (hM : 0 < M) (w889174 : 2 ∣ M)
    (γ : w467740 g) (hγ : w217070 (2 * M ^ 2) γ.1 1) (v : w541248 g) (w573381 : v ∈ w624951 g) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : w529675 g M,
      w864701 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) = κ * w864701 (sym (w177209 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) ∧
      den γ.1 (sym v) *ᵥ w901389 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        κ • w901389 (sym (w177209 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) := by
  have h4 : (4 : ℕ) ∣ 2 * M ^ 2 := by
    obtain ⟨k, rfl⟩ := w889174; exact ⟨2 * k ^ 2, by ring⟩
  obtain ⟨κ, hκ, h⟩ := w617111 g γ (w628060 hγ h4) v w573381
  refine ⟨κ, hκ, fun c => ?_⟩
  have hx : (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M := by
    funext i; simp
  obtain ⟨k, hk⟩ := shift M hM γ.1 hγ c
  obtain ⟨h1, h2⟩ := h (fun i => ((c i : ℕ) : ℂ) / M)
  obtain ⟨e1, e2⟩ := w026017 g M (sym (w177209 γ v)) (fun i => ((c i : ℕ) : ℤ)) k hM
  have hs : w154094 ℂ γ *ᵥ (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
    rw [hx]; exact hk
  rw [hs] at h1 h2
  rw [e1, ← hx] at h1
  rw [e2, ← hx] at h2
  exact ⟨h1, h2⟩

namespace w286666
variable {g : ℕ}

lemma w222141 {ι : Type} (w : ι → Fin g → ℂ)
    (hw : Submodule.span ℂ (Set.range w) = ⊤) : ∃ y : Fin g → ι, (of fun j a => w (y a) j).det ≠ 0 := by
  obtain ⟨κ, a, -, w217862, hli⟩ := exists_linearIndependent' ℂ w
  rw [hw] at w217862
  let b := Module.Basis.mk hli w217862.ge
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨a ∘ e.symm, ?_⟩
  have w382661 : LinearIndependent ℂ (fun i => w (a (e.symm i))) := hli.comp e.symm e.symm.injective
  have hu : IsUnit (of fun i => w (a (e.symm i))) := linearIndependent_rows_iff_isUnit.1 w382661
  have h : (of fun j a' => w ((a ∘ e.symm) a') j) = (of fun i => w (a (e.symm i)))ᵀ := by ext; rfl
  rw [h, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma w521880 {ι : Type} (w : ι → Fin g → ℂ) :
    Submodule.span ℂ (Set.range w) = ⊤ ∨ ∃ ξ : Fin g → ℂ, ξ ≠ 0 ∧ ∀ i, w i ⬝ᵥ ξ = 0 := by
  rcases eq_or_ne (Submodule.span ℂ (Set.range w)) ⊤ with h | h
  · exact Or.inl h
  · right
    obtain ⟨f, w029106, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfx : ∀ x, f x = x ⬝ᵥ fun j => f fun k => if j = k then 1 else 0 := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [dotProduct, smul_eq_mul]
    refine ⟨fun j => f fun k => if j = k then 1 else 0, ?_, fun i => ?_⟩
    · intro h0; apply w029106
      refine LinearMap.ext fun x => ?_
      rw [hfx, h0, dotProduct_zero]; rfl
    · rw [← hfx]; exact hf (Submodule.subset_span ⟨i, rfl⟩)

lemma w889715 (τ : w300491 g) (hτ : τ ∈ w499241 g) (ξ : Fin g → ℂ) :
    ∃ η₁ η₂ : Fin g → ℝ, ∀ j, ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j = ξ j := by
  set Y := τ.map im
  set X := τ.map re
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.2 hτ.2.det_pos.ne'
  set η₂ : Fin g → ℝ := -(Y⁻¹ *ᵥ fun j => (ξ j).im)
  have w294601 : Y *ᵥ η₂ = -(fun j => (ξ j).im) := by
    simp only [η₂, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨fun j => (ξ j).re + (X *ᵥ η₂) j, η₂, fun j => ?_⟩
  have w795422 : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).re = (X *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.re_sum, X]
  have w588651 : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).im = (Y *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.im_sum, Y]
  apply Complex.ext
  · rw [sub_re, w795422, ofReal_re]; ring
  · rw [sub_im, w588651, w294601, ofReal_im]; simp

lemma w222781 {R : Type} [CommRing R] (u : Fin g ⊕ Fin g → R) :
    Matrix.J (Fin g) R *ᵥ u = Sum.elim (fun j => -u (.inr j)) (fun j => u (.inl j)) := by
  funext i
  cases i <;> simp [Matrix.J, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

lemma w410411 (τ : w300491 g) (z : w613553 g → ℝ) : w309952 τ z = w864701 τ (fun i => ((z i : ℝ) : ℂ)) := by
  unfold w309952 w864701 w179415
  dsimp only
  congr 1; funext n
  congr 1
  have hu : (fun j => ((n j : ℤ) : ℂ) + -((z (.inr j) : ℝ) : ℂ)) = fun j => ((n j : ℤ) : ℂ) - ((z (.inr j) : ℝ) : ℂ) := by
    funext j; ring
  rw [hu]
  have h2 : (fun j => -((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ)) =
      -((fun j => ((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ))) := by
    simp [dotProduct]
  rw [h2]; ring

end w286666

namespace w286666
variable {g : ℕ}

lemma w734088 (w403607 : w806478) (M : ℕ) (v : w541248 g) (w573381 : v ∈ w624951 g) (c : w529675 g M) (η : w613553 g → ℝ) :
    HasDerivAt (fun t : ℝ => v892529 M (sym v) (0 + t • η) c)
      (-(2 * Real.pi * I) * ((fun i => ((η i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ
        (fromRows (sym v) (1 : w300491 g) *ᵥ w901389 (sym v) (fun i => ((c i : ℕ) : ℂ) / M)))) 0 := by
  set τ := sym v
  set w804753 : w613553 g → ℝ := fun i => ((c i : ℕ) : ℝ) / M with hxr
  set w972207 : w768082 g → ℂ := fun i => ((c i : ℕ) : ℂ) / M with hxc
  set w254364 : w768082 g → ℂ := fun i => ((η i : ℝ) : ℂ) with w528013
  set a : ℝ := w804753 ⬝ᵥ J (Fin g) ℝ *ᵥ η with ha
  set K : ℂ := 2 * Real.pi * I * (-(a : ℂ) / 2) with hK
  obtain ⟨-, hv'⟩ := w403607 g
  obtain ⟨hA, -, hD, -⟩ := hv' v w573381 w972207
  have hd : DifferentiableAt ℂ (w864701 τ) w972207 :=
    (hA.comp (analyticAt_const.prod analyticAt_id) : AnalyticAt ℂ (fun y => w864701 τ y) w972207).differentiableAt
  have w539097 : HasDerivAt (fun t : ℝ => w972207 + t • w254364) w254364 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w254364).const_add w972207
  have w125360 : HasDerivAt (fun t : ℝ => w864701 τ (w972207 + t • w254364)) (fderiv ℂ (w864701 τ) w972207 w254364) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 w539097 (by simp)
  have hph : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * K)) K 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const K).cexp
  have H := hph.mul w125360
  have w990265 : (fun t : ℝ => v892529 M τ (0 + t • η) c) =
      fun t : ℝ => exp ((t : ℂ) * K) * w864701 τ (w972207 + t • w254364) := by
    funext t
    simp only [v892529, v269580, w410411]
    congr 1
    · unfold ex; congr 1
      rw [zero_add, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hxr, ← ha, hK]
      push_cast; ring
    · congr 1; funext i
      simp [hxc, w528013]
  rw [w990265]
  convert H using 1
  rw [hD]
  have hB : w254364 ⬝ᵥ J (Fin g) ℂ *ᵥ w972207 = -(a : ℂ) := by
    rw [ha, w222781, w222781]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w528013, hxc, hxr]
    push_cast
    rw [← sub_eq_zero]
    simp only [mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro j _; ring
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hB]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, zero_smul, add_zero, smul_eq_mul, hK]
  ring

lemma v233583 (τ : w300491 g) (hτ : τ.IsSymm) (η₁ η₂ : Fin g → ℝ) (w : Fin g → ℂ) :
    (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ (fromRows τ (1 : w300491 g) *ᵥ w) =
      -(w ⬝ᵥ fun j => ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) := by
  have e : (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) =
      Sum.elim (fun j => ((η₁ j : ℝ) : ℂ)) (fun j => ((η₂ j : ℝ) : ℂ)) := by
    funext i; cases i <;> rfl
  have hf : fromRows τ (1 : w300491 g) *ᵥ w = Sum.elim (τ *ᵥ w) w := by
    funext i; cases i <;> simp [mulVec, dotProduct, Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [e, hf, w222781]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hd : ∀ p q r s : Fin g → ℂ, Sum.elim p q ⬝ᵥ Sum.elim r s = p ⬝ᵥ r + q ⬝ᵥ s := by
    intro p q r s; simp [dotProduct, Fintype.sum_sum_type]
  rw [hd, dotProduct_mulVec, ← mulVec_transpose, hτ.eq]
  simp only [dotProduct]
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro j _; ring

lemma w683426 (w450594 : w811979) (w403607 : w806478) {M : ℕ} (hM : 0 < M) (w889174 : 2 ∣ M) (v : w541248 g) (w573381 : v ∈ w624951 g) :
    ∃ y : Fin g → w529675 g M, (of fun j a => w901389 (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 := by
  rcases w521880 (fun c : w529675 g M => w901389 (sym v) (fun i => ((c i : ℕ) : ℂ) / M)) with h | ⟨ξ, hξ, hw⟩
  · exact w222141 _ h
  · exfalso
    have hτ : sym v ∈ w499241 g := w573381
    obtain ⟨η₁, η₂, hη⟩ := w889715 (sym v) hτ ξ
    have w474137 : (fun j => ((η₁ j : ℝ) : ℂ) - (sym v *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) = ξ := funext hη
    have hF := (w450594 g M hM w889174 (sym v) hτ).2.2.1 0 (Sum.elim η₁ η₂) 0 (fun c => by
      have := w734088 w403607 M v w573381 c (Sum.elim η₁ η₂)
      rw [v233583 (sym v) hτ.1, w474137, hw c] at this
      simpa using this)
    apply hξ
    funext j
    rw [← hη j]
    have h1 : η₁ = 0 := funext fun k => by simpa using congrFun hF (.inl k)
    have h2 : η₂ = 0 := funext fun k => by simpa using congrFun hF (.inr k)
    subst h1 h2
    simp [mulVec, dotProduct]

end w286666

theorem w454077 : w603228 := by
  intro w450594 w403607 w026017 w617111 g M hM w889174
  refine ⟨fun v w573381 => w286666.w683426 w450594 w403607 hM w889174 v w573381, ?_⟩
  intro γ ε hε hγ v w573381 c₀ c
  have w868546 : ∀ τ : w300491 g, w814753 M τ c₀ = w864701 τ (fun i => ((c₀ i : ℕ) : ℂ) / M) := by
    intro τ; unfold w814753; rw [(w403607 g).1]; congr 1; funext i; push_cast; rfl
  rcases hε with rfl | rfl
  · have hγ' : w217070 (2 * M ^ 2) γ.1 1 := by simpa using hγ
    obtain ⟨κ, -, h⟩ := w346427 w403607 w026017 w617111 hM w889174 γ hγ' v w573381
    rw [w868546, w868546, (h c₀).1, (h c).2, smul_smul]
    congr 1; push_cast; ring
  · have hγ' : w217070 (2 * M ^ 2) (w286666.w299072 γ).1 1 := by
      intro i j
      have h0 := hγ i j
      have e : ((w286666.w299072 γ).1 - 1) i j = -((γ.1 - (-1 : ℤ) • 1) i j) := by
        simp [w286666.w299072, Matrix.sub_apply]; ring
      rw [e]; exact (dvd_neg).2 h0
    obtain ⟨κ, -, h⟩ := w346427 w403607 w026017 w617111 hM w889174 (w286666.w299072 γ) hγ' v w573381
    have hact : w177209 (w286666.w299072 γ) v = w177209 γ v := by
      unfold w177209; show w074208 (v089970 (-γ.1) (sym v)) = w074208 (v089970 γ.1 (sym v)); rw [w286666.w680580]
    have hden : den (w286666.w299072 γ).1 (sym v) = -den γ.1 (sym v) := w286666.v807688 γ.1 (sym v)
    rw [hact, hden] at h
    have h2 := (h c).2
    rw [neg_mulVec] at h2
    have h3 : den γ.1 (sym v) *ᵥ w901389 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        -(κ • w901389 (sym (w177209 γ v)) (fun i => ((c i : ℕ) : ℂ) / M)) := by rw [← h2, neg_neg]
    rw [w868546, w868546, (h c₀).1, h3, smul_neg, smul_smul, ← neg_smul]
    congr 1; push_cast; ring

end w228282.w468798
