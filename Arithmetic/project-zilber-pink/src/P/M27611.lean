import Mathlib
import P.M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.GL.w622718

noncomputable section

open Filter Topology w211692.F w211692.GL

theorem w653758 {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem w459166 {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
  have w846707 : 0 ≤ t := by linarith
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.log_le_rpow_div w846707 (half_pos hη)
  calc Real.log t ^ 2 ≤ (t ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / η ^ 2 * (t ^ (η / 2)) ^ 2 := by field_simp; ring
    _ = 4 / η ^ 2 * t ^ η := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul w846707]
        congr 1
        push_cast
        ring

theorem w808276 {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem w152765 {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (φ : MvPolynomial σ ℂ) :
    (MvPolynomial.bind₁ f φ).totalDegree ≤ φ.totalDegree := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc d i * (f i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = d i := mul_one _

theorem w315288 {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v w573381
  have h1 := MvPolynomial.vars_mul _ _ w573381
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem w817359 {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

section frame

variable {D : w704127} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : v623521 D.n 0} {g : w282877 D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ} {w196953 : v514832 D}

theorem w289756 {S' : v623521 w196953.w417231 w196953.ℓ} {m : ℕ} {x : X D.n 0} :
    x ∈ w196953.pull S S' m ↔ x ∈ S m ∧ w196953.emb m x ∈ S' m := by
  unfold v514832.pull
  exact Finset.mem_filter

theorem w543241 {m : ℕ} {y : X w196953.w417231 w196953.ℓ} : y ∈ w196953.w715144 S m ↔ ∃ x ∈ S m, w196953.emb m x = y := by
  unfold v514832.w715144
  exact Finset.mem_image

theorem w040319 (hF : w196953.Spec T N S g Λ Pm) (m : ℕ) : (w196953.w715144 S m).card = (S m).card := by
  classical
  unfold v514832.w715144
  convert Finset.card_image_of_injOn (hF.inj m)

theorem w506797 {S' : v623521 w196953.w417231 w196953.ℓ} (hS' : w538744 S' (w196953.w715144 S)) (m : ℕ) :
    (S' m).card ≤ (w196953.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((w196953.pull S S' m).image (w196953.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := w543241.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (w289756.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem w664256 (hF : w196953.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (e : w932335 D.n) :
    w846751 (g m x) e = (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * (w196953.emb m x).1 (w196953.eg e) := by
  unfold w846751
  rw [← hF.w281465 m x hx]
  exact hF.w254282 m _ e

theorem w733566 (hF : w196953.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (i : Fin w196953.ℓ) :
    (w196953.emb m x).2 i = ∑ j, ((w196953.w271790 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.w689330 m (w196953.emb m x), hF.w782393 m x hx]

theorem w466103 {n : ℕ} {T : ℕ → ℝ} {S : v623521 n 0} {μ : Fin n → ℚ} :
    μ ∈ Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in w947202, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem w185772 : w211692.GL.w879621 := by
  intro D T N S g Λ Pm w196953 hT hF
  refine ⟨fun hB => ?_, fun k w759249 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (w289756.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [w040319 hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := w543241.mp hy
    intro i
    refine ⟨g m x (w759249 i).1 (w759249 i).2.1 (w759249 i).2.2 - w196953.w586492 m (w759249 i), ?_⟩
    have h1 := w664256 hF hx (w759249 i)
    have h2 : w846751 (g m x) (w759249 i) = ((g m x (w759249 i).1 (w759249 i).2.1 (w759249 i).2.2 : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast w506797 hS' m

theorem w954991 : w211692.GL.w561667 := by
  intro D T N S g Λ Pm w196953 hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • w196953.w271790 i, hF.w826657 κ hκ, ?_⟩
  rw [w466103]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, w051468⟩ := w289756.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (w196953.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • w196953.w271790 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [w733566 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ w051468
  rw [e1, w653758] at h3
  exact h3.trans (w459166 (hT.2 m) hη)

theorem w738067 : w211692.GL.w265439 := by
  intro D T N S g Λ Pm w196953 hT hF w239942 hl S' hS' w880187
  set i0 : Fin w196953.ℓ := ⟨0, hl⟩ with w802658
  have w713276 : (Pi.single i0 (1 : ℚ) : Fin w196953.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin w196953.ℓ → ℚ) i • w196953.w271790 i) = w196953.w271790 i0 := by
    simp [Pi.single_apply]
  have w573381 := hF.w826657 _ w713276
  rw [hs] at w573381
  refine ⟨w196953.w271790 i0, w573381, ?_⟩
  obtain ⟨C0, w819175⟩ := hF.h_bound w239942
  rw [w466103]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [w819175, hF.w482009, w880187 C0] with m hb hc w005232
  obtain ⟨t0, w846707⟩ := w005232
  rcases (S' m).eq_empty_or_nonempty with he | ⟨w336534, w961844⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [w289756, he] at hx
  refine ⟨(w336534.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := w289756.mp hx
  have e0 : ∑ j, ((w196953.w271790 i0 j : ℚ) : ℝ) * (x.1 j).im = ((w196953.emb m x).2 i0).im := by
    rw [w733566 hF hxS, w653758]
  rw [e0]
  have hh : w196953.h m (w196953.emb m x) = w196953.h m w336534 := hc _ (hS' m hy) _ (hS' m w961844)
  have hb' := hb (w196953.emb m x) w336534
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have w038255 := w846707 _ hy
  have w342257 := w846707 _ w961844
  have w857782 : 1 ≤ T m := hT.2 m
  have w735590 : 0 < T m := by linarith
  have hd : ‖(w196953.emb m x).1 - w336534.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(w196953.emb m x).1 - w336534.1‖ = ‖((w196953.emb m x).1 - t0) - (w336534.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(w196953.emb m x).1 - t0‖ + ‖w336534.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have w728137 : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add w735590, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(w196953.emb m x).2 - w336534.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos w735590 C0).le).trans w728137.le)
  have hi : |((w196953.emb m x).2 i0).im - (w336534.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((w196953.emb m x).2 - w336534.2) i0).trans hE)
  have h1 := Real.one_le_rpow w857782 hη.le
  linarith

theorem w080237 : w211692.GL.w803185 := by
  intro D T N S g Λ Pm w196953 hT hF k w759249 w513829 S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, w736210, w779249, w137131⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial (w932335 D.n) ℂ := fun i =>
    (MvPolynomial.X (w759249 i) - MvPolynomial.C ((w196953.w586492 m (w759249 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : w932335 D.n → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (w759249 i) - ((w196953.w586492 m (w759249 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply w736210
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend w759249
      (fun i => ((w196953.w586492 m (w759249 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [w808276, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, w513829.extend_apply, hcan]
  · intro v w573381
    have h1 := MvPolynomial.vars_bind₁ σ G w573381
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := w315288 (w759249 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (w152765 σ (fun i => w817359 _ _ _) G).trans w779249
  · intro x hx
    obtain ⟨hxS, w051468⟩ := w289756.mp hx
    rw [w808276, ← w137131 _ w051468]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, w664256 hF hxS, hcan]

end

end w211692.GL.w622718
