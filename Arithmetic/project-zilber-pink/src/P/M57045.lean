import Mathlib
import P.M39599
import P.M86749
import P.M10736

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix

section Gen
open w581521.L w581521.LT w581521.E.w344946 w581521.w209888.R
variable {D : w063846}

theorem w989153 {W : w508236 D.n} {w : w295602 D.n ℚ} : w ∈ D.w481399 W ↔ ∀ x ∈ W, ad D.L ℚ x *ᵥ w = 0 := by
  simp only [w063846.w481399, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem w494453 {U : w508236 D.n} {t : w295602 D.n ℤ} {w : w295602 D.n ℚ} :
    w ∈ w581521.w209888.w525304 D U t ↔ w ∈ D.w481399 U ∧ ad D.L ℚ (w684624 t) *ᵥ w = 0 := by
  simp only [w581521.w209888.w525304, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem w628578 {v : w295602 D.n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ⇑φ ∘ v = 0) : v = 0 := by
  funext i; exact (Module.forall_dual_apply_eq_zero_iff ℚ (v i)).1 fun φ => congrFun (h φ) i

theorem w099465 (a b : w295602 D.n ℚ) : w729349 (a + b) = w729349 a + w729349 b := by funext i; simp [w729349]

theorem w811041 {U : w508236 D.n} {t : w295602 D.n ℤ}
    (hsub : ∀ a ∈ w581521.w209888.v657442 D U, ∀ b ∈ w581521.w209888.v657442 D U, ad D.L ℚ a *ᵥ b ∈ w581521.w209888.v657442 D U)
    (hc : ∀ s ∈ w581521.w209888.v657442 D U, ∀ w ∈ D.w481399 U, ad D.L ℚ s *ᵥ w = 0)
    (hab : ∀ w ∈ w581521.w209888.w525304 D U t, ∀ w' ∈ w581521.w209888.w525304 D U t, ad D.L ℚ w *ᵥ w' = 0) :
    ∀ a ∈ w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t, ∀ b ∈ w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t,
      ad D.L ℚ a *ᵥ b ∈ w581521.w209888.v657442 D U := by
  intro a ha b hb
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨s', hs', w', hw', rfl⟩ := Submodule.mem_sup.1 hb
  have e1 : ad D.L ℚ s *ᵥ w' = 0 := hc s hs w' (w494453.1 hw').1
  have e2 : ad D.L ℚ w *ᵥ s' = 0 := by rw [w605519, hc s' hs' w (w494453.1 hw).1, neg_zero]
  rw [w512220, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, e1, e2, hab w hw w' hw', add_zero, add_zero, add_zero]
  exact hsub s hs s' hs'

theorem w162813 {y : w295602 D.n ℝ} (hy : y ∈ w715738 D.L) : D.w046811 y * D.pm y = -Complex.I • D.pm y := by
  have a3 : D.w046811 y ^ 3 = -D.w046811 y := w178239 hy
  simp only [w063846.pm]
  calc D.w046811 y * ((2 : ℂ)⁻¹ • (Complex.I • D.w046811 y - D.w046811 y ^ 2))
        = (2 : ℂ)⁻¹ • (Complex.I • (D.w046811 y * D.w046811 y) - D.w046811 y * D.w046811 y ^ 2) := by
          rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul]
    _ = (2 : ℂ)⁻¹ • (Complex.I • D.w046811 y ^ 2 + D.w046811 y) := by rw [← pow_two, ← pow_succ', a3, sub_neg_eq_add]
    _ = -Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • D.w046811 y - D.w046811 y ^ 2)) := by
          rw [smul_comm, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add,
            add_comm]

theorem w642158 (w924829 : F.w311857) (w485162 : F.w814132) (w481204 : w775030) (y : w295602 D.n ℝ) (U : w508236 D.n) (t : w295602 D.n ℤ) (B : ℕ)
    (h : w581521.w209888.w997872 D y U t B) :
    (D.w668408 (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) y ∧ w684624 t ∈ w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t ∧
      (∀ a ∈ w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t, ad D.L ℚ (w684624 t) *ᵥ a = 0) ∧
      (∀ a ∈ w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t, (∀ a' ∈ w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t, ad D.L ℚ a *ᵥ a' = 0) →
        ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0)) ∧
    D.w107538 (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) = w581521.w209888.v657442 D U ∧
    ∀ x, D.w668408 (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) x → x ∈ D.v460018 (w581521.w209888.v657442 D U) y := by
  have hT : D.v970510 U y := h.w336717.1.1
  have hN : D.w496948 U y := hT.1
  have w679712 : D.w496948 (w581521.w209888.v657442 D U) y := (w581521.w209888.R.w232856 hT).1
  have w362383 : D.w481399 (w581521.w209888.v657442 D U) = D.w481399 U := (w481204 D U y hT).2.1
  have ht : w684624 t ∈ D.w481399 U := h.w524655.1.1
  have hc : ∀ s ∈ w581521.w209888.v657442 D U, ∀ w ∈ D.w481399 U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    w989153.1 (w362383 ▸ hw) s hs
  have hab : ∀ w ∈ w581521.w209888.w525304 D U t, ∀ w' ∈ w581521.w209888.w525304 D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.w524655.2.2 w hw w' (w494453.1 hw').2
  have hy0 : ∀ w ∈ w581521.w209888.w525304 D U t, ad D.L ℝ y *ᵥ w729349 w = 0 := fun w hw =>
    h.w524655.1.2 w (w494453.1 hw).1 (by rw [w605519, (w494453.1 hw).2, neg_zero])
  have hsub : ∀ a ∈ w581521.w209888.v657442 D U, ∀ b ∈ w581521.w209888.v657442 D U, ad D.L ℚ a *ᵥ b ∈ w581521.w209888.v657442 D U := w679712.2.1
  have w751357 := w811041 hsub hc hab
  have hSub : D.Sub (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) := fun a ha b hb =>
    Submodule.mem_sup_left (w751357 a ha b hb)
  have w190915 : w684624 t ∈ w581521.w209888.w525304 D U t := w494453.2 ⟨ht, w567354 _⟩
  have hyV : y ∈ w398963 (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) := by
    obtain ⟨a, ha, hz⟩ := (w924829 D U y hN).2.2.1
    have hat : ad D.L ℝ a *ᵥ w729349 (w684624 t) = 0 := w628578 fun φ => by
      rw [w194913]; exact (w989153.1 ht) _ (w990276.1 ha φ)
    have w500833 : ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0 := h.w524655.1.2 _ ht (w567354 _)
    have hz' : y - a ∈ w398963 (w581521.w209888.w525304 D U t) := w990276.2 fun φ => w494453.2 ⟨w990276.1 hz φ, by
      rw [w605519, ← w194913, w550753, Matrix.sub_mulVec, w500833, hat, sub_zero]; funext i; simp⟩
    have : y = a + (y - a) := by abel
    rw [this]
    exact add_mem (w156905.2 (w581521.w209888.R.w510716.trans le_sup_left) ha) (w156905.2 le_sup_right hz')
  have w333658 : ∀ s ∈ w581521.w209888.v657442 D U, (∀ a ∈ w581521.w209888.v657442 D U, ad D.L ℚ s *ᵥ a = 0) → s = 0 := by
    intro s hs hk
    refine w581521.v286093.w458269 w679712 hs fun a ha => ?_
    have hd : D.w107538 (w581521.w209888.v657442 D U) = w581521.w209888.v657442 D U := ((w485162 D (w581521.w209888.v657442 D U) y).2 (w581521.w209888.R.w232856 hT)).2.1
    rw [← hd] at ha
    refine Submodule.span_induction (p := fun a _ => s ⬝ᵥ w825663 D.L ℚ *ᵥ a = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      have := w519622 (L := D.L) x s x'
      rw [w605519, hk x hx, neg_zero, zero_dotProduct] at this
      exact neg_eq_zero.1 this.symm
    · simp
    · intro a b _ _ ha hb; rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  refine ⟨⟨⟨hN.1, hSub, hyV⟩, Submodule.mem_sup_right w190915, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    rw [Matrix.mulVec_add, w605519, hc s hs _ ht, neg_zero, (w494453.1 hw).2, add_zero]
  · intro a ha hk b hb
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    have hs0 : s = 0 := w333658 s hs fun a' ha' => by
      have := hk a' (Submodule.mem_sup_left ha')
      rw [w512220, Matrix.add_mulVec, w605519 w, hc a' ha' w (w494453.1 hw).1, neg_zero, add_zero] at this
      exact this
    rw [hs0, zero_add]
    exact h.w524655.2.2 w hw b hb
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact w751357 a ha b hb
    · have hd : D.w107538 (w581521.w209888.v657442 D U) = w581521.w209888.v657442 D U := ((w485162 D (w581521.w209888.v657442 D U) y).2 (w581521.w209888.R.w232856 hT)).2.1
      calc w581521.w209888.v657442 D U = D.w107538 (w581521.w209888.v657442 D U) := hd.symm
        _ ≤ _ := Submodule.span_mono (by
          rintro z ⟨a, ha, b, hb, e⟩; exact ⟨a, Submodule.mem_sup_left ha, b, Submodule.mem_sup_left hb, e⟩)
  · intro x hx
    have w788802 : D.w496948 (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) y := ⟨hN.1, hSub, fun v w573381 => by
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 w573381
      rw [w099465, Matrix.mulVec_add, hy0 w hw, add_zero]
      exact w156905.2 le_sup_left (w679712.2.2 s hs)⟩
    have w100227 := (w924829 D _ y w788802).2.2.2.2.2.1
    have w321023 := (w924829 D _ y w679712).2.2.2.2.2.1
    have hxV : x ∈ D.v460018 (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) y := ⟨hx.1, sub_mem hx.2.2 hyV⟩
    have hac : ∀ a, D.w046811 y *ᵥ w512442 D.n a = v337716 (ad D.L ℝ y *ᵥ w729349 a) := fun a => by
      rw [w063846.w046811, w962482, w108612, ← w801708]
    have w721173 : D.slice (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) y ≤ D.slice (w581521.w209888.v657442 D U) y := by
      intro z hz
      obtain ⟨hzV, v, w573381⟩ := Submodule.mem_inf.1 hz
      have hle : v015092 (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) ≤ v015092 (w581521.w209888.v657442 D U) ⊔ v015092 (w581521.w209888.w525304 D U t) :=
        w581521.w209888.R.w121806.2 fun a ha => by
          obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
          rw [map_add]
          exact add_mem (Submodule.mem_sup_left (w581521.w209888.R.w451526 hs)) (Submodule.mem_sup_right (w581521.w209888.R.w451526 hw))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hle hzV)
      have hw0 : D.w046811 y *ᵥ w = 0 := by
        have := w581521.w209888.R.w210872 (V := ⊥) (A := D.w046811 y) (fun a ha => by
          rw [hac, hy0 a ha, Submodule.mem_bot]; funext i; simp [v337716]) w hw
        exact (Submodule.mem_bot ℂ).1 this
      have hu1 : D.w046811 y *ᵥ u ∈ v015092 (w581521.w209888.v657442 D U) :=
        w581521.w209888.R.w210872 (A := D.w046811 y) (fun a ha => by rw [hac]; exact w581521.w209888.R.w318149 (w679712.2.2 a ha)) u hu
      have w922698 : D.w046811 y *ᵥ z = -Complex.I • z := by
        rw [← w573381, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, w162813 (w581521.v286093.w409743 hN.1), Matrix.smul_mulVec]
      rw [← huw, Matrix.mulVec_add, hw0, add_zero] at w922698
      have hw1 : w = Complex.I • (D.w046811 y *ᵥ u + Complex.I • u) := by
        rw [w922698, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, one_smul]; abel
      refine Submodule.mem_inf.2 ⟨?_, v, w573381⟩
      rw [← huw, hw1]
      exact add_mem hu (Submodule.smul_mem _ _ (add_mem hu1 (Submodule.smul_mem _ _ hu)))
    exact (w321023 x hx.1).2 (w721173 ((w100227 x hx.1).1 hxV))
theorem w680664 {n : ℕ} (A T : w427199 n ℚ) (hc : A * T = T * A) (hss : ∀ v, T *ᵥ (T *ᵥ v) = 0 → T *ᵥ v = 0) :
    ∃ m : ℕ, ∀ b, (A + (m : ℚ) • T) *ᵥ b = 0 → A *ᵥ b = 0 ∧ T *ᵥ b = 0 := by
  let w445784 := T.mulVecLin
  let R := LinearMap.range w445784
  have hTR : ∀ x ∈ R, w445784 x ∈ R := fun x _ => LinearMap.mem_range_self w445784 x
  have w180920 : ∀ x ∈ R, A.mulVecLin x ∈ R := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A *ᵥ u, by simp only [w445784, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc]⟩
  have w937202 : ∀ x ∈ R, T *ᵥ x = 0 → x = 0 := by
    rintro _ ⟨u, rfl⟩ h0; exact hss u h0
  let w975152 : R →ₗ[ℚ] R := w445784.restrict hTR
  let w642562 : R →ₗ[ℚ] R := A.mulVecLin.restrict w180920
  have inj : Function.Injective w975152 := by
    intro x y hxy
    have : T *ᵥ ((x : w295602 n ℚ) - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
    exact Subtype.ext (sub_eq_zero.1 (w937202 _ (sub_mem x.2 y.2) this))
  let e := LinearEquiv.ofInjectiveEndo w975152 inj
  let C : Module.End ℚ R := e.symm.toLinearMap ∘ₗ w642562
  have hp : minpoly ℚ C ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral C)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => -(m : ℚ))
    (fun a b h => by simpa using h)).exists_notMem_finset (minpoly ℚ C).roots.toFinset
  refine ⟨m, fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨T *ᵥ b, ⟨b, rfl⟩⟩
  have hr' : T *ᵥ (r : w295602 n ℚ) = T *ᵥ b := congrArg Subtype.val hr
  have hb' : A *ᵥ b + (m : ℚ) • (T *ᵥ b) = 0 := by rw [← hb, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hx : A *ᵥ (b - r) = -(A *ᵥ (r : w295602 n ℚ) + (m : ℚ) • (T *ᵥ (r : w295602 n ℚ))) := by
    rw [Matrix.mulVec_sub, hr']; linear_combination (norm := module) hb'
  have hxR : A *ᵥ (b - r) ∈ R := by
    rw [hx]; exact neg_mem (add_mem (w180920 _ r.2) (Submodule.smul_mem _ _ (hTR _ r.2)))
  have w318454 : T *ᵥ (A *ᵥ (b - r)) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hr', sub_self, Matrix.mulVec_zero]
  have hx0 := w937202 _ hxR w318454
  have w447083 : A *ᵥ (r : w295602 n ℚ) + (m : ℚ) • (T *ᵥ (r : w295602 n ℚ)) = 0 := by
    rw [hx0] at hx; exact neg_eq_zero.1 hx.symm
  have hr0 : r = 0 := by
    by_contra w713276
    have w050874 : C r = (-(m : ℚ)) • r := by
      have h1 : w642562 r = e ((-(m : ℚ)) • r) := by
        apply Subtype.ext
        show A *ᵥ (r : w295602 n ℚ) = T *ᵥ ((-(m : ℚ)) • (r : w295602 n ℚ))
        rw [Matrix.mulVec_smul, neg_smul, ← sub_eq_zero, sub_neg_eq_add, w447083]
      show e.symm (w642562 r) = _
      rw [h1, LinearEquiv.symm_apply_apply]
    have w000881 : C.HasEigenvalue (-(m : ℚ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 w050874, w713276⟩
    exact hm (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (Module.End.hasEigenvalue_iff_isRoot.1 w000881)))
  have w236941 : (r : w295602 n ℚ) = 0 := by rw [hr0]; rfl
  rw [w236941, Matrix.mulVec_zero] at hr'
  refine ⟨?_, hr'.symm⟩
  rw [w236941, sub_zero] at hx0; exact hx0

theorem w134836 {y : w295602 D.n ℝ} (hy : y ∈ D.X) (t : w295602 D.n ℚ) (w500833 : ad D.L ℝ y *ᵥ w729349 t = 0) :
    ∀ v, ad D.L ℚ t *ᵥ (ad D.L ℚ t *ᵥ v) = 0 → ad D.L ℚ t *ᵥ v = 0 := by
  intro v w573381
  have w173639 : ∀ u : w295602 D.n ℚ, w729349 (ad D.L ℚ t *ᵥ u) = ad D.L ℝ (w729349 t) *ᵥ w729349 u := fun u => by rw [w581521.v286093.w691207, w581521.v286093.w149188]
  have hw : ad D.L ℝ (w729349 t) *ᵥ w729349 (ad D.L ℚ t *ᵥ v) = 0 := by rw [← w173639, w573381]; funext i; simp [w729349]
  have hcomm : Commute (ad D.L ℝ y) (ad D.L ℝ (w729349 t)) := by
    have := w343292 (L := D.L) y (w729349 t); rw [w500833, w611040] at this; exact (sub_eq_zero.1 this.symm)
  have htc : Commute (w178655 D.L y) (ad D.L ℝ (w729349 t)) :=
    show Commute (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) _ from (Commute.one_left _).add_left ((hcomm.pow_left 2).smul_left _)
  have key : w729349 (ad D.L ℚ t *ᵥ v) ⬝ᵥ w825663 D.L ℝ *ᵥ w178655 D.L y *ᵥ (ad D.L ℝ (w729349 t) *ᵥ w729349 v) = 0 := by
    rw [Matrix.mulVec_mulVec (w729349 v) (w178655 D.L y), htc.eq, ← Matrix.mulVec_mulVec]
    have := w519622 (L := D.L) (w729349 t) (w729349 (ad D.L ℚ t *ᵥ v)) (w178655 D.L y *ᵥ w729349 v)
    rw [hw, zero_dotProduct] at this
    exact neg_eq_zero.1 this.symm
  have h0 : w729349 (ad D.L ℚ t *ᵥ v) ⬝ᵥ D.w569409 y *ᵥ w729349 (ad D.L ℚ t *ᵥ v) = 0 := by
    rw [w581521.v286093.w928618, show w178655 D.L y *ᵥ w729349 (ad D.L ℚ t *ᵥ v) = w178655 D.L y *ᵥ (ad D.L ℝ (w729349 t) *ᵥ w729349 v) by rw [w173639],
      key, neg_zero]
  by_contra w713276
  have hne' : w729349 (ad D.L ℚ t *ᵥ v) ≠ 0 := fun w918091 => w713276 (funext fun i => by
    have := congrFun w918091 i; simpa [w729349] using this)
  have := (w581521.v286093.w716345 hy).dotProduct_mulVec_pos hne'
  rw [star_trivial, h0] at this
  exact lt_irrefl _ this

theorem w808009 (w481204 : w775030) (y : w295602 D.n ℝ) (U : w508236 D.n) (t : w295602 D.n ℤ) (B : ℕ) (h : w581521.w209888.w997872 D y U t B)
    (w670618 : w581521.E.w202300 D (w581521.w209888.v657442 D U)) :
    ∃ a ∈ w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t := by
  have hT : D.v970510 U y := h.w336717.1.1
  have hN : D.w496948 U y := hT.1
  have w362383 : D.w481399 (w581521.w209888.v657442 D U) = D.w481399 U := (w481204 D U y hT).2.1
  have ht : w684624 t ∈ D.w481399 U := h.w524655.1.1
  have ht' : w684624 t ∈ D.w481399 (w581521.w209888.v657442 D U) := w362383.symm ▸ ht
  obtain ⟨a₀, ha₀, hreg⟩ := w670618
  have hat : ad D.L ℚ a₀ *ᵥ w684624 t = 0 := w989153.1 ht' a₀ ha₀
  have hcomm : ad D.L ℚ a₀ * ad D.L ℚ (w684624 t) = ad D.L ℚ (w684624 t) * ad D.L ℚ a₀ := by
    have := w343292 (L := D.L) a₀ (w684624 t); rw [hat, w611040] at this; exact sub_eq_zero.1 this.symm
  have w500833 : ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0 := h.w524655.1.2 _ ht (w567354 _)
  obtain ⟨m, hm⟩ := w680664 _ _ hcomm (w134836 hN.1 (w684624 t) w500833)
  refine ⟨a₀ + (m : ℚ) • w684624 t, add_mem (Submodule.mem_sup_left ha₀)
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (w494453.2 ⟨ht, w567354 _⟩))), fun b hb => ?_⟩
  rw [w512220, w758509] at hb
  obtain ⟨hA, w789912⟩ := hm b hb
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (hreg b hA)
  have w082701 : ad D.L ℚ (w684624 t) *ᵥ s = 0 := by rw [w605519, w989153.1 ht' s hs, neg_zero]
  refine Submodule.mem_sup.2 ⟨s, hs, c, w494453.2 ⟨w362383 ▸ hc, ?_⟩, rfl⟩
  rw [Matrix.mulVec_add, w082701, zero_add] at w789912; exact w789912
theorem w127217 {P Q : w508236 D.n} {N₁ N₂ : ℕ} (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p ⬝ᵥ w825663 D.L ℚ *ᵥ q = 0)
    (d1 : D.v699124 P N₁) (d2 : D.v699124 Q N₂) : D.v699124 (P ⊔ Q) (N₁ * N₂) := by
  refine ⟨Nat.mul_pos d1.1 d2.1, fun a => ?_⟩
  obtain ⟨b₁, hb₁, o₁⟩ := d1.2 a
  obtain ⟨b₂, hb₂, o₂⟩ := d2.2 a
  have hcz : w684624 ((N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂) = (N₂ : ℚ) • w684624 b₁ + (N₁ : ℚ) • w684624 b₂ := by
    funext i; simp [w684624]
  refine ⟨(N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂, ?_, fun x hx => ?_⟩
  · rw [hcz]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hb₁)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hb₂))
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  have hsym : ∀ u v : w295602 D.n ℚ, u ⬝ᵥ w825663 D.L ℚ *ᵥ v = v ⬝ᵥ w825663 D.L ℚ *ᵥ u := fun u v => w198395 (L := D.L) u v
  have e1 := o₁ p hp
  have e2 := o₂ q hq
  have w694113 : w684624 b₂ ⬝ᵥ w825663 D.L ℚ *ᵥ p = 0 := by rw [hsym]; exact hPQ p hp _ hb₂
  have w033666 : w684624 b₁ ⬝ᵥ w825663 D.L ℚ *ᵥ q = 0 := hPQ _ hb₁ q hq
  rw [hcz, Matrix.mulVec_add, dotProduct_add]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at e1 e2 ⊢
  push_cast
  linear_combination (N₂ : ℚ) * e1 - (N₁ : ℚ) * w694113 + (N₁ : ℚ) * e2 - (N₂ : ℚ) * w033666

theorem w816651 (w485162 : F.w814132) (w481204 : w775030) (c : ℕ)
    (hc : ∀ (U : w508236 D.n) (X : ℕ), w581521.w234091.w591806 U X → (∀ y, D.w496948 U y → ∃ N ≤ (X + 2) ^ c, D.v699124 U N) ∧
      ∀ V, w581521.w234091.w591806 V X → w581521.w234091.w591806 (U ⊓ V) ((X + 2) ^ c) ∧ w581521.w234091.w591806 (w581521.w234091.w568142 D U V) ((X + 2) ^ c))
    (y : w295602 D.n ℝ) (U : w508236 D.n) (t : w295602 D.n ℤ) (B : ℕ) (h : w581521.w209888.w997872 D y U t B) :
    ∃ N ≤ (B + 2) ^ (((c + 1) * c + 1) * c + 1), D.v699124 (w581521.w209888.v657442 D U ⊔ w581521.w209888.w525304 D U t) N := by
  have hT : D.v970510 U y := h.w336717.1.1
  have hN : D.w496948 U y := hT.1
  have w362383 : D.w481399 (w581521.w209888.v657442 D U) = D.w481399 U := (w481204 D U y hT).2.1
  have ht : w684624 t ∈ D.w481399 U := h.w524655.1.1
  have hcs : ∀ s ∈ w581521.w209888.v657442 D U, ∀ w ∈ D.w481399 U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    w989153.1 (w362383 ▸ hw) s hs
  have hab : ∀ w ∈ w581521.w209888.w525304 D U t, ∀ w' ∈ w581521.w209888.w525304 D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.w524655.2.2 w hw w' (w494453.1 hw').2
  have hy0 : ∀ w ∈ w581521.w209888.w525304 D U t, ad D.L ℝ y *ᵥ w729349 w = 0 := fun w hw =>
    h.w524655.1.2 w (w494453.1 hw).1 (by rw [w605519, (w494453.1 hw).2, neg_zero])
  set Z := w581521.w234091.w568142 D (Submodule.span ℚ {w684624 t}) ⊥ with w512847
  have w751761 : ∀ b, b ∈ Z ↔ ad D.L ℚ (w684624 t) *ᵥ b = 0 := by
    intro b
    simp only [w512847, w581521.w234091.w568142, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb; exact hb _ (Submodule.mem_span_singleton_self _)
    · intro hb x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [w758509, Matrix.smul_mulVec, hb, smul_zero]
  have w232799 : w581521.w209888.w525304 D U t = w581521.w234091.w568142 D Z ⊥ := by
    ext b
    simp only [w581521.w234091.w568142, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb x hx
      rw [w605519, h.w524655.2.2 b hb x ((w751761 x).1 hx), neg_zero]
    · intro hb
      refine w494453.2 ⟨w989153.2 fun u hu => hb u ((w751761 u).2 ?_), hb _ ((w751761 _).2 (w567354 _))⟩
      rw [w605519, w989153.1 ht u hu, neg_zero]
  obtain ⟨N₁, w080460, w110546⟩ := h.w336717.2
  have w214875 : w581521.w234091.w591806 (Submodule.span ℚ {w684624 t}) B := Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨Submodule.mem_span_singleton_self _, t, rfl, h.w524655.2.1⟩))
  have w684398 : ∀ X, w581521.w234091.w591806 (⊥ : w508236 D.n) X := fun X => bot_le
  have sZ := ((hc _ B w214875).2 ⊥ (w684398 B)).2
  have w605006 := ((hc Z _ sZ).2 ⊥ (w684398 _)).2
  rw [← w232799] at w605006
  have w165050 : D.w496948 (w581521.w209888.w525304 D U t) y := ⟨hN.1, fun a ha b hb => by rw [hab a ha b hb]; exact zero_mem _,
    fun x hx => by rw [hy0 x hx]; exact zero_mem _⟩
  obtain ⟨N₂, hN₂, w469865⟩ := (hc _ _ w605006).1 y w165050
  have hPQ : ∀ p ∈ w581521.w209888.v657442 D U, ∀ q ∈ w581521.w209888.w525304 D U t, p ⬝ᵥ w825663 D.L ℚ *ᵥ q = 0 := by
    intro p hp q hq
    have hd : D.w107538 (w581521.w209888.v657442 D U) = w581521.w209888.v657442 D U := ((w485162 D (w581521.w209888.v657442 D U) y).2 (w581521.w209888.R.w232856 hT)).2.1
    rw [← hd] at hp
    refine Submodule.span_induction (p := fun p _ => p ⬝ᵥ w825663 D.L ℚ *ᵥ q = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      rw [w519622, hcs x (hd ▸ hx) q (w494453.1 hq).1, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
    · simp
    · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro r a _ ha; rw [smul_dotProduct, ha, smul_zero]
  refine ⟨N₁ * N₂, ?_, w127217 hPQ w110546 w469865⟩
  have hq3 : 3 ≤ B + 2 := by have := w110546.1; omega
  have aux : ∀ k X : ℕ, X ≤ (B + 2) ^ k → X + 2 ≤ (B + 2) ^ (k + 1) := by
    intro k X hX
    have h1 : 1 ≤ (B + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have s1 := aux c ((B + 2) ^ c) le_rfl
  have s2 : ((B + 2) ^ c + 2) ^ c ≤ (B + 2) ^ ((c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left s1 c
  have w624511 := aux _ _ s2
  have w886459 : (((B + 2) ^ c + 2) ^ c + 2) ^ c ≤ (B + 2) ^ (((c + 1) * c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left w624511 c
  calc N₁ * N₂ ≤ (B + 2) * (B + 2) ^ (((c + 1) * c + 1) * c) :=
        Nat.mul_le_mul (by omega) (hN₂.trans w886459)
    _ = (B + 2) ^ (((c + 1) * c + 1) * c + 1) := by rw [pow_succ, mul_comm]
end Gen

theorem w240160 (w924829 : F.w311857) (w485162 : F.w814132) (w481204 : w775030) (w942729 : w581521.w234091.w481345) : w802107 := by
  intro D
  obtain ⟨c, hc⟩ := w942729 D
  refine ⟨((c + 1) * c + 1) * c + 1, fun y U t B h w670618 => ?_⟩
  have r := w642158 w924829 w485162 w481204 y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, w808009 w481204 y U t B h w670618⟩, w816651 w485162 w481204 c hc y U t B h, r.2.1, r.2.2⟩

theorem w922821 (w924829 : F.w311857) (w485162 : F.w814132) (w942729 : w581521.w234091.w481345) : w802107 := w240160 w924829 w485162 (w431272 w485162) w942729

end w581521.w248003
