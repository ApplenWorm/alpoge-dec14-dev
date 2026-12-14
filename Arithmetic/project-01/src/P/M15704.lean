import P.M08444
import P.M86298

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w892533 w768393 w754557 w714695 w049056 v356603 w361148 w414992 w920679 w976344
  w204577 w981877 w116300)

namespace w978104

variable {ι : Type} {s : ℕ}

theorem w216514 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S) (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : w056039 ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt w568198 ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (w195741 (s := s) w E U) := by
  classical
  have h1 : pt w568198 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt w568198), hb]
  have hu : IsUnit (pt w568198) := ⟨⟨pt w568198, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [w195741, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt w568198 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt w568198 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt w568198 ^ (E - Finsupp.weight w a) * pt w568198 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt w568198 ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X, eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem w200726 (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _

end w978104

open w978104 in
theorem w744881 : w978104 := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have w592256 : ∀ x y : WittVector p (v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply w592256
    have w990265 : ∀ l : ι, WittVector.truncate n (WittVector.map (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ).toRingHom
        (w317477 p (fun _ : ι => n) (w080701.w702044 p) l)) =
        WittVector.truncate n (w768393 (s := s) (φ := Unit) p (w080701.w702044 p) n (Sum.inl l)) *
          WittVector.truncate n (w892533 (s := s) (φ := Unit) p (w080701.w702044 p) n (w927159 n k τ l)) := by
      intro l
      rw [← map_mul, w361148]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [w317477, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w049056, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ).toRingHom
          (w754248 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n (w768393 (s := s) (φ := Unit) p (w080701.w702044 p) n (Sum.inl l)) *
              WittVector.truncate n (w892533 (s := s) (φ := Unit) p (w080701.w702044 p) n (w927159 n k τ l))) (ρ i) := by
          rw [w754248, eval₂_comp_left, eval₂_comp_left, w200726]
          simp only [Function.comp_def, w990265]
      _ = WittVector.truncate n (w892533 (s := s) (φ := Unit) p (w080701.w702044 p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ w768393 (s := s) (φ := Unit) p (w080701.w702044 p) n)
              (w195741 (s := s) (w927159 n k τ) (E i) (ρ i)) :=
          w216514 _ (w927159 n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ w768393 p (w080701.w702044 p) n)
            (fun w219224 => WittVector.truncate n (w892533 p (w080701.w702044 p) n w219224))
            (fun w219224 => by
              simp only [Function.comp_apply, w414992]
              exact w976344 p n hn w219224)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n))).coeff m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n))).coeff m = 0 ∨
        (w714695 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (w116300 p _ n)
      · exact Or.inl (h1 m h)
    have w428092 : ∀ l : w056039 ι Unit s, WittVector.map (w754557 (w080701.w702044 p) n hn).toRingHom
        (w317477 p (fun _ : w056039 ι Unit s => n) (w080701.w702044 p) l) = w768393 p (w080701.w702044 p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [w361148]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [w317477, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact w981877 _ n hn _ (fun h => by
            have := congrArg (fun v : v973332 (fun _ : w056039 ι Unit s => n) => v.1.1) h
            simp [w568198, v356603] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + w714695 p (w080701.w702044 p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [w317477, w714695, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact w204577 _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact w981877 _ n hn _ (fun h => by
              have := congrArg (fun v : v973332 (fun _ : w056039 ι Unit s => n) => v.1.2) h
              simp [v356603] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [w920679]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [w317477, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact w981877 _ n hn _ (fun h => by
            have := congrArg (fun v : v973332 (fun _ : w056039 ι Unit s => n) => v.1.1) h
            simp [w568198, v356603] at this)
        · rw [dif_neg hm, map_zero]
    have hr : w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (w317477 p (fun _ : w056039 ι Unit s => n) (w080701.w702044 p))
          (w195741 (s := s) (w927159 n k τ) (E i) (ρ i)) := rfl
    have hc : w754557 (w080701.w702044 p) n hn ((w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (w754557 (w080701.w702044 p) n hn).toRingHom
          (w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, w200726]
    simp only [Function.comp_def, w428092]

end w439130.w906888.w735106
