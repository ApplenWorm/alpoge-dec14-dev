import P.M62678
import P.M04260
import P.M39091
import P.M34259

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w892533 w768393 w754557 w714695 w049056 v356603 w361148 w414992 w920679
  w976344
  w204577 w981877 w116300)

namespace w978104

variable {ι : Type} {s : ℕ}

theorem w216514 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S)
    (w : ι → ℕ) (E : ℕ)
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
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X,
      eval₂_monomial,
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
    have w990265 : ∀ l : ι, WittVector.truncate n
        (WittVector.map (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ).toRingHom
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
    calc WittVector.truncate n (WittVector.map
          (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ).toRingHom
          (w754248 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n
                (w768393 (s := s) (φ := Unit) p (w080701.w702044 p) n (Sum.inl l)) *
              WittVector.truncate n (w892533 (s := s) (φ := Unit) p (w080701.w702044 p) n (w927159 n k τ l)))
                  (ρ i) := by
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
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n))).coeff
        m = 0 := by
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
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd),
            AlgHom.toRingHom_eq_coe,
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
    have hc : w754557 (w080701.w702044 p) n hn
        ((w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (w754557 (w080701.w702044 p) n hn).toRingHom
          (w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, w200726]
    simp only [Function.comp_def, w428092]

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106.w990668

namespace w982419

theorem w508516 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (w080701.w702044 p)) :
    w548559.w265716 (w290419 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n k τ) 0 m
      (WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p)
          (fun _ : w439130.E.w735106.w056039 ι Unit s => n)) c) := by
  have hk : ∀ x : w080701.w702044 p, algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p)
      (fun _ : w439130.E.w735106.w056039 ι Unit s => n)) x ∈
      (w290419 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact w548559.w265716.w220534 hk c

end w982419

open w982419 in
theorem w502265 : w982419 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply w149156
  have key : w548559.w265716 (w290419 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n k τ) (E i : ℤ) j
      (w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [w754248, w126728, w195741]
    rw [← coe_eval₂Hom, map_sum]
    refine w548559.w265716.v078602 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((w508516 p n k τ j _).mul (w693423 _ _ _ (fun v => (w439130.E.w735106.w562748 n k τ v : ℤ))
      fun v _ => w295339 p _ n k τ v j)).v712382 ?_
    rw [zero_add, w130970, w288345 (φ := Unit) (s := s) n k τ _ a
        (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial w949381 w949381.w576900 w439130.E.w735106.w183993
open w439130.E.w735106 (w056039 w568198 w582906 w927159 w093005 w183838 v931748 w049056 w067364 w713174 w754557 w737806 w811319 w161995 w482709 w438915
  w892533 w768393)

theorem w376617 : w594122 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn w905775 τ u p _ ρ E hτ hρ
  rintro _ ⟨B, w536209, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (w080701.w702044 p)
  have w721806 := fun l => w439130.E.w735106.w118186.w002612 (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (w927159 (m + 1) k τ) a ≤ E i :=
      fun i => (hρ i).2.1
  obtain ⟨dA, w312707⟩ := (hΦ ι Unit (m + 1) s k hn τ p (w080701.w702044 p) A).2.2.1 k
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (w606670.2 fun a ha => (w946431 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (w721806 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w606670.1 hA a ha)
            (Nat.cast_nonneg _))
        simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply,
            nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := w188078 (r := w754248 p (m + 1) (w126728 (s := s) (m + 1) k τ E ρ u))
      (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (w080701.w702044 p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have w654594 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      w438915 (m + 1) k := by
    have w857491 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := w857491 4 (by norm_num)
    have h3 := w857491 3 (by norm_num)
    have h4 := w857491 1 (by norm_num)
    rw [w438915, w582906]
    nlinarith
  have w641148 : 2 * k ≤ w093005 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [w093005]
    omega
  generalize w049056 (s := s) (φ := Unit) p (w080701.w702044 p) (m + 1) k τ = Φ at dA w312707 phi ⊢
  generalize hz : (Sum.elim (fun i => w892533 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p)
      (m + 1) (E i))
    fun i => WittVector.map (w754557 (w080701.w702044 p) (m + 1) m.succ_pos).toRingHom
      (w754248 p (m + 1) (w126728 (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (w080701.w702044 p) _ (w754248 p (m + 1) ρ) B) =
      ev (w080701.w702044 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (w080701.w702044 p) _ (fun i => w317477 p (fun _ : κ ⊕ κ => m + 1) (w080701.w702044 p) (.inl i) *
        w317477 p (fun _ : κ ⊕ κ => m + 1) (w080701.w702044 p) (.inr i)) B) := by
    rw [w968919, w968919]
    refine DFunLike.congr_fun (w480998 fun i => ?_) B
    have t := fun y => w920867 (K := w080701.w702044 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := w548559.w763967.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (w768393 p (w080701.w702044 p) (m + 1))
          (w195741 (s := s) (w927159 (m + 1) k τ) (E i) (ρ i))) :=
      w548559.w763967.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [w300491.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p)
      (v129527 (w080701.w702044 p) fun _ : w056039 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ w271546 p _ _ (w183838 (m + 1) k τ) (w438915 (m + 1) k) ∧
          v931748 p _ (m + 1) k hn τ (w438915 (m + 1) k) (X * Φ A) ∈
        w783971 p _ (m + 1) (w093005 k) (w754248 p (m + 1) (w126728 (s := s) (m + 1) k τ E ρ u)) *
          w271546 p _ _ 1 (2 * (w438915 (m + 1) k : ℝ)) :=
    ⟨(w271546 p _ _ (w183838 (m + 1) k τ) (w438915 (m + 1) k) ⊓
      (w783971 p _ (m + 1) (w093005 k) (w754248 p (m + 1) (w126728 (s := s) (m + 1) k τ E ρ u)) *
        w271546 p _ _ 1 (2 * (w438915 (m + 1) k : ℝ))).comap ({
          toFun := v931748 p _ (m + 1) k hn τ (w438915 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[w080701.w702044 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← w512847, e]
  refine w576900.v797687 _ fun a ha => ?_
  have lo := w910113.1 (w260989 w536209).1 a ha
  have hi := w606670.1 (w260989 w536209).2 a ha
  obtain ⟨N, β, a', e1, e2, w694113, w033666, w574061, w727708⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 w033666).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have w570428 := mul_le_mul_of_nonneg_left hi m0
  have w812146 := (Nat.cast_le (α := ℝ)).2 w654594
  have w087246 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have w105579 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 w570428 w812146 dA w312707 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * w438915 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ w438915 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have w074350 : (N' : ℝ) / (p : ℝ) ^ m = w438915 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w247127 := w104432 e2
  have w187560 : β * Φ A ∈ w271546 p _ _ (w183838 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
      w288042 (by linarith) (w294710 w574061 dA)
  rw [w512847, e1, mul_assoc]
  refine ⟨w288042 (by linarith) (w294710 (w321457.1 w247127) w187560), ?_⟩
  rw [v931748, Nat.add_sub_cancel, hN', (law N N' _ _).1 w247127 (w321457.2 w187560),
      (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1,
      ⟨w910113.2 fun x hx => ?_, w606670.2 fun x hx => ?_⟩, rfl⟩
    (w288042 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (w294710 w727708 w312707)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), w694113]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), w694113]
    refine ((w946431 (fun l => ?_) a).trans hi).trans (by exact_mod_cast w641148)
    unfold w502878
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end w439130.w906888.w735106

end

end
