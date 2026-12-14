import Mathlib
import P.M07519
set_option autoImplicit false

namespace w810138.F
open MvPolynomial

section
variable {κ : Type}

private theorem w310208 {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k)
    (s : ℂ) (y : κ → ℂ) : eval (s • y) F = s ^ k * eval y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i ∈ d.support, d i = k := by
    rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp_rw [smul_eq_mul, Finsupp.sum, Pi.one_apply, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hk]
  ring

private theorem w479998 (q : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (map (Int.castRingHom ℂ) q).coeff m ∈ Set.range ((↑) : ℤ → ℂ) := by
  rw [coeff_map]
  exact ⟨_, rfl⟩

private theorem w244799 {K : Set ℂ} {x : κ → ℂ} {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ w071643 K x) : eval x Q = 0 := by
  have hle : w071643 K x ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr hP.2
  exact RingHom.mem_ker.mp (hle hQ)

private theorem w867662 (K : Subfield ℂ) (hK : IsAlgClosed K) :
    w340002 ≤ K := by
  intro z hz
  have w500641 : z ∈ algebraicClosure ℚ ℂ := hz
  have w769612 : IsIntegral K z := (mem_algebraicClosure_iff'.mp w500641).tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K z
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible w769612))
  rw [← hy]
  exact y.2

end

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private theorem w633928 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) : θ τ = θ τ c₀ • v343061 θ c₀ τ := by
  funext c
  simp [v343061, mul_div_cancel₀ _ h]

private theorem w659348 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (hτ : eval (θ τ) F = 0) : eval (v343061 θ c₀ τ) F = 0 := by
  rw [w633928 h, w310208 hF] at hτ
  exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ h)

private theorem w509005 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) (hτ : eval (v343061 θ c₀ τ) F = 0) : eval (θ τ) F = 0 := by
  rw [w633928 h, w310208 hF, hτ, mul_zero]

end

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem w438013 (hK2 : v952115) (hG : w579015) (hM : v827334 X θ 𝒯) {W : Set A}
    {K : Set ℂ} (hW : w989219 X (w357546 θ) W) (hKc : K.Countable) : ∃ p ∈ W, W ⊆ v807956 X θ K p := by
  have w894875 : W ⊆ X := by
    obtain ⟨⟨T₀, -, w608196⟩, -⟩ := hW
    rw [w608196]
    exact fun τ h => h.1
  obtain ⟨τ₀, w242663⟩ := hW.2.1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne τ₀ (w894875 w242663))
  obtain ⟨hB, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hprime, w827268, T, hT, w246785⟩ := hB W hW ⟨τ₀, w242663, hc₀⟩
  obtain ⟨x, hx, hgen⟩ := hG κ (w255389 θ c₀ W) (K ∪ Set.range ((↑) : ℤ → ℂ)) hprime
    (hKc.union (Set.countable_range _))
  have w254762 : ∏ i ∈ T, x i ≠ 0 := by
    intro h0
    refine w246785 (hgen _ (fun m => Or.inr ?_) ?_)
    · have w428092 : (∏ i ∈ T, MvPolynomial.X i : MvPolynomial κ ℂ) =
          map (Int.castRingHom ℂ) (∏ i ∈ T, MvPolynomial.X i) := by
        simp [map_prod]
      rw [w428092]
      exact w479998 _ m
    · simp only [map_prod, eval_X]
      exact h0
  have w300802 : w255389 θ c₀ X ≤ w255389 θ c₀ W :=
    vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨w894875 h.1, h.2⟩)
  obtain ⟨p, hp, hpc, hpx⟩ := (hC _ w300802).1 x hx ⟨T, hT, w254762⟩
  rw [w827268] at hp
  refine ⟨p, hp, fun σ hσ => ⟨w894875 hσ, ?_⟩⟩
  rintro f ⟨k, F, hF, w379302, rfl⟩ hfp
  have w644548 : eval x F = 0 := hpx ▸ w659348 hpc hF hfp
  rw [← w827268] at hσ
  exact hσ.2 F (hgen F (fun m => Or.inl (w379302 m)) w644548) k hF

private theorem w205667 (hK1 : v575289) (hK2 : v952115) (w205450 : w738794) (hP1 : w047994)
    (hM : v827334 X θ 𝒯) (hX : w174506 θ w340002 X) (K : Subfield ℂ) (hK : IsAlgClosed K) {p : A}
    (hp : p ∈ X) {c₀ : κ} (hc₀ : θ p c₀ ≠ 0) :
    w989219 X (w357546 θ) (v807956 X θ K p) ∧ w255389 θ c₀ (v807956 X θ K p) = w071643 K (v343061 θ c₀ p) ∧
      ∀ r, r ≤ dim X (w357546 θ) (v807956 X θ K p) ↔
        ∃ j : Fin r → κ, AlgebraicIndependent K (v343061 θ c₀ p ∘ j) := by
  have hprime : (w071643 K (v343061 θ c₀ p)).IsPrime := (hP1 κ K (v343061 θ c₀ p)).1 hK
  have w313712 : v343061 θ c₀ p c₀ = 1 := div_self hc₀
  have hsub : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ w071643 K (v343061 θ c₀ p) := by
    refine Ideal.subset_span ⟨fun m => ?_, by simp [w313712]⟩
    have w428092 : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) =
        map (Int.castRingHom ℂ) (MvPolynomial.X c₀ - 1) := by
      simp
    obtain ⟨n, hn⟩ := w428092 ▸ w479998 (MvPolynomial.X c₀ - 1) m
    rw [← hn]
    exact intCast_mem K n
  have w364374 : v246913 X θ (w071643 K (v343061 θ c₀ p)) = v807956 X θ K p := by
    ext τ
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨k, F, hF, w379302, rfl⟩ hfp
      exact hQ F (Ideal.subset_span ⟨w379302, w659348 hc₀ hF hfp⟩) k hF
    · rintro ⟨hτ, hloc⟩
      refine ⟨hτ, fun Q hQ k w305288 => ?_⟩
      refine Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) ?_ ?_ ?_ ?_
        ((hP1 κ K (v343061 θ c₀ p)).2.1 Q hQ k w305288)
      · rintro F ⟨hF, w379302, w644548⟩
        exact hloc (fun σ => eval (θ σ) F) ⟨k, F, hF, w379302, rfl⟩ (w509005 hc₀ hF w644548)
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro a b _ hb
        simp [smul_eval, hb]
  have hT : ∃ T ∈ 𝒯, ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial κ ℂ) ∉ w071643 K (v343061 θ c₀ p) := by
    obtain ⟨T, hT, w172530⟩ := hM.w344779 p hp
    refine ⟨T, hT, fun hmem => ?_⟩
    have h0 := w244799 hmem
    simp only [map_prod, eval_X] at h0
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp h0
    have w787637 : θ p i / θ p c₀ = 0 := hxi
    exact Finset.prod_ne_zero_iff.mp w172530 i hi ((div_eq_zero_iff.mp w787637).resolve_right hc₀)
  have w948457 : w255389 θ c₀ X ≤ w071643 K (v343061 θ c₀ p) := by
    intro Q hQ
    have w715335 : ∀ τ ∈ X, θ τ c₀ ≠ 0 → eval (v343061 θ c₀ τ) Q = 0 := fun τ hτ w242877 =>
      (mem_vanishingIdeal_iff.mp hQ) _ ⟨τ, ⟨hτ, w242877⟩, rfl⟩
    let H : MvPolynomial κ ℂ := MvPolynomial.X c₀ * ∑ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent i Q * MvPolynomial.X c₀ ^ (Q.totalDegree - i)
    have hH : H.IsHomogeneous (Q.totalDegree + 1) := by
      rw [add_comm]
      refine (isHomogeneous_X ℂ c₀).mul (IsHomogeneous.sum _ _ _ fun i hi => ?_)
      have hi' : i + (Q.totalDegree - i) = Q.totalDegree :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa [hi'] using (homogeneousComponent_isHomogeneous i Q).mul
        (isHomogeneous_X_pow (R := ℂ) c₀ (Q.totalDegree - i))
    have w471291 : ∀ y : κ → ℂ, y c₀ = 1 → eval y H = eval y Q := by
      intro y hy
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hy]
    have w674471 : ∀ τ ∈ X, eval (θ τ) H = 0 := by
      intro τ hτ
      by_cases w242877 : θ τ c₀ = 0
      · simp [H, w242877]
      · exact w509005 w242877 hH
          ((w471291 (v343061 θ c₀ τ) (div_self w242877)).trans (w715335 τ hτ w242877))
    have w568824 : H ∈ w071643 K (v343061 θ c₀ p) := by
      refine Submodule.span_induction (p := fun F _ => F ∈ w071643 K (v343061 θ c₀ p)) ?_ ?_ ?_ ?_
        (hX (Q.totalDegree + 1) H hH w674471)
      · rintro F ⟨hF, w225260, w783819⟩
        exact Ideal.subset_span ⟨fun m => w867662 K hK (w225260 m),
          w659348 hc₀ hF (w783819 p hp)⟩
      · exact zero_mem _
      · intro a b _ _ ha hb
        exact add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hb
    have w062960 : Ideal.Quotient.mk (w071643 K (v343061 θ c₀ p)) (MvPolynomial.X c₀) = 1 := by
      rw [Ideal.Quotient.eq.mpr hsub, map_one]
    have w106632 : Ideal.Quotient.mk (w071643 K (v343061 θ c₀ p)) H =
        Ideal.Quotient.mk (w071643 K (v343061 θ c₀ p)) Q := by
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, w062960]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at w568824 ⊢
    rw [← w106632]
    exact w568824
  obtain ⟨-, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨w401429, w718637⟩ := (hC _ w948457).2 hprime hT
  rw [w364374] at w401429 w718637
  refine ⟨w401429, w718637, fun r => ?_⟩
  rw [(w205450 A κ X θ 𝒯 hM).2 _ c₀ w401429 ⟨p, ⟨hp, fun _ _ h => h⟩, hc₀⟩, w718637,
    (hK1 κ _ hprime).1 r]
  exact exists_congr fun j => (hP1 κ K (v343061 θ c₀ p)).2.2 r j

end
end w810138.F

theorem w810138.F.w838463 : w810138.F.v575289 → w810138.F.v952115 → w810138.F.w738794 → w810138.F.w047994 → w810138.F.w579015 → w810138.F.w260135 := by
  intro hK1 hK2 w205450 hP1 hG A κ _ X θ 𝒯 hM
  refine ⟨fun W K hW hKc => w438013 hK2 hG hM hW hKc, fun hX K hK p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne p hp)
  exact ⟨(w205667 hK1 hK2 w205450 hP1 hM hX K hK hp hc₀).1, fun c₁ hc₁ =>
    (w205667 hK1 hK2 w205450 hP1 hM hX K hK hp hc₁).2⟩
