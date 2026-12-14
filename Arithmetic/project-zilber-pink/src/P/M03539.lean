import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section

namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma w310208 {σ : Type} {n : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) P = t ^ n * eval x P := by
  classical
  simp only [eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd]
  ring

private lemma w458412 {σ : Type} (C : Set (σ → ℂ))
    (hC : ∀ x ∈ C, ∀ t : ℂ, t ≠ 0 → t • x ∈ C) {P : MvPolynomial σ ℂ}
    (hP : ∀ x ∈ C, eval x P = 0) (k : ℕ) : ∀ x ∈ C, eval x (homogeneousComponent k P) = 0 := by
  classical
  intro x hx
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hp : ∀ t : ℂ, p.eval t = eval (t • x) P := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum,
      w310208 (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have w579418 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, hP _ (hC x hx t ht)]
  by_cases hk : k ≤ P.totalDegree
  · have h := congrArg (fun q => q.coeff k) w579418
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at h
    simpa [Nat.lt_succ_of_le hk] using h
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private lemma w945431 {n k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    ∃ S : MvPolynomial (Fin n) ℂ, S ≠ 0 ∧
      ∀ y : Fin n → ℂ, eval y S = eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P := by
  have w597734 : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ),
      eval y (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) Q) =
        eval (Fin.cons 1 y : Fin (n + 1) → ℂ) Q := by
    intro Q y
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have w000881 := w597734 P
  refine ⟨_, fun hS => h0 ?_, w000881⟩
  have w264725 : ∀ y : Fin n → ℂ, eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P = 0 := fun y => by
    rw [← w000881, hS, map_zero]
  have w940141 : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hzs : z = z 0 • (Fin.cons 1 (fun i => z i.succ / z 0) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [mul_div_cancel₀ _ hz]
      rw [map_mul, map_zero, hzs, w310208 hP, w264725, mul_zero, mul_zero]
  rcases mul_eq_zero.mp w940141 with h | h
  · exact absurd h (X_ne_zero _)
  · exact h

private lemma w729539 {n : ℕ} {R : MvPolynomial (Fin n) ℂ} (h0 : R ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℂ, H ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ,
      (z 0 ≠ 0 → eval (fun i => z i.succ / z 0) R = 0) → eval z H = 0 := by
  classical
  set D := R.totalDegree
  let H₀ : MvPolynomial (Fin (n + 1)) ℂ := ∑ k ∈ Finset.range (D + 1),
    X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k R)
  have w000881 : ∀ z : Fin (n + 1) → ℂ, z 0 ≠ 0 →
      eval z H₀ = z 0 ^ D * eval (fun i => z i.succ / z 0) R := by
    intro z hz
    have hz' : z ∘ Fin.succ = z 0 • (fun i => z i.succ / z 0) := by
      funext i
      simp [mul_div_cancel₀ _ hz]
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [H₀, map_sum, map_mul, map_pow, eval_X, eval_rename, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz', w310208 (homogeneousComponent_isHomogeneous k R), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine ⟨X 0 * H₀, fun h => h0 ?_, fun z hz => ?_⟩
  · have hH : H₀ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (X_ne_zero _)
      · exact h1
    apply MvPolynomial.funext
    intro y
    have h1 := w000881 (Fin.cons 1 y) (by simp)
    rw [hH, map_zero] at h1
    simpa using h1.symm
  · by_cases h : z 0 = 0
    · simp [h]
    · rw [map_mul, w000881 z h, hz h]
      simp

variable {g M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}

private lemma w126646 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma w259323 (hL2 : v972529) (Γ : Subgroup (w467740 g)) (X : Set (w300491 g)) :
    X ⊆ w059429 Γ X := by
  intro x hx
  refine ⟨1, Γ.one_mem, x, hx, ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have w313712 : v886128 ((1 : w467740 g) : v460876 g ℤ) = 1 := by
    simp [v886128]
  rw [h1, w313712, (h3 x).1]

private lemma w878315 (hA2 : v011509) (hL : w816164 g M 𝒯) {X : Set (w300491 g)} (hX : X ⊆ w499241 g)
    {f : w300491 g → ℂ} (hf : f ∈ w500648 M) (h : ∀ x ∈ X, f x = 0) :
    ∀ x ∈ w059429 (w006465 g M) X, f x = 0 := by
  rintro x ⟨γ, hγ, τ', hτ', rfl⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := ((hA2 g M 𝒯 hL).1 γ).1 hγ τ' (hX hτ')
  have h' : eval (w814753 M τ') P = 0 := h τ' hτ'
  change eval (w814753 M (v089970 γ.1 τ')) P = 0
  rw [hs, w310208 hP, h', mul_zero]

private lemma w139760 (hA2 : v011509) (w427030 : w800264) (w848249 : w029086) (w808654 : w879315) (hL : w816164 g M 𝒯)
    {𝔩 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ) :
    ∀ f ∈ w500648 M, ∀ f' ∈ w500648 M, (∀ x ∈ v460018 𝔩 τ, f x * f' x = 0) →
      (∀ x ∈ v460018 𝔩 τ, f x = 0) ∨ ∀ x ∈ v460018 𝔩 τ, f' x = 0 := by
  intro f hf f' hf' w728137
  obtain ⟨D, Φ, hΦ⟩ := w427030 g 𝔩 τ hN
  have hws : v460018 𝔩 τ ⊆ w499241 g := fun x hx => hx.1
  have w376869 := (w808654 g M 𝒯 hL (v460018 𝔩 τ) τ (w457948 𝔩 τ) D Φ hws hΦ).1
  have hdiff : ∀ f ∈ w500648 M, DifferentiableOn ℂ (fun w => f (Φ w)) D := by
    rintro f ⟨k, P, hP, -, rfl⟩
    exact w376869 _ ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 k P hP).w499379
  have hmem : ∀ w ∈ D, Φ w ∈ v460018 𝔩 τ := fun w hw => hΦ.w373349 ▸ Set.mem_image_of_mem Φ hw
  have w264725 : ∀ (h : w300491 g → ℂ), (∀ w ∈ D, h (Φ w) = 0) → ∀ x ∈ v460018 𝔩 τ, h x = 0 := by
    intro h hD x hx
    rw [← hΦ.w373349] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hD w hw
  rcases (w848249 (w457948 𝔩 τ) D (fun w => f (Φ w)) hΦ.op hΦ.conv (hdiff f hf)).2 (fun w => f' (Φ w))
      (hdiff f' hf') (fun w hw => w728137 _ (hmem w hw)) with h | h
  · exact Or.inl (w264725 f h)
  · exact Or.inr (w264725 f' h)

private lemma w108764 (hL2 : v972529) (hA2 : v011509) (w726046 : w731612) (hL : w816164 g M 𝒯) {𝔩 : Lie g}
    {τ : w300491 g} (hN : w496948 𝔩 τ) : v556251 (w500648 M) (w059429 (w006465 g M) (v460018 𝔩 τ)) := by
  have hws : v460018 𝔩 τ ⊆ w499241 g := fun x hx => hx.1
  have hL' := hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL'
  refine ⟨{f | f ∈ w500648 M ∧ ∀ x ∈ v460018 𝔩 τ, f x = 0}, fun f hf => hf.1, ?_⟩
  ext x
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨w126646 hL2 γ (hws hτ'),
      fun f hf => w878315 hA2 hL hws hf.1 hf.2 _ ⟨γ, hγ, τ', hτ', rfl⟩⟩
  · rintro ⟨hx, hxf⟩
    have hC := w726046 g M 𝒯 hL 𝔩 τ hN Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    simp only at hC
    set A := v439092 (Sum.elim (fun _ => 1) (fun e : Empty => e.elim))
      (Sum.elim (fun i τ => w814753 M τ i) (fun e : Empty => e.elim)) (v460018 𝔩 τ)
    have hAs : ∀ z ∈ A, ∀ t : ℂ, t ≠ 0 → t • z ∈ A := by
      rintro z ⟨s, hs, τ', hτ', hz⟩ t ht
      refine ⟨t * s, mul_ne_zero ht hs, τ', hτ', fun i => ?_⟩
      cases i with
      | inl i => simp only [Pi.smul_apply, hz, smul_eq_mul, Sum.elim_inl, pow_one]; ring
      | inr e => exact e.elim
    let y : w529675 g M ⊕ Empty → ℂ := Sum.elim (w814753 M x) (fun e => e.elim)
    have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
      rw [mem_zeroLocus_iff]
      intro R hR
      rw [mem_vanishingIdeal_iff] at hR
      have hcomp : ∀ k, eval y (homogeneousComponent k R) = 0 := by
        intro k
        set P : MvPolynomial (w529675 g M) ℂ :=
          rename (Sum.elim id (fun e : Empty => e.elim)) (homogeneousComponent k R) with hP
        have w627885 : P.IsHomogeneous k := (homogeneousComponent_isHomogeneous k R).rename_isHomogeneous
        have w834150 : ∀ z : w529675 g M → ℂ,
            eval z P = eval (Sum.elim z (fun e : Empty => e.elim)) (homogeneousComponent k R) := by
          intro z
          rw [hP, eval_rename]
          have hz : z ∘ Sum.elim id (fun e : Empty => e.elim) = Sum.elim z (fun e : Empty => e.elim) := by
            funext i
            cases i with
            | inl i => rfl
            | inr e => exact e.elim
          rw [hz]
        have hf : (fun τ => eval (w814753 M τ) P) ∈ w500648 M := ⟨k, P, w627885, fun _ => Set.mem_univ _, rfl⟩
        have w307406 : ∀ x' ∈ v460018 𝔩 τ, eval (w814753 M x') P = 0 := by
          intro x' hx'
          rw [w834150]
          refine w458412 A hAs (fun z hz => ?_) k _ ⟨1, one_ne_zero, x', hx', fun i => ?_⟩
          · exact hR z hz
          · cases i with
            | inl i => simp
            | inr e => exact e.elim
        have h := hxf _ ⟨hf, w307406⟩
        rw [w834150] at h
        exact h
      show eval y R = 0
      rw [← sum_homogeneousComponent R, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    obtain ⟨T, hT, w172530⟩ := hB.w344779 x hx
    obtain ⟨s, hs, τ', hτ', hyx⟩ := hC y hy ⟨T, hT, by simpa [y] using w172530⟩
    have w484628 : w478944 (w814753 M τ') (w814753 M x) := ⟨s, hs, funext fun i => by simpa [y] using hyx (.inl i)⟩
    obtain ⟨γ, hγ, w320829⟩ := hB.sep τ' (hws hτ') x hx w484628
    exact ⟨γ, hγ, τ', hτ', w320829⟩

private lemma w299470 (hL2 : v972529) (w847376 : w973823) (hA2 : v011509) (w427030 : w800264) (w848249 : w029086) (w808654 : w879315)
    (w726046 : w731612) (hL : w816164 g M 𝒯) {𝔩 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ) :
    w989219 (w500648 M) (w059429 (w006465 g M) (v460018 𝔩 τ)) := by
  have hws : v460018 𝔩 τ ⊆ w499241 g := fun x hx => hx.1
  have hsub := w259323 hL2 (w006465 g M) (v460018 𝔩 τ)
  have w694745 : ∀ x ∈ w059429 (w006465 g M) (v460018 𝔩 τ), x ∈ w499241 g := by
    rintro x ⟨γ, -, τ', hτ', rfl⟩
    exact w126646 hL2 γ (hws hτ')
  refine ⟨w108764 hL2 hA2 w726046 hL hN, ⟨τ, hsub (w847376 g 𝔩 τ hN).1⟩, ?_⟩
  rintro Y Z ⟨w090124, hTY, rfl⟩ ⟨w931492, w658307, rfl⟩ w079372
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x₁, hx₁, w681869⟩, ⟨x₂, hx₂, hx₂'⟩⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at w681869 hx₂'
  obtain ⟨f, w834811, hf₁⟩ := w681869 (w694745 x₁ hx₁)
  obtain ⟨f', w085801, hf₂⟩ := hx₂' (w694745 x₂ hx₂)
  have w728137 : ∀ x ∈ v460018 𝔩 τ, f x * f' x = 0 := by
    intro x hx
    rcases w079372 (hsub hx) with h | h
    · rw [h.2 f w834811, zero_mul]
    · rw [h.2 f' w085801, mul_zero]
  rcases w139760 hA2 w427030 w848249 w808654 hL hN f (hTY w834811) f' (w658307 w085801) w728137 with h | h
  · exact hf₁ (w878315 hA2 hL hws (hTY w834811) h x₁ hx₁)
  · exact hf₂ (w878315 hA2 hL hws (w658307 w085801) h x₂ hx₂)

private lemma w688066 (hA2 : v011509) (w281000 : w945029) (hL : w816164 g M 𝒯) {𝔩 : Lie g} {τ : w300491 g}
    (hN : w496948 𝔩 τ) (c₀ : w529675 g M) (j : Fin (w457948 𝔩 τ + 1) → w529675 g M) :
    ¬ F.w810372 (F.w255389 (w814753 M) c₀ (w059429 (w006465 g M) (v460018 𝔩 τ))) j := by
  intro hind
  have hA := hA2 g M 𝒯 hL
  have w365541 : ∀ i : w529675 g M, w429824 M 1 (fun x => w814753 M x i) := by
    intro i
    have h := hA.2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)
    simpa using h
  obtain ⟨-, hrel⟩ := w281000 g M 𝒯 hL 𝔩 τ hN (w529675 g M) (fun _ => 1) (fun i x => w814753 M x i) w365541
  let q : Fin (w457948 𝔩 τ + 1 + 1) → MvPolynomial (w529675 g M) ℂ := Fin.cons (X c₀) (fun i => X (j i))
  obtain ⟨R, w221876, hR⟩ := hrel q
  let C' : Set (Fin (w457948 𝔩 τ + 1 + 1) → ℂ) :=
    (fun x i => eval x (q i)) '' v439092 (fun _ : w529675 g M => 1) (fun i x => w814753 M x i) (v460018 𝔩 τ)
  have hq : ∀ (t : ℂ) (x : w529675 g M → ℂ) i, eval (t • x) (q i) = t * eval x (q i) := by
    intro t x i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
  have w239453 : ∀ y ∈ C', ∀ t : ℂ, t ≠ 0 → t • y ∈ C' := by
    rintro _ ⟨x, ⟨s, hs, x', hx', hx⟩, rfl⟩ t ht
    refine ⟨t • x, ⟨t * s, mul_ne_zero ht hs, x', hx', fun i => ?_⟩, ?_⟩
    · simp [hx i, mul_assoc]
    · funext i
      simp [hq]
  have w911481 : ∀ y ∈ C', eval y R = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (mem_vanishingIdeal_iff.1 hR) x hx
    rw [comp_aeval_apply] at h
    simpa using h
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k R ≠ 0 := by
    by_contra h
    push Not at h
    apply w221876
    rw [← sum_homogeneousComponent R]
    simp [h]
  obtain ⟨S, hS0, hS⟩ := w945431 (homogeneousComponent_isHomogeneous k R) hk
  apply hS0
  apply hind S
  rw [F.w255389, mem_vanishingIdeal_iff]
  rintro _ ⟨x, ⟨w538510, hx0⟩, rfl⟩
  rw [aeval_eq_eval, eval_rename, hS]
  apply w458412 C' w239453 w911481 k
  refine ⟨(w814753 M x c₀)⁻¹ • w814753 M x, ?_, ?_⟩
  · obtain ⟨γ, hγ, x', hx', rfl⟩ := w538510
    obtain ⟨s, hs, hs'⟩ := (hA.1 γ).1 hγ x' hx'.1
    refine ⟨(w814753 M (v089970 γ.1 x') c₀)⁻¹ * s, mul_ne_zero (inv_ne_zero hx0) hs, x', hx', fun i => ?_⟩
    simp [hs', mul_assoc]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [q, hx0]
    · simp [q, F.v343061, div_eq_inv_mul]

private lemma w995257 (hL2 : v972529) (hA2 : v011509) (w427030 : w800264) (w808654 : w879315) (w565520 : w325207)
    (hL : w816164 g M 𝒯) {𝔩 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ) :
    ∃ (c₀ : w529675 g M) (j : Fin (w457948 𝔩 τ) → w529675 g M),
      (∃ x ∈ w059429 (w006465 g M) (v460018 𝔩 τ), w814753 M x c₀ ≠ 0) ∧
        F.w810372 (F.w255389 (w814753 M) c₀ (w059429 (w006465 g M) (v460018 𝔩 τ))) j := by
  obtain ⟨D, Φ, hch⟩ := w427030 g 𝔩 τ hN
  obtain ⟨w938110, w556729⟩ := w808654 g M 𝒯 hL (v460018 𝔩 τ) τ (w457948 𝔩 τ) D Φ (fun x hx => hx.1) hch
  have hsub : v460018 𝔩 τ ⊆ w059429 (w006465 g M) (v460018 𝔩 τ) := w259323 hL2 (w006465 g M) (v460018 𝔩 τ)
  obtain ⟨r, hr, w288570⟩ := Metric.isOpen_iff.1 hch.op 0 hch.zero
  have htail : ∀ w ∈ Metric.ball (0 : Fin (w457948 𝔩 τ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply w288570
    rw [mem_ball_zero_iff] at hw ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      fun i => norm_le_pi_norm w i.succ) hw
  have hmem : ∀ w ∈ Metric.ball (0 : Fin (w457948 𝔩 τ + 1) → ℂ) r, Φ (Fin.tail w) ∈ v460018 𝔩 τ := fun w hw =>
    hch.w373349 ▸ Set.mem_image_of_mem Φ (htail w hw)
  have w868546 : ∀ i : w529675 g M, DifferentiableOn ℂ (fun v => w814753 M (Φ v) i) D := by
    intro i
    have h := ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)).w499379
    have h' : w131941 (fun τ' : w300491 g => w814753 M τ' i) := by simpa only [eval_X] using h
    exact w938110 _ h'
  have w542405 : Differentiable ℂ (fun w : Fin (w457948 𝔩 τ + 1) → ℂ => Fin.tail w) :=
    differentiable_pi.2 fun i => differentiable_apply i.succ
  have hdiff : DifferentiableOn ℂ
      (fun w : Fin (w457948 𝔩 τ + 1) → ℂ => (1 + w 0) • w814753 M (Φ (Fin.tail w))) (Metric.ball 0 r) := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine DifferentiableOn.mul ((differentiable_apply 0).const_add 1).differentiableOn ?_
    exact (w868546 i).comp w542405.differentiableOn htail
  obtain ⟨j, hj⟩ := w565520 (w457948 𝔩 τ + 1) (w529675 g M) _ r hr hdiff (w556729 1 one_ne_zero)
  refine ⟨j 0, fun i => j i.succ, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine X_ne_zero (R := ℂ) (0 : Fin (w457948 𝔩 τ + 1)) (hj _ fun w hw => ?_)
    simp only [eval_X, Pi.smul_apply, smul_eq_mul]
    rw [h _ (hsub (hmem w hw)), mul_zero]
  · intro R hR
    by_contra h0
    obtain ⟨H, w152520, hH⟩ := w729539 h0
    refine w152520 (hj H fun w hw => hH _ fun hz => ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    have hw0 : 1 + w 0 ≠ 0 := left_ne_zero_of_mul hz
    have hx0 : w814753 M (Φ (Fin.tail w)) (j 0) ≠ 0 := right_ne_zero_of_mul hz
    have w573381 := (MvPolynomial.mem_vanishingIdeal_iff.1 hR) _
      ⟨Φ (Fin.tail w), ⟨hsub (hmem w hw), hx0⟩, rfl⟩
    have hv' : eval (F.v343061 (w814753 M) (j 0) (Φ (Fin.tail w)) ∘ fun i => j i.succ) R = 0 := by
      rw [← eval_rename]
      exact w573381
    refine Eq.trans (congrArg (fun y => eval y R) (funext fun i => ?_)) hv'
    simp only [Function.comp_apply, F.v343061]
    exact mul_div_mul_left _ _ hw0

private lemma w359789 (hL2 : v972529) (w847376 : w973823) (hA2 : v011509) (w427030 : w800264) (w848249 : w029086) (w281000 : w945029)
    (w808654 : w879315) (w565520 : w325207) (w726046 : w731612) (w409611 : v824674) (hK1 : F.v575289) (hK2 : F.v952115) (w205450 : F.w738794)
    (hL : w816164 g M 𝒯) {𝔩 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ) :
    dim (w500648 M) (w059429 (w006465 g M) (v460018 𝔩 τ)) = w457948 𝔩 τ := by
  have hsub := w299470 hL2 w847376 hA2 w427030 w848249 w808654 w726046 hL hN
  have w117265 : F.w989219 (w499241 g) (F.w357546 (w814753 M)) (w059429 (w006465 g M) (v460018 𝔩 τ)) := hsub
  have w245098 := w409611 g M 𝒯 hL
  obtain ⟨c₀, j, hx, hind⟩ := w995257 hL2 hA2 w427030 w808654 w565520 hL hN
  have hdim := (w205450 (w300491 g) (w529675 g M) (w499241 g) (w814753 M) 𝒯 w245098).2 _ c₀ w117265 hx
  have hprime := (((hK2 (w300491 g) (w529675 g M) (w499241 g) (w814753 M) 𝒯 w245098).2 c₀).1 _ w117265 hx).1
  have hrank := (hK1 (w529675 g M) _ hprime).1
  change F.dim (w499241 g) (F.w357546 (w814753 M)) _ = _
  rw [hdim]
  refine le_antisymm ?_ ((hrank _).2 ⟨j, hind⟩)
  by_contra hlt
  obtain ⟨j', hj'⟩ := (hrank (w457948 𝔩 τ + 1)).1 (Nat.succ_le_of_lt (not_le.1 hlt))
  exact w688066 hA2 w281000 hL hN c₀ j' hj'

end w810138

theorem w810138.w231670.w448026 : w810138.v972529 → w810138.w973823 → w810138.v011509 → w810138.w800264 → w810138.w029086 → w810138.w945029 → w810138.w879315 → w810138.w325207 → w810138.w731612 → w810138.v824674 → w810138.F.v575289 → w810138.F.v952115 → w810138.F.w738794 → w810138.w773193 := by
  intro hL2 w847376 hA2 w427030 w848249 w281000 w808654 w565520 w726046 w409611 hK1 hK2 w205450 g M 𝒯 hL
  exact ⟨fun 𝔩 τ hN => ⟨w810138.w299470 hL2 w847376 hA2 w427030 w848249 w808654 w726046 hL hN,
      w810138.w359789 hL2 w847376 hA2 w427030 w848249 w281000 w808654 w565520 w726046 w409611 hK1 hK2 w205450 hL hN⟩,
    fun 𝔩 τ hN => w810138.w139760 hA2 w427030 w848249 w808654 hL hN⟩
