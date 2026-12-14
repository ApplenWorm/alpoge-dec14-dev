import P.M98525
import P.M51896

section

noncomputable section
namespace w439130.v262029.w988133.w233111
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.w450958 w439130.V.v817492 w439130.V.v621234
  w439130.V.w972680
open w439130.w966260.Core (v827334)
open Fintype (card)

namespace w271138

theorem w968632 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem w950333 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    w930919 c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [w930919, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [w021680]
  | add p q hp hq => simp [w930919, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [w930919, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, w968632]

theorem w306198 {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def w723519 {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem w695916 {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (w723519 Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [w723519, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, w306198 (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem w503688 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : v992012 g Q)
    (k : ℕ) :
    v992012 g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem w878686 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : v992012 g Q) :
    v992012 (3 * g + 1) (w723519 Q g) := by
  have h := w418337 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => w586498 (by omega)
      (w248387 (w266155 (w721313 none) (g - k))
          (w903527 (w503688 hQ k) some))
  rw [Finset.card_range] at h
  exact w586498 (by omega) h

theorem w385182 {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : w094771 (v064536 c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : w021680 (algebraMap F K ∘ c) t f = 0) : w021680 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      w021680 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (w021680 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [w021680, ψ]
      · cases i <;> simp [w021680, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have w428092 : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have w185056 : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) w428092
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) w185056
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem w251881 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = w930919 c x Θ p := by
  rw [← w950333, AlgEquiv.apply_symm_apply]

theorem w262210 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        w021680 c x p := by
  rw [aeval_rename, w968632]
  rfl

theorem w986268 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : w596923 N p) :
    v992012 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  w244046 (by rwa [AlgEquiv.apply_symm_apply])

theorem w008342 {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : w596923 g W) :
    w596923 (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact w231464 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact w248387 (hW.2 (k + 1)) (w191211
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem w799223 {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (w939007 : W.Monic) (hW : w930919 c x ϑ W = 0)
    (w159613 : v896987 c x ϑ W) : w930919 c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [w939007.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [w930919] at hW
  have := w159613 _ (Polynomial.degree_derivative_lt w939007.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      w939007.coeff_natDegree] at this
  simp [w021680] at this
  exact_mod_cast this

theorem w010388 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ w522146 a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem w625975 {G : ℕ → ℕ} (inverse : w481856 G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (w939007 : W.Monic)
    (hW : w596923 N W)
    (w074644 : w930919 c t ϑ W = 0) (w159613 : v896987 c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : v992012 N b₁) (h₂ : v992012 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), v992012 (G N) D ∧
      v992012 (2 * G N + 1 + N) P ∧ w021680 c t D ≠ 0 ∧
      w021680 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', w190203, w221290⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) w939007 hW
    (w670129 h₂) w074644 w159613 (by rwa [w950333])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      w248387 (w986268 hb') h₁, w190203, ?_⟩
  rw [map_mul, w251881, w221290, w950333, mul_assoc, hy]

def w657352 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem w093718 {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : w596923 g B) (hA : ∀ l, w596923 g (A l))
    (hBA : ∀ l, w930919 c t ϑ B * x l = w930919 c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ}
    (hQ : v992012 g Q) :
    v992012 (10 * (g + 1) ^ 2) (aeval (w657352 B A) (w723519 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (w657352 B A) (w723519 Q g)) =
        w930919 c t ϑ B ^ g * w021680 c x Q := by
  constructor
  · refine w586498 ?_ (w459499 (w878686 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact w586498 (by omega) (w986268 hB)
    · exact w586498 (by omega) (w248387 (w986268 hB) (w721313 _))
    · exact w586498 (by omega) (w986268 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (w657352 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (w930919 c t ϑ B) fun i =>
            w930919 c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact w251881 c t ϑ B
      · simp only [w657352, Option.elim_some, Sum.elim_inl, map_mul, w251881,
            aeval_X]
      · simp only [w657352, Option.elim_some, Sum.elim_inr, w251881, hBA]
    rw [this, w695916 hQ.1, w968632]

theorem w890033 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (w159130 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = w021680 c x p := by
  rw [aeval_rename, w968632]
  rfl

theorem w718854 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (w159130 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom
        (X (Sum.inr none))) =
      w930919 c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, w930919]
  congr 1
  · ext q
    · simp [w021680]
    · exact w890033 c x Θ v (X _)
  · simp [w159130]

theorem w281283 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (w159130 c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l =>
        Sum.inr (some (co l))) p) =
      w021680 c (v ∘ co) p := by
  rw [aeval_rename, w968632]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem w004609 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem w777549 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end w271138
open w271138 in
theorem w305522 : w238437 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      w939007 hind hx0
    hnd w074644 w159613 w252659 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := w021680 c' x θ with w370961
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, w532320, w275964, w053627⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := w799223 c' t ϑ w939007 w074644 w159613
  let N₁ := 10 * (g + 1) ^ 2
  let w046834 : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, v992012 N₁ b₁ ∧
      v992012 N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have w313712 : ∀ N, v992012 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using w191211 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, v992012 N₁ p → w046834 (ev p) := fun p hp => ⟨p, 1, hp, w313712 N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = w930919 c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (w251881 c' t ϑ B)
  have w480332 : v992012 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (w266155 (w986268 hB) g)
  have w724196 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, v992012 g Q → ∃ b, v992012 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * w021680 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := w093718 c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have w814361 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ w252659
  have w177384 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, v992012 g Q → w046834 (w021680 c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := w724196 Q hQ
    exact ⟨b, _, hb, w480332, w814361, hbe.symm⟩
  have hinv : ∀ y, w046834 y → y ≠ 0 → w046834 y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let w297251 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have w717004 : w021680 c' x w297251 = ∏ i, t i := by simp [w297251, w021680]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
      (fun f => w021680 c' x (num f) / w021680 c' x (den f)) ∪
    Finset.univ.image fun f => w021680 c' x (den f)) ∪
        {∏ i, t i, ϑ + k, (k : K), w930919 c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ w046834 y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (w986268 (hA l)),
        w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (w986268 hB), ?_, ?_⟩
      · exact (w251881 c' t ϑ B).trans_ne w252659
      · exact (congrArg (· * x l) (w251881 c' t ϑ B)).trans
          ((hBA l).trans (w251881 c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, w143865, w579870⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := w724196 _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := w724196 _ hd
      refine ⟨div_ne_zero w143865 w579870, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero w814361 w579870, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, w177384 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← w717004]
      exact w177384 w297251 (w586498 (by simp; omega)
          (w524220 Finset.univ _ fun i _ => w721313 _))
    · refine ⟨w275964, ?_⟩
      have := hconst (X none + C k) (w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (w996726 (w721313 none) (w191211 (by simpa using w053627))))
      simpa [ev] using this
    · refine ⟨w532320, ?_⟩
      have := hconst (C k) (w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (w191211 (g := 1) (by simpa using w053627)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (w986268 (w008342 hW)))
      rwa [w251881] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ w046834 y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have w070059 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have w882551 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have w556780 : w596923 N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      v992012 N₂ D ∧ v992012 N₂ P ∧ w021680 c' t D ≠ 0 ∧ w021680 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, w758293⟩ := w625975 inverse c' t ϑ w939007 w556780 w074644 w159613 h₁
        h₂ h0 hy
    exact ⟨D, P, w586498 (by omega) hD, hP, hD0, w758293⟩
  choose D P hD hP hD0 w758293 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have w487927 : w021680 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {w021680 c' t dl, (w021680 c' t dl)⁻¹}
  have w103686 : ∀ y ∈ F, y ∈ F₀ ∨ y = w021680 c' t dl ∨ y = (w021680 c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have w584841 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases w103686 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact w487927
    · exact inv_ne_zero w487927
  have w515877 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases w103686 y hy with h | rfl | rfl
    · exact w584841 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := w021680 c' t dl) (b := (w021680 c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have w298783 : ∀ f : {y // y ∈ F}, ∃ p, v992012 N₃ p ∧ w021680 c' t dl * f.1 = ev p := by
    intro f
    rcases w103686 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), w586498 ?_
        (w248387 (hP _) (w903527 (w524220 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← w758293, w262210, map_prod, map_prod,
            ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), w586498 ?_ (w903527 (w248387
        (w524220 Finset.univ _ fun f' _ => hD f')
            (w524220 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [w262210, h, map_mul]
    · refine ⟨1, w313712 N₃, ?_⟩
      rw [h, mul_inv_cancel₀ w487927, map_one]
  choose w222528 w611155 w298783 using w298783
  have w899680 : ∀ y ∈ F₁, y ∈ F := fun y hy => w584841 _ (w070059 _ hy)
  have w029748 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => w515877 _ (w899680 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, w899680 _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨w021680 c' x (num f) / w021680 c' x (den f), w899680 _ (by simp [F₁])⟩
  let w246035 : Ψ → Φ := fun f => ⟨(w021680 c' x (den f))⁻¹, w029748 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, w899680 _ (by simp [F₁])⟩
  let w537118 : Φ := ⟨ϑ + k, w899680 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, w899680 _ (by simp [F₁])⟩
  let w582664 : Φ := ⟨(w021680 c' t dl)⁻¹, by simp [F]⟩
  let w302158 : Φ := ⟨(w930919 c' t ϑ (Polynomial.derivative W))⁻¹, w029748 (by simp [F₁])⟩
  let 𝓜 : v827334 γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (w222528 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, w515877 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      w353116 := fun _ => pt
      monic := ⟨w939007, fun _ => Polynomial.monic_one⟩
      w768924 := fun _ => Nat.zero_le _
      w947049 := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, w021680 c' t 𝓜.dl * f.1 = w930919 c' t ϑ (𝓜.el f) := fun f =>
    (w298783 f).trans (w950333 c' t ϑ (w222528 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      w094771 (v064536 c) c'' → IsUnit (w021680 c'' T 𝓜.dl) → w930919 c'' T Θ 𝓜.W = 0 →
      (∀ f, w021680 c'' T 𝓜.dl * v' f = w930919 c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (w159130 c' t ϑ Subtype.val) H = 0 →
        aeval (w159130 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ w573381 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' w939007 w159613 w074644 hgen
      (fun f hf => w385182 c t hind c'' T hc hf) hu hΘ w573381 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let w689164 : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have w721131 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      w094771 (v064536 c) c'' → IsUnit (w021680 c'' T 𝓜.dl) → w930919 c'' T Θ 𝓜.W = 0 →
      (∀ f, w021680 c'' T 𝓜.dl * v' f = w930919 c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ w573381 i
    have h := spec S c'' T Θ v' hc hu hΘ w573381
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [w159130, co, t])
    simpa [w159130, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      w094771 (v064536 c) c'' → IsUnit (w021680 c'' T 𝓜.dl) → w930919 c'' T Θ 𝓜.W = 0 →
      (∀ f, w021680 c'' T 𝓜.dl * v' f = w930919 c'' T Θ (𝓜.el f)) →
      v' w302158 * w930919 c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ w573381
    have h := spec S c'' T Θ v' hc hu hΘ w573381 (X (Sum.inr (some w302158)) * w689164 - 1) (by
      rw [map_sub, map_mul, map_one, w718854, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, w718854, aeval_X, sub_eq_zero] at h
  have w765667 : w072041 𝓜 (v064536 c) := by
    intro S _ c'' T Θ v' hc hu hΘ w573381
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ w573381), fun f => ?_,
      w721131 S c'' T Θ v' hc hu hΘ w573381, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ w573381
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [w159130, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [w159130, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ w573381 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [w159130, pt])
      simpa [w159130, sub_eq_zero] using h
  have complete : w233324 𝓜 (v064536 c) := by
    refine ⟨w537118, sa', w582664, w302158, fun S _ c'' T Θ v' hc hu hΘ w573381 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ w573381⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ w573381
          (X (Sum.inr (some w537118)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [w159130, w537118, sa'])
      simpa [w159130, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ w573381 (X (Sum.inr (some w582664)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, w890033, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ w487927))
      rwa [map_sub, map_mul, map_one, w890033, aeval_X, sub_eq_zero] at h
  have w451795 := w010388 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := w451795 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (w451795 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have w341115 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have w745081 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (w004609 g) ((w451795 g).trans (h12.trans (h23.trans w341115)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := w777549 _
    exact e1.trans (e2.trans ((w451795 _).trans w341115))
  have bounded : w674945 (G^[4] g) 𝓜 := by
    refine ⟨?_, w586498 ((?_ : _ ≤ N₃).trans hN₃) (w524220 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => w586498 (by omega) (hW.2 j)⟩,
      fun f => w670129 (w586498 hN₃ (w611155 f)), fun _ => w231464 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨w765667, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 w487927, w074644, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, w573381⟩
  refine ⟨funext (w721131 S c'' T Θ v' hc hu hΘ w573381), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ w573381 (X (Sum.inr (some (w246035 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, w281283, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, w281283, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ w573381
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, w281283, w281283, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, w281283, w281283, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ w573381 (rename ρ h)
        (by rw [w281283]; exact hh)
    rwa [w281283] at h'

end w439130.v262029.w988133.w233111
