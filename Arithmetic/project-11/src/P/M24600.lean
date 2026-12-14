import P.M68366
import P.M66836

section

noncomputable section
namespace w403962.w820376.w233111
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w057328
open Fintype (card)

namespace w271138

theorem w968632 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    w002467 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem w950333 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    w678977 c x Θ (optionEquivLeft ℤ _ R) = aeval
        (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [w678977, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C,
        algebraMap_int_eq]
    simp [w002467]
  | add p q hp hq => simp [w678977, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [w678977, map_mul, Polynomial.eval₂_mul] at *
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
  have h := w408800.v483322.w450958.w418337 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => w408800.v483322.w450958.w586498 (by omega)
      (w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w266155
          (w408800.v483322.w450958.w721313 none) (g - k))
          (w408800.v483322.w450958.w903527 (w503688 hQ k) some))
  rw [Finset.card_range] at h
  exact w408800.v483322.w450958.w586498 (by omega) h

theorem w385182 {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : w215010 (w403962.w972680.v064536 c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : w002467 (algebraMap F K ∘ c) t f = 0) : w002467 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      w002467 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (w002467 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [w002467, ψ]
      · cases i <;> simp [w002467, ψ]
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
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) =
        w678977 c x Θ p := by
  rw [← w950333, AlgEquiv.apply_symm_apply]

theorem w262210 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        w002467 c x p := by
  rw [aeval_rename, w968632]
  rfl

theorem w986268 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : w596923 N p) :
    v992012 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  w408800.v483322.w450958.w244046 (by rwa [AlgEquiv.apply_symm_apply])

theorem w008342 {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : w596923 g W) :
    w596923 (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact w408800.v483322.w450958.w231464 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact w408800.v483322.w450958.w248387 (hW.2 (k + 1))
      (w408800.v483322.w450958.w191211
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem w799223 {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (w939007 : W.Monic) (hW : w678977 c x ϑ W = 0)
    (w159613 : w403962.w972680.v896987 c x ϑ W) : w678977 c x ϑ (Polynomial.derivative W) ≠
        0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [w939007.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [w678977] at hW
  have := w159613 _ (Polynomial.degree_derivative_lt w939007.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      w939007.coeff_natDegree] at this
  simp [w002467] at this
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
    (w074644 : w678977 c t ϑ W = 0) (w159613 : w403962.w972680.v896987 c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : v992012 N b₁) (h₂ : v992012 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), v992012 (G N) D ∧
      v992012 (2 * G N + 1 + N) P ∧ w002467 c t D ≠ 0 ∧
      w002467 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', w190203, w221290⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) w939007 hW
    (w408800.v483322.w450958.w670129 h₂) w074644 w159613
        (by rwa [w950333])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      w408800.v483322.w450958.w248387 (w986268 hb') h₁, w190203, ?_⟩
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
    (hBA : ∀ l, w678977 c t ϑ B * x l = w678977 c t ϑ (A l)) {Q : MvPolynomial
        (γ ⊕ ι) ℤ}
    (hQ : v992012 g Q) :
    v992012 (10 * (g + 1) ^ 2) (aeval (w657352 B A) (w723519 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (w657352 B A) (w723519 Q g)) =
        w678977 c t ϑ B ^ g * w002467 c x Q := by
  constructor
  · refine w408800.v483322.w450958.w586498 ?_
      (w408800.v483322.w450958.w459499 (w878686 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact w408800.v483322.w450958.w586498 (by omega) (w986268 hB)
    · exact w408800.v483322.w450958.w586498
        (by omega) (w408800.v483322.w450958.w248387 (w986268 hB)
            (w408800.v483322.w450958.w721313 _))
    · exact w408800.v483322.w450958.w586498
        (by omega) (w986268 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (w657352 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (w678977 c t ϑ B) fun i =>
            w678977 c t ϑ B * Sum.elim c x i := by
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
    aeval (w403962.w972680.w159130 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) =
        w002467 c x p := by
  rw [aeval_rename, w968632]
  rfl

theorem w718854 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (w403962.w972680.w159130 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option
        Φ)).toRingHom
      (X (Sum.inr none))) = w678977 c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, w678977]
  congr 1
  · ext q
    · simp [w002467]
    · exact w890033 c x Θ v (X _)
  · simp [w403962.w972680.w159130]

theorem w281283 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (w403962.w972680.w159130 c x Θ v) (rename (Sum.elim
        (fun j => Sum.inl (Sum.inl j)) fun l =>
      Sum.inr (some (co l))) p) = w002467 c (v ∘ co) p := by
  rw [aeval_rename, w968632]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem w004609 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem w777549 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end w271138
end w403962.w820376.w233111
