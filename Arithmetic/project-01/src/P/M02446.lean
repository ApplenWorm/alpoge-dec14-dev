import P.M03113
import P.M06258
import P.M54182

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492
open w439130.w642147.w451509.w930078 (split w198968 w386575 w889084)
open Fintype (card)

namespace w681319

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w231464 {σ : Type} (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

private theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.2.1 i

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem w996726 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P + Q) :=
  (w951798 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → τ) :
    v992012 g (rename f P) :=
  (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w418337 {σ ι : Type} {g : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, v992012 g (f i)) : v992012 (g + t.card) (∑ i ∈ t, f i) :=
  ((w951798 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem w522420 {σ : Type} {D : ℕ} (α : σ →₀ ℕ) (h : (α.sum fun _ e => e) ≤ D) :
    v992012 D (monomial α (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial α one_ne_zero).le.trans h, ?_⟩
  simp [support_monomial, Nat.one_le_two_pow]

private theorem w414804 {σ : Type} (α : σ →₀ ℕ) (i : σ) : α i ≤ α.sum fun _ e => e := by
  classical
  by_cases hi : α i = 0
  · rw [hi]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)

private theorem w563236 {σ : Type} (n : ℕ) (μ : σ →₀ ℕ) :
    ((Finsupp.optionElim n μ).sum fun _ e => e) = n + μ.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

private theorem w797177 {R : Type} [CommSemiring R] {s D : ℕ} (p : MvPolynomial (Fin s) R)
    (h : ∀ α ∈ p.support, (α.sum fun _ e => e) ≤ D) : p.support.card ≤ (D + 1) ^ s := by
  classical
  have hlt : ∀ α ∈ p.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le ((w414804 α i).trans (h α hα))
  calc p.support.card ≤ (Finset.univ : Finset (Fin s → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => (⟨α i % (D + 1), Nat.mod_lt _ (Nat.succ_pos D)⟩ : Fin (D + 1)))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ hαβ => Finsupp.ext fun i => ?_
        have := congrArg (fun f : Fin s → Fin (D + 1) => (f i : ℕ)) hαβ
        simp only at this
        rwa [Nat.mod_eq_of_lt (hlt α hα i), Nat.mod_eq_of_lt (hlt β hβ i)] at this
    _ = (D + 1) ^ s := by simp

variable {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}

def spec {ε : Type} (e : ε → F) : MvPolynomial (ε ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  (map (aeval e).toRingHom).comp ((sumAlgEquiv ℤ (Fin s) ε).toRingHom.comp (rename Sum.swap).toRingHom)

theorem w461568 {ε : Type} (e : ε → F) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    spec e q = map (aeval e).toRingHom (split q) := rfl

theorem w812804 {ε : Type} (e : ε → F) (v : ε) : spec (s := s) e (X (.inl v)) = C (e v) := by
  simp [spec]

theorem w026900 {ε : Type} (e : ε → F) (i : Fin s) : spec e (X (.inr i)) = X i := by
  simp [spec]

theorem w993745 {ε : Type} (e : ε → F) (T : Fin s → K) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    w021680 (algebraMap F K ∘ e) T q = aeval T (spec e q) := by
  have h : w021680 (algebraMap F K ∘ e) T = (aeval T).toRingHom.comp (spec e) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun v => ?_
    cases v with
    | inl v => simp [w021680, w812804]
    | inr i => simp [w021680, w026900]
  rw [h]
  rfl

theorem w824442 {ε : Type} (e : ε → F) (T : Fin s → K) (Θ : K)
    (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) :
    w930919 (algebraMap F K ∘ e) T Θ w = (w.map (spec e)).eval₂ (aeval T).toRingHom Θ := by
  rw [w930919, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun q => w993745 e T q

theorem v633926 {T : Fin s → K} (hT : AlgebraicIndependent F T) {Θ : K}
    {P : Polynomial (MvPolynomial (Fin s) F)} (hP : P.Monic) (w812891 : P.eval₂ (aeval T).toRingHom Θ = 0) :
    ∃ W₀ : Polynomial (MvPolynomial (Fin s) F), W₀.Monic ∧ W₀ ∣ P ∧ W₀.eval₂ (aeval T).toRingHom Θ = 0 ∧
      ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
        q = 0 := by
  let _ : Algebra (MvPolynomial (Fin s) F) K := (aeval T).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) F) K) := hT
  have : FaithfulSMul (MvPolynomial (Fin s) F) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hint : IsIntegral (MvPolynomial (Fin s) F) Θ := ⟨P, hP, w812891⟩
  refine ⟨minpoly _ Θ, minpoly.monic hint, minpoly.isIntegrallyClosed_dvd hint w812891, minpoly.aeval _ Θ,
    fun q hq hlt => ?_⟩
  by_contra h0
  exact absurd (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero h0 hq) (not_le.2 hlt)

theorem w356973 {T : Fin s → K} {Θ : K} {W₀ : Polynomial (MvPolynomial (Fin s) F)}
    (w159613 : ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
      q = 0)
    {ε : Type} (e : ε → F) (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) (hw : w.degree < W₀.degree)
    (w672474 : w930919 (algebraMap F K ∘ e) T Θ w = 0) (k : ℕ) : w021680 (algebraMap F K ∘ e) T (w.coeff k) = 0 := by
  have h0 := w159613 _ (by rwa [← w824442]) (Polynomial.degree_map_le.trans_lt hw)
  rw [w993745, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero, map_zero]

abbrev v185394 (W₀ : Polynomial (MvPolynomial (Fin s) F)) : Type := Σ k : Fin W₀.natDegree, (W₀.coeff k).support

def v157218 (W₀ : Polynomial (MvPolynomial (Fin s) F)) : v185394 W₀ → F := fun p => (W₀.coeff p.1).coeff p.2

def w234307 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    MvPolynomial ((γ ⊕ v185394 W₀) ⊕ Fin s) ℤ :=
  ∑ α ∈ (W₀.coeff k).support.attach, X (.inl (.inr ⟨k, α⟩)) * rename Sum.inr (monomial α.1 1)

def lift {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) :
    Polynomial (MvPolynomial ((γ ⊕ v185394 W₀) ⊕ Fin s) ℤ) :=
  Polynomial.X ^ W₀.natDegree + ∑ k : Fin W₀.natDegree, Polynomial.C (w234307 W₀ k) * Polynomial.X ^ (k : ℕ)

theorem w323699 {γ : Type} (c : γ → F) (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    spec (Sum.elim c (v157218 W₀)) (w234307 (γ := γ) W₀ k) = W₀.coeff k := by
  have hr : (spec (Sum.elim c (v157218 W₀))).comp
      (rename (R := ℤ) (Sum.inr : Fin s → (γ ⊕ v185394 W₀) ⊕ Fin s)).toRingHom = map (Int.castRingHom F) :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp [w026900]
  have hr' : ∀ p, spec (Sum.elim c (v157218 W₀)) (rename (Sum.inr : Fin s → (γ ⊕ v185394 W₀) ⊕ Fin s) p) =
      map (Int.castRingHom F) p := fun p => by rw [← hr]; rfl
  simp only [w234307, map_sum, map_mul, w812804, hr', map_monomial, Sum.elim_inr, v157218, C_mul_monomial,
    map_one, mul_one]
  conv_rhs => rw [← support_sum_monomial_coeff (W₀.coeff k)]
  exact Finset.sum_attach _ (fun α => monomial α ((W₀.coeff k).coeff α))

theorem w485016 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) : (lift (γ := γ) W₀).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem w509654 {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (w783065 : W₀.Monic) :
    (lift (γ := γ) W₀).map (spec (Sum.elim c (v157218 W₀))) = W₀ := by
  simp only [lift, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, w323699]
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (W₀.coeff i) * Polynomial.X ^ i)]
  exact w783065.as_sum.symm

theorem w657221 {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (w783065 : W₀.Monic) :
    (lift (γ := γ) W₀).degree = W₀.degree := by
  conv_rhs => rw [← w509654 c w783065]
  exact ((w485016 W₀).degree_map _).symm

theorem w847785 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) {D N : ℕ}
    (hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ D) (hN : ∀ k, (W₀.coeff k).support.card ≤ N)
    (j : ℕ) : v992012 (1 + D + N + W₀.natDegree + 1) ((lift (γ := γ) W₀).coeff j) := by
  have w800715 : ∀ k, v992012 (1 + D + N) (w234307 (γ := γ) W₀ k) := by
    intro k
    refine w586498 (by have := hN k; simp only [Finset.card_attach]; omega)
      (w418337 _ _ fun α _ => w248387 (w721313 _) (w903527 (w522420 α.1 (hD k α.1 α.2)) _))
  simp only [lift, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  refine w996726 (w586498 le_rfl ?_) ?_
  · split_ifs
    · exact w002415 _
    · exact w231464 _
  · simpa using w418337 (g := 1 + D + N) Finset.univ
      (fun k : Fin W₀.natDegree => if j = (k : ℕ) then w234307 (γ := γ) W₀ k else 0) fun k _ => by
        split_ifs
        · exact w800715 k
        · exact w231464 _

theorem w144276 {R : Type} [CommSemiring R] (V : Polynomial (MvPolynomial (Fin s) R)) {D₁ D₂ : ℕ}
    (h1 : V.natDegree ≤ D₁) (h2 : ∀ j, (V.coeff j).totalDegree ≤ D₂) :
    ((optionEquivLeft R (Fin s)).symm V).totalDegree ≤ D₁ + D₂ := by
  refine Finset.sup_le fun β hβ => ?_
  rw [← Finsupp.optionElim_some β] at hβ ⊢
  rw [← mem_support_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply] at hβ
  rw [w563236]
  have hn : V.coeff (β none) ≠ 0 := fun h0 => by simp [h0] at hβ
  exact Nat.add_le_add ((Polynomial.le_natDegree_of_ne_zero hn).trans h1) ((le_totalDegree hβ).trans (h2 _))

theorem w230874 {σ : Type} {p q : MvPolynomial σ F} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨r, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

private theorem w778085 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : (b + 2) ^ 3 ≤ G b :=
  calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private theorem v708517 {a g s m : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (hs : s ≤ a) (hm : m ≤ g) :
    m * (2 * g + 1) ^ s ≤ G g ∧ 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ G g := by
  obtain ⟨X, w836095⟩ : ∃ X, X = a + g + 2 := ⟨_, rfl⟩
  have hX : 2 ≤ X := by omega
  have w711106 : g + 2 ≤ X := by omega
  have h1 : 2 * g + 1 ≤ X ^ 2 := by
    have := Nat.mul_le_mul w711106 w711106
    rw [sq]; nlinarith
  have hY : (2 * g + 1) ^ s ≤ X ^ (2 * a) :=
    calc (2 * g + 1) ^ s ≤ (X ^ 2) ^ s := Nat.pow_le_pow_left h1 _
      _ = X ^ (2 * s) := by rw [← pow_mul]
      _ ≤ X ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have w722820 : 0 < X ^ (2 * a) := Nat.pow_pos (by omega)
  have ha : 2 * a + 3 ≤ (a + 10) ^ 2 := by
    have := Nat.mul_le_mul_left (a + 10) (show 2 ≤ a + 10 by omega)
    rw [sq]; linarith
  have w350180 : X ^ (2 * a + 3) ≤ G g := by
    refine le_trans (Nat.pow_le_pow_right (by omega) ha) ?_
    rw [w836095]; exact hG.2 g
  have w462571 : X ^ (2 * a + 3) = X ^ 3 * X ^ (2 * a) := by rw [pow_add, mul_comm]
  have h4 : 4 * X ≤ X ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right X (Nat.pow_le_pow_left hX 2)
  constructor
  · calc m * (2 * g + 1) ^ s ≤ X * X ^ (2 * a) := Nat.mul_le_mul (by omega) hY
      _ ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ (2 * a + 3) := w462571.symm
      _ ≤ G g := w350180
  · have e1 : 3 * X ≤ 3 * X * X ^ (2 * a) := Nat.le_mul_of_pos_right _ w722820
    have e2 : X ^ (2 * a) ≤ X * X ^ (2 * a) := Nat.le_mul_of_pos_left _ (by omega)
    have w694113 : 4 * X * X ^ (2 * a) ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ h4
    calc 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ 3 * X + X ^ (2 * a) := by omega
      _ ≤ 4 * X * X ^ (2 * a) := by rw [show 4 * X * X ^ (2 * a) = 3 * X * X ^ (2 * a) + X * X ^ (2 * a) by ring]; omega
      _ ≤ X ^ 3 * X ^ (2 * a) := w694113
      _ = X ^ (2 * a + 3) := w462571.symm
      _ ≤ G g := w350180

private theorem v050269 {a g : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) {H : ℝ} (hH : 1 ≤ H) :
    (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ (G^[3] g : ℕ) * H := by
  have w745081 : ∀ b, 4 * (b + 2) ≤ G b := fun b => by
    refine le_trans ?_ (w778085 hG b)
    rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ b + 2 by omega) 2)
  have h2g : 2 * g ≤ G g := le_trans (show 2 * g ≤ 4 * (g + 2) by omega) (w745081 g)
  have hB : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgA : g + 2 ≤ G g := le_trans (show g + 2 ≤ 4 * (g + 2) by omega) (w745081 g)
  have hAC : G g ≤ G (G g) := le_trans (show G g ≤ 4 * (G g + 2) by omega) (w745081 (G g))
  have hCE : G (G g) ^ 3 ≤ G (G (G g)) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (w778085 hG (G (G g)))
  have w083233 : G (2 * g) * (G g * G g) ≤ G^[3] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc G (2 * g) * (G g * G g) ≤ G (G g) * (G (G g) * G (G g)) := Nat.mul_le_mul hB (Nat.mul_le_mul hAC hAC)
      _ = G (G g) ^ 3 := by ring
      _ ≤ _ := hCE
  have w555264 : (G (2 * g) : ℝ) * ((G g : ℝ) * G g) ≤ (G^[3] g : ℕ) := by exact_mod_cast w083233
  have w800101 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hgA
  have hB0 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have w671926 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have e1 : (G g : ℝ) * (g + 2) ≤ G g * G g := mul_le_mul_of_nonneg_left w800101 w671926
  have e2 : (G g : ℝ) * (g + 2) * H ≤ G g * G g * H := mul_le_mul_of_nonneg_right e1 (by linarith)
  have w694113 : (G g : ℝ) * 1 ≤ G g * H := mul_le_mul_of_nonneg_left hH w671926
  have hinner : 1 + (G g : ℝ) * (1 + g * H) ≤ (G g * G g) * H := by nlinarith
  calc (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ G (2 * g) * ((G g * G g) * H) :=
        mul_le_mul_of_nonneg_left hinner hB0
    _ = (G (2 * g) * (G g * G g)) * H := by ring
    _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right w555264 (by linarith)

end w681319

open w681319 in
theorem w324827 : w773706 := by
  intro a G hG hQ hF F K γ _ _ _ _ _ s g c T Θ W H hs hγ w939007 hB hH hc hT w432456 _
  classical
  set P₀ := W.map (spec c) with hP₀
  have w595453 : P₀.Monic := w939007.map _
  have w786504 : P₀.eval₂ (aeval T).toRingHom Θ = 0 := by rw [← w824442]; exact w432456
  obtain ⟨W₀, w220435, hdvd, w221446, w159613⟩ := v633926 hT w595453 w786504
  have w213453 : P₀.natDegree ≤ g := Polynomial.natDegree_map_le.trans hB.1
  have hm : W₀.natDegree ≤ g := (Polynomial.natDegree_le_of_dvd hdvd w595453.ne_zero).trans w213453
  set P := (optionEquivLeft F (Fin s)).symm P₀ with hP
  set V := (optionEquivLeft F (Fin s)).symm W₀ with hV
  have hP0 : P ≠ 0 := by
    intro h0
    exact w595453.ne_zero ((optionEquivLeft F (Fin s)).symm.injective (h0.trans (map_zero _).symm))
  have w685455 : V ∣ P := map_dvd _ hdvd
  have hPdeg : P.totalDegree ≤ 2 * g := by
    refine (w144276 P₀ w213453 (D₂ := g) fun j => ?_).trans (by omega)
    rw [hP₀, Polynomial.coeff_map, w461568]
    exact (w889084 _ _).trans ((w386575 _).trans (hB.2 j).1)
  have w501351 : ∀ k α, V.coeff (Finsupp.optionElim k α) = (W₀.coeff k).coeff α := by
    intro k α
    rw [← optionEquivLeft_coeff_coeff, hV, AlgEquiv.apply_symm_apply]
  have hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ 2 * g := by
    intro k α hα
    have hα' : Finsupp.optionElim k α ∈ V.support := by
      rw [mem_support_iff, w501351]; exact mem_support_iff.1 hα
    have := (le_totalDegree hα').trans ((w230874 w685455 hP0).trans hPdeg)
    rw [w563236] at this
    omega
  have hN : ∀ k, (W₀.coeff k).support.card ≤ (2 * g + 1) ^ s := fun k => w797177 _ (hD k)
  obtain ⟨w725415, hsize⟩ := v708517 hG hs hm
  have w687996 : ∑ l, ht (c l) ≤ g * H := by
    calc ∑ l, ht (c l) ≤ (Finset.univ : Finset γ).card • H := Finset.sum_le_card_nsmul _ _ _ fun l _ => hc l
      _ = card γ * H := by rw [nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have w840623 : ∀ β, ht (P.coeff β) ≤ G g * (1 + g * H) := by
    intro β
    rw [← Finsupp.optionElim_some β, ← optionEquivLeft_coeff_coeff, hP, AlgEquiv.apply_symm_apply, hP₀,
      Polynomial.coeff_map, w461568, coeff_map]
    refine (hQ g F γ c _ ⟨(split (W.coeff (β none))).coeff β.some, 1, w198968 (hB.2 _) _,
      w002415 g, by simp, by simp⟩).trans ?_
    have w736210 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    gcongr
  have w266820 := hF (2 * g) F (Option (Fin s)) P V (G g * (1 + g * H)) (by simp; omega) hP0 hPdeg w840623 w685455
    ⟨Finsupp.optionElim W₀.natDegree 0, by rw [w501351, w220435.coeff_natDegree]; simp⟩
  refine ⟨v185394 W₀, inferInstance, v157218 W₀, lift W₀, w485016 W₀, ?_, ⟨?_, fun j => ?_⟩, fun p => ?_, ?_,
    fun w hw w672474 k => ?_, fun δ' d' w hw w672474 k => ?_⟩
  · calc card (v185394 W₀) = ∑ k : Fin W₀.natDegree, (W₀.coeff k).support.card := by
          simp [Fintype.card_sigma]
      _ ≤ ∑ _k : Fin W₀.natDegree, (2 * g + 1) ^ s := Finset.sum_le_sum fun k _ => hN k
      _ = W₀.natDegree * (2 * g + 1) ^ s := by simp
      _ ≤ G g := w725415
  · rw [Polynomial.natDegree_eq_of_degree_eq (w657221 c w220435)]
    omega
  · exact w586498 (by omega) (w847785 W₀ hD hN j)
  · rw [v157218, ← w501351]
    exact (w266820 _).trans (v050269 hG hH)
  · rw [w824442, w509654 c w220435]; exact w221446
  · exact w356973 w159613 _ w (hw.trans_eq (w657221 c w220435)) w672474 k
  · refine w356973 w159613 _ w (hw.trans_eq ?_) w672474 k
    rw [(w485016 W₀).degree_map, w657221 c w220435]

end w439130.v262029.v819083.w964330
