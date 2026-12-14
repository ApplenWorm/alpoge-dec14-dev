import P.M10652
import P.M21585
import P.M23272

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.w966260.Core (w647678)
open w439130.V.v748001 (w714333 w130144)

namespace w424896

def w257175 (p m : ℕ) {ι S : Type} [CommRing S] (r : S) : v129527 S fun _ : Option ι => m + 1 :=
  C r * w195232 m none ^ p ^ m

lemma w316277 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    ((δ : v129527 S fun _ : Option ι => m + 1) * C a * w195232 m none) ^ p ^ m =
      w257175 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  have w527694 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have w697374 : ((δ : v129527 S fun _ : Option ι => m + 1)) ^ p ^ m = δ := by
    rcases hδ with h | h <;> simp [h, zero_pow w527694]
  rw [mul_pow, mul_pow, w697374, w257175, map_mul, map_pow, map_natCast]

lemma w250077 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    (1 + (δ : v129527 S fun _ : Option ι => m + 1) * C a * w195232 m none) ^ p ^ m =
      1 + w257175 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  rw [add_pow_char_pow, one_pow, w316277 hδ]

lemma w856016 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) (n : ℕ) :
    (∑ i ∈ Finset.range n, (-((δ : v129527 S fun _ : Option ι => m + 1) * C a * w195232 m
        none)) ^ i) ^ p ^ m =
      ∑ i ∈ Finset.range n, (-w257175 p m (ι := ι) ((δ : S) * a ^ p ^ m)) ^ i := by
  rw [← iterateFrobenius_def (R := v129527 S fun _ : Option ι => m + 1) (p := p) (n := m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, iterateFrobenius_def, w316277 hδ]

lemma w711032 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (u u₁ : WittVector p S) (hu : u * u₁ = 1) (N : ℕ) :
    (w642945 p m ι u δ).coeff 0 ^ (N * p ^ m) = C (u.coeff 0 ^ (N * p ^ m)) *
      (1 + w257175 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ N := by
  have w109153 : u.coeff 0 * u₁.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have h0 : (w642945 p m ι u δ).coeff 0 = C (u.coeff 0) *
      (1 + (δ : v129527 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * w195232 m none) := by
    rw [← WittVector.constantCoeff_apply]
    simp only [w642945, map_add, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.map_coeff, w390454]
    have : C (u.coeff 0) * C (u₁.coeff 0) = (1 : v129527 S fun _ : Option ι => m + 1) := by
      rw [← map_mul, w109153, map_one]
    linear_combination (-(δ : v129527 S fun _ : Option ι => m + 1) * w195232 m none) * this
  rw [h0, mul_pow, map_pow]
  congr 1
  rw [mul_comm N, pow_mul, w250077 hδ]

lemma w337621 {p : ℕ} [Fact p.Prime] {m δ n : ℕ} {ι S : Type} [CommRing S]
    (x : w300491 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (l : ι) :
    (w811749 p m x u₁ e δ n l).coeff 0 = C ((x l).coeff 0) *
      ((1 + (δ : v129527 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * w195232 m none) ^ (e l).toNat *
        (∑ i ∈ Finset.range n, (-((δ : v129527 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) *
          w195232 m none)) ^ i) ^ (-e l).toNat) * (1 + w195232 m (some l)) := by
  rw [← WittVector.constantCoeff_apply]
  simp only [w811749, w700826, map_mul, map_add, map_pow, map_sum, map_neg, map_one,
    map_natCast, WittVector.constantCoeff_apply, WittVector.map_coeff, w390454]

lemma w660474 {p : ℕ} [Fact p.Prime] {m δ n D : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    [Fintype ι] (hδ : δ = 0 ∨ δ = 1) (x : w300491 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) :
    (∏ l, (w811749 p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) =
      C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
        (1 + w257175 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ (D * ∑ l, (e l).toNat) *
        (∑ i ∈ Finset.range n, (-w257175 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ i) ^
          (D * ∑ l, (-e l).toNat) * ∏ l, (1 + w195232 m (some l)) ^ (D * p ^ m) := by
  simp only [w337621, ← Finset.prod_pow]
  rw [← w250077 hδ, ← w856016 hδ]
  simp only [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, map_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mul_pow, ← pow_mul]
  ring

theorem w397113 (hSub : v697191) {p : ℕ} [Fact p.Prime] {m Γ θ D N ε δ : ℕ}
    {K S ι : Type} [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype ι] (hΓ : 2 * m + 2 ≤ Γ)
    (Q : w007973 K (m + 1) ι) (e : ι → ℤ) (R : v129527 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : w300491 p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, w647678 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : w300491 p ι S) (u u₁ : WittVector p S) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0)
    (hδ : δ = 0 ∨ δ = 1) :
    Ideal.Quotient.mk (w206551 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (u.coeff 0 ^ (N * p ^ m)) *
          Polynomial.eval₂ (Int.castRingHom _)
              (w257175 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m))
            ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
              (∑ i ∈ Finset.range ((θ + 1) * p ^ m + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l,
                  (e l).toNat)) *
          w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)) =
      Ideal.Quotient.mk (w206551 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          w903662 p m ((θ + 1) * p ^ m) δ D R u u' fun l => (t l).coeff 0) := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set B := (θ + 1) * p ^ m with hB
  have key := w491956 (B := B) (n := B + 1) hSub hΓ
      (Nat.lt_succ_self B) Q D N ε e R hR x u' t
    u u₁ δ hu hx hu0 ht hxu hεδ
  have hG : ev K _ (Sum.elim (fun o : Option ι => o.elim (w642945 p m ι u δ) (w034786 p m u'))
      fun l => WittVector.teichmuller p (w769003 p m (B + 1) t l)) R =
      ev K _ (w579885 p m B δ u u' fun l => (t l).coeff 0) R := by
    congr 1
  rw [w711032 hδ u u₁ hu N, w660474 hδ x u₁ e, hG] at key
  clear hR hx ht hxu hG
  set Z := w257175 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m) with w512847
  set g := ∑ i ∈ Finset.range (B + 1), (-Z) ^ i with hg
  set mk := Ideal.Quotient.mk (w206551 p m Γ (Option ι) S B) with w062960
  have w527694 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have w019127 : constantCoeff (-Z) = 0 := by
    rw [map_neg, w512847, w257175, map_mul, map_pow, w195232, constantCoeff_X, zero_pow w527694, mul_zero,
      neg_zero]
  have hinv : mk (1 + Z) * mk g = 1 := by
    have h1 := mul_neg_geom_sum (-Z) (B + 1)
    rw [sub_neg_eq_add] at h1
    rw [← map_mul, hg, h1, map_sub, map_one, pow_succ, (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mul_mem_right _ _ (w464762 hΓ w019127 B)), sub_zero]
  have hw : (mk (1 + Z) * mk g) ^ (D * ∑ l, (e l).toNat + D * ∑ l, (-e l).toNat) = 1 := by
    rw [hinv, one_pow]
  have w000881 : Polynomial.eval₂ (Int.castRingHom _) Z
      ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
        (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat)) =
      (1 + Z) ^ (N + D * ∑ l, (-e l).toNat) * g ^ (D * ∑ l, (e l).toNat) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum, hg]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [w000881]
  unfold w903662
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (mk (1 + Z) ^ (D * ∑ l, (-e l).toNat) * mk g ^ (D * ∑ l, (e l).toNat)) * key +
    (mk (C (∏ l, (x l).coeff 0 ^ (D * p ^ m))) * mk (∏ l, (1 + w195232 m (some l)) ^ (D * p ^ m)) *
      mk (ev K _ (w579885 p m B δ u u' fun l => (t l).coeff 0) R)) * hw

theorem w751239 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {m Γ θ : ℕ} {K S ι η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (hΓ : 1 ≤ Γ) (w : η → WittVector p S)
    (𝔅 : Submodule K S) (a b : ℝ) (s r : S) (F : Polynomial ℤ) (hF : F.coeff 0 = 1)
    (P : v129527 S fun _ : Option ι => m + 1) (J : v174850 fun _ : Option ι => m + 1)
    (w513829 : index p m Γ J < (θ + 1) * p ^ m)
    (w800715 : ∀ I, index p m Γ I < θ * p ^ m → P.coeff I ∈ 𝔅 * w714333 p K (m + 1) w a)
    (hsr : ∀ j ≤ θ, s * r ^ j ∈ w714333 p K (m + 1) w b) :
    (C s * Polynomial.eval₂ (Int.castRingHom _) (w257175 p m (ι := ι) r) F * P).coeff J -
      s * P.coeff J ∈ 𝔅 * w714333 p K (m + 1) w (a + b) := by
  classical
  set v0 := w061197 m (none : Option ι) with w961853
  have hE : Polynomial.eval₂ (Int.castRingHom _) (w257175 p m (ι := ι) r) F =
      ∑ j ∈ F.support, X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w257175, w195232, eq_intCast, mul_pow, ← pow_mul, map_mul, map_pow,
        map_intCast, w961853]
    ring
  have hsum : (C s * Polynomial.eval₂ (Int.castRingHom _) (w257175 p m (ι := ι) r) F * P).coeff J =
      ∑ j ∈ F.support, (if Finsupp.single v0 (j * p ^ m) ≤ J then s * ((F.coeff j : S) * r ^ j) *
        P.coeff (J - Finsupp.single v0 (j * p ^ m)) else 0) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C s * (X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j)) * P =
      monomial (Finsupp.single v0 (j * p ^ m)) (s * ((F.coeff j : S) * r ^ j)) * P by
        rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul]; ring, coeff_monomial_mul']
  obtain ⟨hmono, -, hmul, -⟩ := w862524 p K (m + 1) η S w
  have h0 : (0 : ℕ) ∈ F.support := by rw [Polynomial.mem_support_iff, hF]; exact one_ne_zero
  rw [hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [zero_mul, zero_le, ite_true, hF, Int.cast_one, pow_zero, mul_one,
    Finsupp.single_zero, tsub_zero]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  split_ifs with hle
  · set J' := J - Finsupp.single v0 (j * p ^ m) with hJ'
    have w303204 : J = J' + Finsupp.single v0 (j * p ^ m) :=
      (tsub_add_cancel_of_le hle).symm
    have hidx := w696369 (p := p) (Γ := Γ) J' (j * p ^ m)
    rw [← w303204] at hidx
    have w527694 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have h2 : j * p ^ m ≤ j * p ^ m * Γ := Nat.le_mul_of_pos_right _ hΓ
    have h5 : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    have h3 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
    have w515204 : j ≤ θ := by
      by_contra h
      rw [not_le] at h
      have h1 : (θ + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ h
      omega
    have w130709 : index p m Γ J' < θ * p ^ m := by omega
    have w639332 := w800715 J' w130709
    have w971643 : s * ((F.coeff j : S) * r ^ j) ∈ w714333 p K (m + 1) w b := by
      have hF' := w482401 w862524 (K := K) m w (F.coeff j)
      have := hmul _ _ _ _ hF' (hsr j w515204)
      rw [zero_add] at this
      convert this using 1; ring
    have hpr : P.coeff J' * (s * ((F.coeff j : S) * r ^ j)) ∈
        𝔅 * w714333 p K (m + 1) w a * w714333 p K (m + 1) w b := Submodule.mul_mem_mul w639332 w971643
    refine (mul_le_mul' le_rfl (Submodule.mul_le.mpr fun x hx y hy => hmul _ _ _ _ hx hy)) ?_
    rw [mul_comm (s * _), ← mul_assoc 𝔅]
    exact hpr
  · exact Submodule.zero_mem _

theorem w328881 {p : ℕ} [Fact p.Prime] {m b δ D k θ : ℕ}
    {K S ι κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι]
    (hδ : δ = 0 ∨ δ = 1)
    (R : v129527 K fun _ : Option ι ⊕ ι => m + 1) (w937202 : R ∈ w271546 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k)
    (u : WittVector p S) (u' t : w300491 p ι S) (y : Option ι × κ → WittVector p S)
    (J : v174850 fun _ : Option ι => m + 1) (w513829 : w670375 p J < (θ + 1) * p ^ m) :
    (w903662 p m b δ D R u u' fun l => (t l).coeff 0).coeff J ∈
      w714333 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          (k + θ + 1 : ℕ) := by
  classical
  set w002935 : (Option ι ⊕ ι) ⊕ Option ι × κ → WittVector p S :=
    Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with w887369
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) w002935 with hφ
  set U := w847185 p m K ι κ with hU
  have w795580 := w725709 (κ := κ) b δ D k θ hδ R w937202 J w513829
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × κ, ∀ j (hj : j < m + 1),
      φ (X (σ := v973332 fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) ⟨(v, j), hj⟩) =
        (w002935 v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, w647678 (m + 1) (WittVector.map (φ : _ →+* S) (U v)) (w002935 v) := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [hU, w847185, w317477, WittVector.coeff_mk, dite_eq_left hj]
    exact hX v j hj
  have w846707 : (φ : _ →+* S) ∘ (fun l => (U (.inl (.inr l))).coeff 0) = fun l => (t l).coeff 0 :=
    funext fun l => by
      have := hE (.inl (.inr l)) 0 (Nat.succ_pos m)
      rw [WittVector.map_coeff] at this
      exact this
  have hW : MvPolynomial.map (φ : _ →+* S) (w903662 p m b δ D R (U (.inl (.inl none)))
      (fun l => U (.inl (.inl (some l)))) (fun l => (U (.inl (.inr l))).coeff 0)) =
      w903662 p m b δ D R u u' fun l => (t l).coeff 0 := by
    unfold w903662
    rw [map_mul]
    congr 1
    · simp [map_prod, map_pow, map_add, map_one, w195232, map_X]
    · have h1 := w746244.w201548
          (MvPolynomial.mapAlgHom (σ := v973332 fun _ : Option ι => m + 1) φ)
        (w579885 p m b δ (U (.inl (.inl none))) (fun l => U (.inl (.inl (some l))))
          (fun l => (U (.inl (.inr l))).coeff 0)) R
      have w428092 : (MvPolynomial.mapAlgHom (σ := v973332 fun _ : Option ι => m + 1) φ).toRingHom =
          MvPolynomial.map (φ : _ →+* S) := RingHom.ext fun P => by simp
      rw [w428092, w939814, w846707] at h1
      rw [MvPolynomial.mapAlgHom_apply] at h1
      rw [h1]
      exact w860857 m b δ (hE _) (fun l => hE _) _ R
  rw [← hW, coeff_map]
  exact Submodule.mem_map_of_mem w795580

end w424896

end w439130.w078010
