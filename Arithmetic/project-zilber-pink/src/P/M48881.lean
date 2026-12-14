module
public import P.M38560

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private def w841875 {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = N then -F.coeff i else if (i : ℕ) = j + 1 then 1 else 0

private theorem w653399 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : (w841875 F N).map φ = w841875 (F.map φ) N := by
  ext i j
  simp only [w841875, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem w818310 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (m : ℕ) : (M.map φ ^ m).trace = φ ((M ^ m).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace,
    map_sum]
  rfl

private def w950698 {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) : R :=
  (Matrix.of fun i j : Fin N => (w841875 F N ^ ((i : ℕ) + j)).trace).det

private theorem w304014 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : φ (w950698 F N) = w950698 (F.map φ) N := by
  rw [w950698, RingHom.map_det, w950698]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    ← w653399, w818310]

private theorem w518278 {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (w573381 : ∀ k, G.eval (v k) = 0) :
    Matrix.vandermonde v * w841875 G N = Matrix.diagonal v * Matrix.vandermonde v := by
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simp only [Matrix.vandermonde_apply, w841875, Matrix.of_apply]
  split_ifs with hj
  · have w000881 := w573381 k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, hN,
      ← Fin.sum_univ_eq_sum_range (fun i => G.coeff i * v k ^ i)] at w000881
    have hs : ∑ i : Fin N, v k ^ (i : ℕ) * -G.coeff i =
        -∑ i : Fin N, G.coeff i * v k ^ (i : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← pow_succ', hj]
    linear_combination -w000881
  · have w525050 : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)     + 1, w525050⟩]
    · simp [pow_succ']
    · intro b _ hb
      have hb' : (b : ℕ) ≠ j + 1 := fun   h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _)    h

private theorem w284294 {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (w573381 : ∀ k, G.eval (v k) = 0)
    (hinj : Function.Injective v) (m : ℕ) :
    (w841875 G N ^ m).trace = ∑ k, v k ^ m := by
  set V := Matrix.vandermonde v
  have w557112 : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have w462571 : V * w841875 G N ^ m = Matrix.diagonal v ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, w518278 hG hN v w573381,
        ← mul_assoc, ← pow_succ]
  have hC : w841875 G N ^ m = V⁻¹ * (Matrix.diagonal v ^ m * V) := by
    rw [← w462571, ← mul_assoc, Matrix.nonsing_inv_mul _ w557112, one_mul]
  rw [hC, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ w557112, mul_one,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem w270674 {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (hsep : G.Separable) : w950698 G N ≠ 0 := by
  classical
  have hcard : G.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hN]
    exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  let e := G.roots.toFinset.equivFin
  let v : Fin N → ℂ := fun k => (e.symm (Fin.cast hcard.symm k) : ℂ)
  have hinj : Function.Injective v := by
    intro a b hab
    have := Subtype.ext hab
    simpa using this
  have w573381 : ∀ k, G.eval (v k) = 0 := by
    intro k
    have hk := (e.symm (Fin.cast hcard.symm k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG.ne_zero] at hk
    exact hk
  have w841431 : (Matrix.of fun i j : Fin N => (w841875 G N ^ ((i : ℕ) + j)).trace) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply,
      w284294 hG hN v w573381 hinj]
  have hV := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  rw [w950698, w841431, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV


section Represents

variable {ι : Type} {d : ℕ}

private theorem w019708 (H : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : w588340 H s y = H.eval₂ (MvPolynomial.eval s) y := by
  rw [w588340, Polynomial.eval_map]

private theorem w351683 (𝒢 : w969611 ι d) (x : ι → ℂ) (c : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord c) = eval (𝒢.v812463 x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]
    rfl

private theorem w282570 {F H : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic) (hD : D ≠ 0)
    (hsep : ∀ s, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (w795580 : H.natDegree < F.natDegree)
    (hH : ∀ s, eval s D ≠ 0 → ∀ y, w588340 F s y = 0 → w588340 H s y = 0) : H = 0 := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  have hmul : D * H.coeff j = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero]
    by_cases hs : eval s D = 0
    · rw [hs, zero_mul]
    have w723505 : (F.map (MvPolynomial.eval s)).Monic := hF.map _
    have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep s hs)),
        ← hF.natDegree_map (MvPolynomial.eval s)]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    have w579418 : H.map (MvPolynomial.eval s) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (F.map (MvPolynomial.eval s)).roots.toFinset
      · intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots w723505.ne_zero, Polynomial.IsRoot.def] at hy
        exact hH s hs y hy
      · rw [hcard]
        exact Polynomial.natDegree_map_le.trans_lt w795580
    have := congrArg (fun p => Polynomial.coeff p j) w579418
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [this, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left hD

variable {L : Type*} [Field L] [Algebra (MvPolynomial (Fin d) ℂ) L]

private def v760179 (P : Ideal (MvPolynomial ι ℂ)) (𝒢 : w969611 ι d) (ℓ z : L)
    (v : (ι → ℂ) → ℂ) : Prop :=
  ∃ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (m : ℕ),
    z * algebraMap _ L 𝒢.w739387 ^ m = Polynomial.aeval ℓ H ∧
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
      w588340 H (𝒢.v812463 x) (eval x 𝒢.sep) = eval (𝒢.v812463 x) 𝒢.w739387 ^ m * v x

variable {P : Ideal (MvPolynomial ι ℂ)} {𝒢 : w969611 ι d} {ℓ : L}

private theorem v760179.congr {z z' : L} {v v' : (ι → ℂ) → ℂ} (hz : v760179 P 𝒢 ℓ z v)
    (he : z = z') (w573381 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → v x = v' x) :
    v760179 P 𝒢 ℓ z' v' := by
  obtain ⟨H, m, e, p⟩ := hz
  exact ⟨H, m, he ▸ e, fun x hx hD => by rw [p x hx hD, w573381 x hx hD]⟩

private theorem v760179.add {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : v760179 P 𝒢 ℓ z₁ v₁) (h₂ : v760179 P 𝒢 ℓ z₂ v₂) :
    v760179 P 𝒢 ℓ (z₁ + z₂) (fun x => v₁ x + v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * Polynomial.C (𝒢.w739387 ^ m₂) + H₂ * Polynomial.C (𝒢.w739387 ^ m₁), m₁ + m₂, ?_, ?_⟩
  · simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [w019708, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, map_pow] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem v760179.mul {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : v760179 P 𝒢 ℓ z₁ v₁) (h₂ : v760179 P 𝒢 ℓ z₂ v₂) :
    v760179 P 𝒢 ℓ (z₁ * z₂) (fun x => v₁ x * v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * H₂, m₁ + m₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [w019708, Polynomial.eval₂_mul] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem v760179.v480196 {z : L} {v : (ι → ℂ) → ℂ} (h : v760179 P 𝒢 ℓ z v) :
    v760179 P 𝒢 ℓ (-z) (fun x => -v x) := by
  obtain ⟨H, m, e, p⟩ := h
  refine ⟨-H, m, by rw [map_neg, ← e]; ring, fun x hx hD => ?_⟩
  have q := p x hx hD
  simp only [w019708, Polynomial.eval₂_neg] at q ⊢
  rw [q]
  ring

private theorem v760179.w697179 (c : MvPolynomial (Fin d) ℂ) :
    v760179 P 𝒢 ℓ (algebraMap _ L c) (fun x => eval (𝒢.v812463 x) c) :=
  ⟨Polynomial.C c, 0, by simp, fun x _ _ => by simp [w019708]⟩

private theorem v760179.aeval {z : L} {v : (ι → ℂ) → ℂ} (hz : v760179 P 𝒢 ℓ z v)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    v760179 P 𝒢 ℓ (Polynomial.aeval z E) (fun x => w588340 E (𝒢.v812463 x) (v x)) := by
  refine Polynomial.induction_on E (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · exact (v760179.w697179 a).congr (by simp) (fun x _ _ => by simp [w019708])
  · exact (hp.add hq).congr (by simp) (fun x _ _ => by simp [w019708])
  · exact (ih.mul hz).congr (by simp [pow_succ, mul_assoc])
      (fun x _ _ => by simp [w019708, pow_succ, mul_assoc])

private theorem v760179.v500185 {h : MvPolynomial ι ℂ} (hpres : 𝒢.v381033 P h)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L))
    (w432456 : Polynomial.aeval ℓ 𝒢.eqn = 0) {z : L} {v : (ι → ℂ) → ℂ}
    (hz : v760179 P 𝒢 ℓ z v)
    (w573381 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → v x = 0) : z = 0 := by
  obtain ⟨w295639, hirr, hD0, -, -, hF, -, hlift, hsep⟩ := hpres
  obtain ⟨H, m, e, p⟩ := hz
  have w795580 : 𝒢.eqn ≠ 1 := fun h1 => hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  have hr : H %ₘ 𝒢.eqn = 0 := by
    refine w282570 w295639 hD0 hsep
      (Polynomial.natDegree_modByMonic_lt H w295639 w795580) fun s hs y hy => ?_
    obtain ⟨x, hx, hcx, hsx⟩ := hlift s y hs hy
    have w252782 : eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 := hcx ▸ hs
    have hH := p x hx w252782
    rw [w573381 x hx w252782, mul_zero, hcx, hsx] at hH
    rw [Polynomial.modByMonic_eq_sub_mul_div H 𝒢.eqn]
    simp only [w019708, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hH hy ⊢
    rw [hH, hy]
    ring
  have hH : Polynomial.aeval ℓ H = 0 := by
    rw [← Polynomial.modByMonic_add_div H 𝒢.eqn, hr, map_add, map_mul, w432456]
    simp
  rw [hH] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hD0))

private theorem v760179.v639987
    (hF : ∀ x ∈ zeroLocus ℂ P, w588340 𝒢.eqn (𝒢.v812463 x) (eval x 𝒢.sep) = 0)
    (w441061 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v : (ι → ℂ) → ℂ} (hz : v760179 P 𝒢 ℓ z v) (h0 : z = 0) :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → v x = 0 := by
  obtain ⟨H, m, e, p⟩ := hz
  rw [h0, zero_mul] at e
  obtain ⟨Q, rfl⟩ := w441061 H e.symm
  intro x hx hD
  have q := p x hx hD
  have w644548 := hF x hx
  rw [w019708] at w644548
  rw [w019708, Polynomial.eval₂_mul, w644548, zero_mul] at q
  exact (mul_eq_zero.1 q.symm).resolve_left (pow_ne_zero _ hD)

private theorem v760179.v818460
    (hF : ∀ x ∈ zeroLocus ℂ P, w588340 𝒢.eqn (𝒢.v812463 x) (eval x 𝒢.sep) = 0)
    (w441061 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v v' : (ι → ℂ) → ℂ} (hz : v760179 P 𝒢 ℓ z v) (hz' : v760179 P 𝒢 ℓ z v') :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → v x = v' x := by
  intro x hx hD
  have := (hz.add hz'.v480196).v639987 hF w441061 (add_neg_cancel z) x hx hD
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

private def w278268 (𝒢 : w969611 ι d) (ℓ : L) : MvPolynomial ι ℂ →+* L :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin d) ℂ) L).comp MvPolynomial.C)
    fun i => Polynomial.aeval ℓ (𝒢.w136368 i) * (algebraMap _ L 𝒢.w739387)⁻¹

private theorem w383327 (hD : algebraMap _ L 𝒢.w739387 ≠ 0)
    (hnum : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → ∀ i,
      eval (𝒢.v812463 x) 𝒢.w739387 * x i = w588340 (𝒢.w136368 i) (𝒢.v812463 x) (eval x 𝒢.sep))
    (f : MvPolynomial ι ℂ) : v760179 P 𝒢 ℓ (w278268 𝒢 ℓ f) (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (v760179.w697179 (MvPolynomial.C a)).congr (by simp [w278268])
      (fun x _ _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (by simp) (fun x _ _ => by simp)
  | mul_X p i hp =>
    have hX : v760179 P 𝒢 ℓ (w278268 𝒢 ℓ (X i)) (fun x => x i) :=
      ⟨𝒢.w136368 i, 1, by simp [w278268, hD], fun x hx w252782 => by
        rw [pow_one]; exact (hnum x hx w252782 i).symm⟩
    exact (hp.mul hX).congr (by simp) (fun x _ _ => by simp)

end Represents


private theorem w472701 {ι : Type} {d : ℕ} (𝒢 : w969611 ι d) (x : ι → ℂ)
    (H : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (H.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep) =
      w588340 H (𝒢.v812463 x) (eval x 𝒢.sep) := by
  have hc : (MvPolynomial.eval x).comp (aeval 𝒢.coord).toRingHom =
      MvPolynomial.eval (𝒢.v812463 x) :=
    RingHom.ext fun c => w351683 𝒢 x c
  rw [w019708, Polynomial.hom_eval₂, hc]

private theorem w620754 {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    (q : Polynomial R) (a b : R) (hb : φ b ≠ 0) :
    φ (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * a ^ j * b ^ (q.natDegree - j)) =
      φ b ^ q.natDegree * (q.map φ).eval (φ a / φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have w525050 : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have w462571 : φ b ^ q.natDegree = φ b ^ (q.natDegree - j) * φ b ^ j := by
    rw [← pow_add, Nat.sub_add_cancel w525050]
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, w462571]
  field_simp

private theorem w444736 {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : w969611 ι d}
    (hP : P.IsPrime) (hpres : 𝒢.v381033 P h)
    {K L : Type*} [Field K] [Algebra (MvPolynomial (Fin d) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin d) ℂ) K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial (Fin d) ℂ) L] [IsScalarTower (MvPolynomial (Fin d) ℂ) K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L)
    (w159613 : minpoly K pb.gen = 𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ) K))
    {q : Polynomial (MvPolynomial ι ℂ)} {w : (ι → ℂ) → ℂ} {A B : MvPolynomial ι ℂ}
    (hq : q.Monic)
    (hqw : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
      (q.map (MvPolynomial.eval x)).eval (w x) = 0) (hB : B ∉ P)
    (hBA : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → eval x B * w x = eval x A) :
    ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
      eval x B ≠ 0 → eval (𝒢.v812463 x) 𝒢.w739387 ^ k * w x = eval x A' := by
  have : Module.Finite K L := pb.finite
  have w569226 := hpres
  obtain ⟨w295639, -, hD0, hind, hint, hF, hnum, -, hsep⟩ := w569226
  have w815542 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → ∀ i,
      eval (𝒢.v812463 x) 𝒢.w739387 * x i = w588340 (𝒢.w136368 i) (𝒢.v812463 x) (eval x 𝒢.sep) :=
    fun x hx hD => (hnum x hx hD).2
  have w645393 := IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) K L]
    exact (algebraMap K L).injective.comp w645393
  have hDL : algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.w739387 ≠ 0 := (map_ne_zero_iff _ hinj).2 hD0
  have w432456 : Polynomial.aeval pb.gen 𝒢.eqn = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, ← w159613, minpoly.aeval]
  have w441061 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval pb.gen H = 0 → 𝒢.eqn ∣ H := by
    intro H hH
    have h1 : 𝒢.eqn.map (algebraMap _ K) ∣ H.map (algebraMap _ K) := by
      rw [← w159613]
      exact minpoly.dvd K pb.gen (by rw [Polynomial.aeval_map_algebraMap]; exact hH)
    have h2 : (H %ₘ 𝒢.eqn).map (algebraMap _ K) = 0 := by
      rw [Polynomial.map_modByMonic _ w295639]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (w295639.map _)).2 h1
    exact (Polynomial.modByMonic_eq_zero_iff_dvd w295639).1
      (Polynomial.map_injective _ w645393 (by rw [h2, Polynomial.map_zero]))
  have rep : ∀ f, v760179 P 𝒢 pb.gen (w278268 𝒢 pb.gen f) (fun x => eval x f) :=
    w383327 hDL w815542
  have w124114 : w278268 𝒢 pb.gen B ≠ 0 := by
    intro h0
    have w307406 := (rep B).v639987 hF w441061 h0
    have := hP
    have hmem : B * aeval 𝒢.coord 𝒢.w739387 ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x (B * aeval 𝒢.coord 𝒢.w739387) = 0
      rw [map_mul, w351683]
      by_cases hD : eval (𝒢.v812463 x) 𝒢.w739387 = 0
      · rw [hD, mul_zero]
      · rw [w307406 x hx hD, zero_mul]
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hB h1
    · exact hind 𝒢.w739387 hD0 h1
  have w798413 : ∀ f, IsIntegral (MvPolynomial (Fin d) ℂ) (w278268 𝒢 pb.gen f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : w278268 𝒢 pb.gen (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) L (MvPolynomial.C a) := by
        simp [w278268]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨E, w132949, hE⟩ := hint i
      refine ⟨E, w132949, ?_⟩
      rw [← Polynomial.aeval_def]
      exact ((rep (X i)).aeval E).v500185 hpres hinj w432456 (fun x hx _ => by simpa using hE x hx)
  set z := w278268 𝒢 pb.gen A / w278268 𝒢 pb.gen B with hz
  have hzint : IsIntegral (MvPolynomial (Fin d) ℂ) z := by
    have hgB := (rep ((∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * A ^ j * B ^ (q.natDegree - j)) * B)).v500185 hpres hinj w432456
      fun x hx hD => by
        show eval x (_ * B) = 0
        by_cases w434634 : eval x B = 0
        · rw [map_mul, w434634, mul_zero]
        · rw [map_mul, w620754 (MvPolynomial.eval x) q A B w434634]
          have hw : eval x A / eval x B = w x := by
            rw [← hBA x hx hD]
            field_simp
          rw [hw, hqw x hx hD, mul_zero, zero_mul]
    rw [map_mul] at hgB
    have hg := (mul_eq_zero.1 hgB).resolve_right w124114
    rw [w620754 (w278268 𝒢 pb.gen) q A B w124114] at hg
    have hqz := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ w124114)
    let Φ' : MvPolynomial ι ℂ →+* integralClosure (MvPolynomial (Fin d) ℂ) L :=
      (w278268 𝒢 pb.gen).codRestrict (integralClosure (MvPolynomial (Fin d) ℂ) L) w798413
    have hz' : IsIntegral (integralClosure (MvPolynomial (Fin d) ℂ) L) z := by
      refine ⟨q.map Φ', hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hqz
      exact hqz
    exact isIntegral_trans z hz'
  have hgen : IsIntegral (MvPolynomial (Fin d) ℂ) pb.gen :=
    ⟨𝒢.eqn, w295639, by rw [← Polynomial.aeval_def]; exact w432456⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgen hzint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H₀, w004413⟩ := hmem
  change Polynomial.aeval pb.gen H₀ = _ at w004413
  have hdim : pb.dim = 𝒢.eqn.natDegree := by
    rw [← pb.natDegree_minpoly, w159613, w295639.natDegree_map]
  have hleft : Algebra.leftMulMatrix pb.basis pb.gen =
      (w841875 𝒢.eqn pb.dim).map (algebraMap _ K) := by
    rw [PowerBasis.leftMulMatrix, pb.minpolyGen_eq, w159613]
    ext i j
    simp only [w841875, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    split_ifs <;> simp
  have hdisc : Algebra.discr K pb.basis = algebraMap _ K (w950698 𝒢.eqn pb.dim) := by
    rw [Algebra.discr_def, w950698, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add,
      Algebra.trace_eq_matrix_trace pb.basis, map_pow, hleft, w818310]
  have hδ : ∀ s, eval s 𝒢.w739387 ≠ 0 → eval s (w950698 𝒢.eqn pb.dim) ≠ 0 := by
    intro s hs
    rw [w304014]
    exact w270674 (w295639.map _) (by rw [w295639.natDegree_map, hdim]) (hsep s hs)
  have w062432 : 𝒢.w739387 ∈ (Ideal.span {w950698 𝒢.eqn pb.dim}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro s hs
    rw [MvPolynomial.mem_zeroLocus_iff] at hs
    by_contra hDs
    exact hδ s hDs (hs _ (Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk⟩ := w062432
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hk
  have hz' : z * algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.w739387 ^ k =
      Polynomial.aeval pb.gen (Polynomial.C E * H₀) := by
    rw [map_mul, Polynomial.aeval_C, w004413, hdisc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← map_pow, ← hE, map_mul]
    ring
  refine ⟨(Polynomial.C E * H₀).eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep, k,
    fun x hx hD w434634 => ?_⟩
  have r₁ := (rep B).mul (⟨Polynomial.C E * H₀, 0, by simp, fun x _ _ => by simp⟩ :
    v760179 P 𝒢 pb.gen (Polynomial.aeval pb.gen (Polynomial.C E * H₀))
      (fun x => w588340 (Polynomial.C E * H₀) (𝒢.v812463 x) (eval x 𝒢.sep)))
  have r₂ := (rep A).mul (v760179.w697179 (P := P) (ℓ := pb.gen) (𝒢.w739387 ^ k))
  have heq : w278268 𝒢 pb.gen B * Polynomial.aeval pb.gen (Polynomial.C E * H₀) =
      w278268 𝒢 pb.gen A * algebraMap (MvPolynomial (Fin d) ℂ) L (𝒢.w739387 ^ k) := by
    rw [← hz', map_pow, hz]
    field_simp
  have hxe := v760179.v818460 hF w441061 r₁ (r₂.congr heq.symm (fun _ _ _ => rfl)) x hx hD
  rw [w472701]
  apply mul_left_cancel₀ w434634
  rw [hxe, map_pow, ← hBA x hx hD]
  ring

theorem w183793 : w473748 := by
  intro ι _ P h d 𝒢 hP hpres q w A B hq hqw hB hBA
  have w612022 : Irreducible (𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
    (hpres.1.irreducible_iff_irreducible_map_fraction_map).1 hpres.2.1
  have := Fact.mk w612022
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) ℂ)) (AdjoinRoot (𝒢.eqn.map
      (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :=
    (AdjoinRoot.powerBasis w612022.ne_zero).finite
  refine w444736 hP hpres (AdjoinRoot.powerBasis w612022.ne_zero) ?_
    hq hqw hB hBA
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root w612022.ne_zero,
    (hpres.1.map _).leadingCoeff]
  simp

end w439130.w611278
