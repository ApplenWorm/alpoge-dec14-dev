module
public import P.M93639
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace w387988.w430892.w142503
open MvPolynomial

section w410055
variable {k : Type} [Field k] {r : ℕ}

private theorem w369251 (α : Fin (r + 1) ⊕ Fin (r + 1) →₀ ℕ) :
    Finsupp.weight w282733 α + Finsupp.weight w351549 α = α.degree := by
  simp only [Finsupp.weight_apply, Finsupp.degree, ← Finsupp.sum_add]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i <;> simp [w282733, w351549]

theorem w597419 (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    w002600 (w357250 d e p) d e := by
  refine ⟨?_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  intro α hα
  rw [w357250, coeff_weightedHomogeneousComponent] at hα
  split_ifs at hα with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hα
  · exact absurd rfl hα

private theorem w412637 (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (α) :
    (w357250 d e p).coeff α =
      if Finsupp.weight w351549 α = e then (if Finsupp.weight w282733 α = d then p.coeff α else 0)
      else 0 := by
  rw [w357250, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]

theorem w241537 (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (w357250 d e p).support ⊆ p.support := by
  intro α hα
  rw [mem_support_iff, w412637] at hα
  rw [mem_support_iff]
  split_ifs at hα <;> simp_all

theorem w025230 {d e : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {α}
    (hα : α ∈ (w357250 d e p).support) : (w357250 d e p).coeff α = p.coeff α := by
  rw [mem_support_iff, w412637] at hα
  rw [w412637]
  split_ifs at hα ⊢ <;> simp_all

private theorem w095045 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {g : ℕ} (hp : p.totalDegree ≤ g) :
    ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), w357250 d e p = p := by
  ext α
  simp only [coeff_sum, w412637]
  by_cases h : p.coeff α = 0
  · simp [h]
  · have w795580 : α.degree ≤ g := (le_totalDegree (mem_support_iff.mpr h)).trans hp
    have hw := w369251 α
    have h1 : Finsupp.weight w282733 α < g + 1 := by omega
    have h2 : Finsupp.weight w351549 α < g + 1 := by omega
    simp only [Finset.sum_ite_eq, Finset.mem_range, h1, h2, if_true]

private theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w021151 {q : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hq : w002600 q d e) {L : Type} [CommRing L] [Algebra k L] (t s : L) (x y : Fin (r + 1) → L) :
    aeval (Sum.elim (t • x) (s • y)) q = t ^ d * s ^ e * aeval (Sum.elim x y) q := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have h1 : ∑ m, α (Sum.inl m) = d := by
    have := hq.1 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, w282733] using this
  have h2 : ∑ m, α (Sum.inr m) = e := by
    have := hq.2 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, w351549] using this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, h2]
  ring

theorem w928323 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : w002600 p d e)
    {L : Type} [Field L] [Algebra k L] (t : L) (x : Fin (r + 1) → L) :
    aeval (t • x) (v930599 p) = t ^ (d + e) * aeval x (v930599 p) := by
  rw [w451843, w451843, w021151 hp, pow_add]

private theorem w822769 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (hp : p.IsWeightedHomogeneous w282733 0) (m : Fin (r + 1)) : pderiv (Sum.inl m) p = 0 := by
  ext α
  rw [coeff_pderiv]
  by_cases h : p.coeff (α + Finsupp.single (Sum.inl m) 1) = 0
  · simp [h]
  · exfalso
    have := hp h
    have key : Finsupp.weight w282733 (Finsupp.single (Sum.inl m : Fin (r + 1) ⊕ Fin (r + 1)) 1) = 1 := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index, w282733]
    rw [map_add, key] at this
    omega

private theorem w391734 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hp : w002600 p d e) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) :
    ∑ m, x m * aeval x (v930599 (pderiv (Sum.inl m) p)) = d * aeval x (v930599 p) := by
  have h := congrArg (aeval (Sum.elim x x)) hp.1.sum_weight_X_mul_pderiv
  simp only [Fintype.sum_sum_type, w282733, Sum.elim_inl, Sum.elim_inr, one_smul, zero_smul,
    Finset.sum_const_zero, add_zero, map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] at h
  simpa [w451843] using h

theorem w849543 {lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (w605702 : ∀ i, w002600 (lam i) d e) {R L : Type} [CommRing R] [Field L] [Algebra k L] [Algebra R L]
    (D : Derivation R L L) (o i : Fin (r + 1)) (t : L) (x : Fin (r + 1) → L) :
    w112743 lam o i (t • x) D = t ^ (2 * (d + e)) * w112743 lam o i x D := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ j m, pderiv (Sum.inl m) (lam j) = 0 := fun j m => w822769 (w605702 j).1 m
    simp [w112743, w279235, h0, v930599]
  · have hP : ∀ j m, aeval (t • x) (v930599 (pderiv (Sum.inl m) (lam j))) =
        t ^ (d - 1 + e) * aeval x (v930599 (pderiv (Sum.inl m) (lam j))) := fun j m =>
      w928323 ⟨(w605702 j).1.pderiv (by simp [w282733]; omega), (w605702 j).2.pderiv (by simp [w351549])⟩ t x
    have hQ : ∀ j, aeval (t • x) (v930599 (lam j)) = t ^ (d + e) * aeval x (v930599 (lam j)) := fun j =>
      w928323 (w605702 j) t x
    have hD : ∀ m, D ((t • x) m) = t * D (x m) + x m * D t := fun m => by
      rw [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      try ring
    have hsum : ∑ m, aeval x (w279235 lam o i m) * x m = 0 := by
      simp only [w279235, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
      have e1 : ∑ m, aeval x (v930599 (pderiv (Sum.inl m) (lam i))) * aeval x (v930599 (lam o)) * x m =
          (∑ m, x m * aeval x (v930599 (pderiv (Sum.inl m) (lam i)))) * aeval x (v930599 (lam o)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      have e2 : ∑ m, aeval x (v930599 (lam i)) * aeval x (v930599 (pderiv (Sum.inl m) (lam o))) * x m =
          aeval x (v930599 (lam i)) * ∑ m, x m * aeval x (v930599 (pderiv (Sum.inl m) (lam o))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [e1, e2, w391734 (w605702 i), w391734 (w605702 o)]
      ring
    set u := t ^ (d - 1 + e)
    have ht : t ^ (2 * (d + e)) = u * t ^ (d + e) * t := by
      rw [show 2 * (d + e) = (d - 1 + e) + (d + e) + 1 by omega, pow_add, pow_add, pow_one]
    have w220495 : ∀ m, aeval (t • x) (w279235 lam o i m) * D ((t • x) m) =
        t ^ (2 * (d + e)) * (aeval x (w279235 lam o i m) * D (x m)) +
          u * t ^ (d + e) * D t * (aeval x (w279235 lam o i m) * x m) := fun m => by
      simp only [w279235, map_sub, map_mul, hP, hQ, hD]
      rw [ht]
      ring
    have w579418 : ∑ m, u * t ^ (d + e) * D t * (aeval x (w279235 lam o i m) * x m) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    unfold w112743
    rw [Finset.sum_congr rfl fun m _ => w220495 m, Finset.sum_add_distrib, w579418, add_zero, Finset.mul_sum]

end w410055

private theorem w702575 {E : Type} [Field E] [Infinite E] {g : ℕ} (a : ℕ → E)
    (h : ∀ t : E, t ≠ 0 → ∑ d ∈ Finset.range (g + 1), t ^ d * a d = 0) : ∀ d ≤ g, a d = 0 := by
  classical
  intro d hd
  let p : Polynomial E := ∑ d ∈ Finset.range (g + 1), Polynomial.C (a d) * Polynomial.X ^ d
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_univ.diff (Set.finite_singleton (0 : E)))
    intro t ht
    have w846707 : t ≠ 0 := fun h0 => ht.2 h0
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, p, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h t w846707]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hc := congrArg (fun q : Polynomial E => q.coeff d) hp
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simpa [Finset.mem_range, Nat.lt_succ_of_le hd] using hc

theorem w946216 (S : w192698) {m n g : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : v178736 σ) {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hL : w406794 S σ law) (w795580 : ∀ j l, (law j l).totalDegree ≤ g) :
    w406794 S σ fun (J : Fin n × Fin (g + 1) × Fin (g + 1)) l => w357250 J.2.1 J.2.2 (law J.1 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Infinite S.E := Infinite.of_injective (Nat.cast : ℕ → S.E) Nat.cast_injective
  intro P Q x y hP hQ hx hy
  obtain ⟨⟨w271445, w702372, h0⟩, hs⟩ := hL P Q x y hP hQ hx hy
  have w554030 : ∀ j l, ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), w357250 d e (law j l) = law j l :=
    fun j l => w095045 (w795580 j l)
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply h0
    rw [← w554030 w271445 w702372, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    simpa using hc (w271445, ⟨d, Finset.mem_range.mp hd⟩, ⟨e, Finset.mem_range.mp he⟩) w702372
  · rintro ⟨j, d, e⟩ l w513829
    simp only at w513829 ⊢
    have hw : (P - Q).v753664 fun l => aeval (Sum.elim x y) (law w271445 l) := hs w271445 w702372 h0
    set w : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (law w271445 l) with w032782
    set c : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (w357250 d e (law j l)) with w215133
    have w159613 : ∀ t s : S.E, t ≠ 0 → s ≠ 0 → ∀ a b, w a * aeval (Sum.elim (t • x) (s • y)) (law j b) =
        w b * aeval (Sum.elim (t • x) (s • y)) (law j a) := by
      intro t s ht hs0 a b
      obtain ⟨-, hs'⟩ := hL P Q (t • x) (s • y) hP hQ (hx.smul ht) (hy.smul hs0)
      by_cases hz : ∀ l, aeval (Sum.elim (t • x) (s • y)) (law j l) = 0
      · rw [hz a, hz b, mul_zero, mul_zero]
      · push Not at hz
        obtain ⟨l1, w239942⟩ := hz
        obtain ⟨u, -, hu⟩ := w473788.v294081.v753664.w317189 hw (hs' j l1 w239942)
        have ha := congrFun hu a
        have hb := congrFun hu b
        simp only [Pi.smul_apply, smul_eq_mul] at ha hb
        rw [ha, hb]
        ring
    have w354342 : ∀ t s : S.E, ∀ b, aeval (Sum.elim (t • x) (s • y)) (law j b) =
        ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1),
          s ^ e' * aeval (Sum.elim x y) (w357250 d' e' (law j b)) := by
      intro t s b
      conv_lhs => rw [← w554030 j b]
      simp only [map_sum, w021151 (w597419 _ _ _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => by ring
    have w639332 : ∀ a b, w a * c b = w b * c a := by
      intro a b
      let F : ℕ → ℕ → S.E := fun d' e' => w a * aeval (Sum.elim x y) (w357250 d' e' (law j b)) -
        w b * aeval (Sum.elim x y) (w357250 d' e' (law j a))
      have hF : ∀ t s : S.E, t ≠ 0 → s ≠ 0 →
          ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 := by
        intro t s ht hs0
        have := w159613 t s ht hs0 a b
        rw [w354342, w354342, ← sub_eq_zero] at this
        rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e' _ => by ring
      have hd : ∀ s : S.E, s ≠ 0 → ∀ d' ≤ g, ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 :=
        fun s hs0 => w702575 _ fun t ht => hF t s ht hs0
      have := w702575 (fun e' => F d e') (fun s hs0 => hd s hs0 d (by omega)) e (by omega)
      simp only [F, sub_eq_zero] at this
      exact this
    obtain ⟨a0, ha0⟩ : ∃ a0, w a0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.v915263 (funext h)
    have hc0 : c a0 ≠ 0 := by
      intro h
      apply w513829
      have := w639332 a0 l
      rw [h, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ha0
    have w351557 : c = (c a0 / w a0) • w := funext fun b => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := w639332 a0 b
      field_simp
      linear_combination this
    change (P - Q).v753664 c
    rw [w351557]
    exact hw.smul (div_ne_zero hc0 ha0)

end w387988.w430892.w142503
