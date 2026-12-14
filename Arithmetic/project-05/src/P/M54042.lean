module
public import P.M00524

@[expose] public section

noncomputable section
namespace w387988.w430892.w869816
open MvPolynomial w726105

variable {k : Type} [Field k] {r : ℕ}

private theorem w654444 {L : Type} [Field L] [Algebra k L] {n t : ℕ}
    (d : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (J : Ideal (MvPolynomial (Fin (r + 1)) k))
    (x : Fin (r + 1) → L) (hx : ∀ s, aeval x s = 0 ↔ s ∈ J)
    (w080430 : LinearIndependent L fun i l => aeval x (d i l))
    (hcard : ∀ (ι₀ : Type) [Fintype ι₀] (v : ι₀ → Fin (r + 1) → L), LinearIndependent L v →
      (∀ q, ∀ s ∈ J, ∑ l, aeval x (pderiv l s) * v q l = 0) → Fintype.card ι₀ ≤ t)
    (w147913 : t + 2 ≤ n) :
    ∃ s₁ ∈ J, ∃ s₂ ∈ J, ∃ i j, (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) -
      (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂) ∉ J := by
  classical
  by_contra hcon
  push_neg at hcon
  have w107972 : ∀ s ∈ J, aeval x s = 0 := fun s hs => (hx s).2 hs
  by_cases hA : ∀ s ∈ J, ∀ i, ∑ l, d i l * pderiv l s ∈ J
  · have h := hcard (Fin n) (fun i l => aeval x (d i l)) w080430 fun i s hs => by
      have := w107972 _ (hA s hs i)
      simpa [map_sum, map_mul, mul_comm] using this
    simp at h
    omega
  push_neg at hA
  obtain ⟨s₀, hs₀, p, hp⟩ := hA
  obtain ⟨c, w215133⟩ : ∃ c : Fin n → L, ∀ i, c i = aeval x (∑ l, d i l * pderiv l s₀) := ⟨_, fun _ => rfl⟩
  have hc : c p ≠ 0 := fun h => hp ((hx _).1 ((w215133 p).symm.trans h))
  let W : {q // q ≠ p} → Fin n → L := fun q => Pi.single q.1 (c p) - Pi.single p (c q.1)
  have hW : ∀ q q' : {q // q ≠ p}, W q' q.1 = if q' = q then c p else 0 := fun q q' => by
    by_cases h : q' = q
    · subst h
      simp [W, q'.2.symm]
    · have h1 : q'.1 ≠ q.1 := fun e => h (Subtype.ext e)
      simp [W, Pi.single_apply, h, Ne.symm q.2, h1.symm]
  have w792476 : LinearIndependent L W := by
    rw [Fintype.linearIndependent_iff]
    intro α hα q
    have h := congrFun hα q.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hW, Pi.zero_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (mul_eq_zero.1 h).resolve_right hc
  let v : {q // q ≠ p} → Fin (r + 1) → L := fun q l => ∑ i, W q i * aeval x (d i l)
  have w889574 : LinearIndependent L v := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ
    have h1 : ∑ i, (∑ q, β q * W q i) • (fun l => aeval x (d i l)) = 0 := by
      funext l
      have := congrFun hβ l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this ⊢
      rw [← this]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
    have h2 := Fintype.linearIndependent_iff.1 w080430 _ h1
    refine Fintype.linearIndependent_iff.1 w792476 β ?_
    funext i
    simpa [Finset.sum_apply] using h2 i
  have w040182 : ∀ q l, v q l = c p * aeval x (d q.1 l) - c q.1 * aeval x (d p l) := fun q l => by
    simp [v, W, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have h := hcard {q // q ≠ p} v w889574 fun q s hs => by
    have hM := w107972 _ (hcon s₀ hs₀ s hs p q.1)
    have e : ∑ l, aeval x (pderiv l s) * v q l =
        c p * aeval x (∑ l, d q.1 l * pderiv l s) - c q.1 * aeval x (∑ l, d p l * pderiv l s) := by
      simp only [w040182, map_sum, map_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, w215133, w215133]
    rw [map_sub, map_mul, map_mul] at hM
    exact hM
  have : Fintype.card {q // q ≠ p} = n - 1 := by simp [Fintype.card_subtype_compl]
  omega

variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem w817958 [CharZero k] (hρ : v178736 ρ) (Φ : ω.w126505 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (w529691 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (w513829 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (w592256 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (v452367 J))) + 2 ≤ Φ.n) :
    ∃ s₁ ∈ J, ∃ s₂ ∈ J, ∃ i j, (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) -
      (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂) ∉ J := by
  have hfin : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (v452367 J))) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans w592256) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at w592256
  have w147913 : t + 2 ≤ Φ.n := by exact_mod_cast w592256
  refine w654444 d J (v452367 J) (w344584 J)
    (w197885 hρ Φ hb w529691 hd fun q hq =>
      (w344584 J q).2 (w513829 (RingHom.mem_ker.2 hq))) (fun ι₀ _ v w573381 hv' => ?_) w147913
  have h := w285751 J v w573381 hv'
  rw [ht] at h
  exact_mod_cast h

end w387988.w430892.w869816
