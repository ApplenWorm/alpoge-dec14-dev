import P.M87775
import P.M47071
import P.M34041

namespace w439130.w902588.w647378

open w439130.w902588 w001147

theorem w001147.w835019 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (hL : w325526) (P : w877358 k F) {ι : Type} [Fintype ι] (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (hinj : Function.Injective fun i => P.v121985 (w i)) : LinearIndependent k w := by
  classical
  have hM := hL.w633397
  have hC := hL.w041664
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra w713276
  push Not at w713276
  obtain ⟨w674330, hi1⟩ := w713276
  have hs : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨w674330, by simpa using hi1⟩
  obtain ⟨i0, w802658, w159613⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_min_image
    (fun i => P.v121985 (w i)) hs
  have hg0 : g i0 ≠ 0 := by simpa using w802658
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => g i • w i) (Finset.mem_univ i0)
  rw [hg] at hsplit
  have w220781 : P.v494659 (P.v121985 (w i0) + 1) (∑ i ∈ Finset.univ.erase i0, g i • w i) := by
    refine P.w479887 hL.w252861 _ _ _ fun i hi => ?_
    by_cases hgi : g i = 0
    · exact Or.inl (by simp [hgi])
    · right
      rw [Algebra.smul_def, P.w107207 hM hC hgi]
      have h1 := w159613 i (by simpa using hgi)
      have h2 : P.v121985 (w i) ≠ P.v121985 (w i0) := fun h => (Finset.mem_erase.mp hi).1 (hinj h)
      omega
  have e : g i0 • w i0 = -(∑ i ∈ Finset.univ.erase i0, g i • w i) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hneg := P.w621548 hM w220781
  rw [← e] at hneg
  rcases hneg with h | h
  · exact smul_ne_zero hg0 (hw i0) h
  · rw [Algebra.smul_def, P.w107207 hM hC hg0] at h
    omega

theorem w869050 : w899720 := by
  unfold w899720 w878431
  intro hL k F _ _ _ _ a b c x y P ha hb hab hIs Z w512847
  classical
  have hM := hL.w633397
  have hA := hL.w252861
  have hC := hL.w041664
  have hxa : P.v121985 x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.v121985 y < 0 := by rw [hIs.pole.2]; omega
  have hx0 : x ≠ 0 := fun h => by rw [h, P.v511322] at hxa; exact lt_irrefl _ hxa
  have hy0 : y ≠ 0 := fun h => by rw [h, P.v511322] at hyb; exact lt_irrefl _ hyb
  have w683593 : ∀ (p : Fin 2 → k) (Q : w877358 k F), (∀ i, Q.v494659 1 (![x, y] i - algebraMap k F (p i))) →
      Q ≠ P := by
    rintro p Q hQ rfl
    exact w369496 Q hxa (w439522 hL Q zero_le_one (by simpa using hQ 0))
  have w789555 : ∀ (p q : Fin 2 → k) (Q : w877358 k F),
      (∀ i, Q.v494659 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ i, Q.v494659 1 (![x, y] i - algebraMap k F (q i))) → p = q := by
    intro p q Q hp hq
    funext i
    have h := Q.w305260 hM hA (hq i) (hp i)
    have e : ![x, y] i - algebraMap k F (q i) - (![x, y] i - algebraMap k F (p i)) =
        algebraMap k F (p i - q i) := by rw [map_sub]; ring
    rw [e] at h
    exact sub_eq_zero.mp (Q.w493646 hC h)
  have hloc := fun p (hp : p ∈ Z) => w397396 hL P ![x, y] p
    (w202620 hL ha hb hab hIs p (w512847 p hp)) (fun Q hQ => w683593 p Q hQ)
  choose! S τ w752278 hτ w605702 using hloc
  set w798180 := Z.biUnion S with w835172
  have w572634 : P ∉ w798180 := by
    intro h
    obtain ⟨p, hp, hPp⟩ := Finset.mem_biUnion.mp h
    exact w683593 p P (w752278 p hp P hPp) rfl
  have happ := fun p => hL.w803016 k F w798180 P
    (fun Q => if Q ∈ S p then τ p Q else 0) (fun _ => 2) w572634
  choose hf hf1 hf2 using happ
  have hdisj : ∀ p ∈ Z, ∀ q ∈ Z, ∀ Q ∈ S p, Q ∈ S q → p = q := fun p hp q hq Q hQp hQq =>
    w789555 p q Q (w752278 p hp Q hQp) (w752278 q hq Q hQq)
  have w570106 : ∀ p ∈ Z, ∀ Q : w877358 k F, Q ≠ P → Q.v494659 0 (hf p) := by
    intro p hp Q hQ
    by_cases w403273 : Q ∈ w798180
    · have h1 := hf1 p Q w403273
      have ht : Q.v494659 0 (if Q ∈ S p then τ p Q else 0) := by
        split_ifs with h
        · exact hτ p hp Q h
        · exact Or.inl rfl
      have e : hf p = (hf p - if Q ∈ S p then τ p Q else 0) + if Q ∈ S p then τ p Q else 0 := by
        ring
      rw [e]
      exact hA k F Q 0 _ _ (Q.w826404 (by norm_num) h1) ht
    · exact hf2 p Q w403273 hQ
  set t := b + 2 * w236986 k F + ∑ p ∈ Z, (P.v121985 (hf p)).natAbs with ht
  set E : v211053 k F := Finsupp.single P ((a * t : ℕ) : ℤ) with w730890
  have hE : ∀ Q, Q ≠ P → E Q = 0 := fun Q hQ => by
    simp [w730890, Ne.symm hQ]
  have w203611 : E P = ((a * t : ℕ) : ℤ) := by rw [w730890, Finsupp.single_eq_same]
  have w795580 : E.v957260 = ((a * t : ℕ) : ℤ) := by
    rw [w730890, v211053.v957260, Finsupp.sum_single_index rfl]
  have w157165 : ∀ h : F, (∀ Q, Q ≠ P → Q.v494659 0 h) → P.v494659 (-((a * t : ℕ) : ℤ)) h → h ∈ w169090 k E := by
    intro h h1 h2
    rw [hL.w335429 k F E h]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ, w203611]; exact h2
    · rw [hE Q hQ, neg_zero]; exact h1 Q hQ
  have w630299 : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have w930487 : ∀ i j : ℕ, P.v121985 (x ^ i * y ^ j) = -((a * i + b * j : ℕ) : ℤ) := by
    intro i j
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), P.v182947 hM hx0,
      P.v182947 hM hy0, hIs.pole.1, hIs.pole.2]
    push_cast
    ring
  have w680081 : ∀ m ∈ w891010 a b t, x ^ m.1 * y ^ m.2 ∈ w169090 k E := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    refine w157165 _ (fun Q hQ => ?_) (Or.inr ?_)
    · have e : x ^ m.1 * y ^ m.2 = MvPolynomial.aeval ![x, y]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1 * MvPolynomial.X 1 ^ m.2) := by simp
      rw [e]
      refine w849166 hL Q ![x, y] (fun i => ?_) _
      fin_cases i
      · exact (hIs.reg Q hQ).1
      · exact (hIs.reg Q hQ).2
    · rw [w930487]
      have : a * m.1 + b * m.2 ≤ a * t := hm'
      omega
  have w787920 : ∀ p ∈ Z, hf p ∈ w169090 k E := by
    intro p hp
    refine w157165 _ (w570106 p hp) ?_
    by_cases h0 : hf p = 0
    · exact Or.inl h0
    · right
      have h1 : (P.v121985 (hf p)).natAbs ≤ t := by
        rw [ht]
        have := Finset.single_le_sum (f := fun p => (P.v121985 (hf p)).natAbs)
          (fun _ _ => Nat.zero_le _) hp
        omega
      omega
  let w : (w891010 a b t) ⊕ Z → w169090 k E := fun i => match i with
    | Sum.inl m => ⟨x ^ m.1.1 * y ^ m.1.2, w680081 m.1 m.2⟩
    | Sum.inr p => ⟨hf p.1, w787920 p.1 p.2⟩
  have w138024 : LinearIndependent k fun m : w891010 a b t => x ^ m.1.1 * y ^ m.1.2 := by
    refine w835019 hL P _ (fun m => mul_ne_zero (pow_ne_zero _ hx0)
      (pow_ne_zero _ hy0)) ?_
    rintro ⟨⟨i, j⟩, hm⟩ ⟨⟨i', j'⟩, hm'⟩ h
    simp only [w930487, neg_inj, Nat.cast_inj] at h
    have hj := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
    have hj' := (Finset.mem_product.mp (Finset.mem_filter.mp hm').1).2
    obtain ⟨h1, h2⟩ := w689208 hab (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h
    subst h1 h2
    rfl
  have hind : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hβ : ∀ q : Z, g (Sum.inr q) = 0 := by
      intro q
      obtain ⟨lam, hk, hz, ho⟩ := w605702 q.1 q.2 E hE
      have h := congrArg lam hg
      rw [map_add, map_sum, map_sum, map_zero] at h
      have h1 : ∑ m : w891010 a b t, lam (g (Sum.inl m) • w (Sum.inl m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_smul, hk _ ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1.1 * MvPolynomial.X 1 ^ m.1.2,
          by simp [w]⟩,
          smul_zero]
      have h2 : ∑ p : Z, lam (g (Sum.inr p) • w (Sum.inr p)) = g (Sum.inr q) := by
        rw [Finset.sum_eq_single q]
        · rw [map_smul, ho _ fun Q hQ => ?_, smul_eq_mul, mul_one]
          have := hf1 q.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQ] using this
        · intro p _ hpq
          rw [map_smul, hz _ fun Q hQ => ?_, smul_zero]
          have hQp : Q ∉ S p.1 := fun h' => hpq (Subtype.ext (hdisj p.1 p.2 q.1 q.2 Q h' hQ))
          have := hf1 p.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQp] using this
        · simp
      rw [h1, h2, zero_add] at h
      exact h
    have hα : ∀ m : w891010 a b t, g (Sum.inl m) = 0 := by
      have h0 : ∑ m : w891010 a b t, g (Sum.inl m) • (x ^ m.1.1 * y ^ m.1.2) = 0 := by
        have h := congrArg (fun u : w169090 k E => (u : F)) hg
        simpa [hβ, w] using h
      exact Fintype.linearIndependent_iff.mp w138024 _ h0
    rintro (m | q)
    · exact hα m
    · exact hβ q
  have := hL.w581873 k F E
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  have w227885 := hL.w556807 k F E (by rw [w795580]; push_cast; omega)
  rw [w795580] at w227885
  have w725415 := w432622 (a := a) (b := b) (t := t) (by omega) (by omega) hab (by omega)
  generalize (a - 1) * (b - 1) = D at w725415 ⊢
  generalize a * t = n at w725415 w227885 hcard ⊢
  omega

end w439130.w902588.w647378
