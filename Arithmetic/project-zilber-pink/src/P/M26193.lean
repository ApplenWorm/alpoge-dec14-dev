import Mathlib
import P.M24674
import P.M72770
import P.M93317

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.E

namespace w852330

open MvPolynomial w733392.G

theorem w797177 (p : MvPolynomial (Fin 10) ℤ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 10 := by
  classical
  have h := Finset.card_le_card_of_injOn
    (fun d : Fin 10 →₀ ℕ => fun i : Fin 10 => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
    (s := p.support) (t := Finset.univ) (fun _ _ => by simp) ?_
  · simpa [Finset.card_univ, Fintype.card_fun] using h
  · intro d hd d' hd' w223204
    ext i
    have := congrFun w223204 i
    simp only [Fin.mk.injEq] at this
    have h1 : d i ≤ D :=
      le_trans (w688363.w414804 d i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd)) hp)
    have h2 : d' i ≤ D :=
      le_trans (w688363.w414804 d' i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd')) hp)
    omega

theorem w810371 (p : MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : ∀ mon, |p.coeff mon| ≤ (B : ℤ)) :
    w061632 p ≤ p.support.card * B := by
  unfold w061632
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun d _ => ?_
  have := hB d
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem w620557 (δ n c : ℕ) (hc : c ≤ δ) : c * δ ^ n ≤ δ ^ (n + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ hc

theorem w074027 (δ : ℕ) (hδ : 1 ≤ δ) {a b : ℕ} (h : a ≤ b) : δ ^ a ≤ δ ^ b :=
  Nat.pow_le_pow_right hδ h

theorem w003020 (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    (δ ^ 14 * 3 + 1) * 10 + w802810 z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * w957363 δ) + w802810 z δ 3) ≤
      δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have p1 : ∀ n, 1 ≤ δ ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  have hk : w957363 δ ≤ δ ^ 14 := by
    unfold w957363 w687699
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have w147580 : 4 * δ ^ 14 ≤ δ ^ 15 := w620557 δ 14 4 (by omega)
  have hA2 : w957363 δ * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have w427030 : (w957363 δ * 3 + 1) ^ z ≤ δ ^ 150 :=
    calc (w957363 δ * 3 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left hA2 z
      _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (p1 15) hz
      _ = δ ^ 150 := by rw [← pow_mul]
  have w848249 : w957363 δ + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have w133273 : (w957363 δ * 3 + 1) ^ z * (w957363 δ + 1) ≤ δ ^ 165 :=
    calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul w427030 w848249
      _ = δ ^ 165 := by rw [← pow_add]
  have w988088 : δ ^ 14 * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have w281000 : 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ δ ^ 151 :=
    calc 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ 10 * (δ ^ 15) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w988088 10)
      _ = 10 * δ ^ 150 := by rw [← pow_mul]
      _ ≤ δ ^ 151 := w620557 δ 150 10 (by omega)
  have w070485 : w802810 z δ 3 ≤ δ ^ 166 := by
    unfold w802810
    have a := w074027 δ h1 (show 151 ≤ 165 by norm_num)
    have b : 2 * δ ^ 165 ≤ δ ^ 166 := w620557 δ 165 2 (by omega)
    omega
  have w877520 : δ ^ 2 * 3 + 3 ≤ δ ^ 3 := by
    have := p1 2
    have : 6 * δ ^ 2 ≤ δ ^ 3 := w620557 δ 2 6 (by omega)
    omega
  have w916578 : (δ ^ 2 * 3 + 3) * w957363 δ ≤ δ ^ 17 :=
    calc _ ≤ δ ^ 3 * δ ^ 14 := Nat.mul_le_mul w877520 hk
      _ = δ ^ 17 := by rw [← pow_add]
  have hS : 2 * ((δ ^ 2 * 3 + 3) * w957363 δ) + w802810 z δ 3 ≤ δ ^ 167 := by
    have a := w074027 δ h1 (show 17 ≤ 166 by norm_num)
    have b : 3 * δ ^ 166 ≤ δ ^ 167 := w620557 δ 166 3 (by omega)
    omega
  have hE : w802810 z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * w957363 δ) + w802810 z δ 3) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul w070485 hS
      _ = δ ^ 333 := by rw [← pow_add]
  have hD : (δ ^ 14 * 3 + 1) * 10 ≤ δ ^ 16 := by
    have : 10 * δ ^ 15 ≤ δ ^ 16 := w620557 δ 15 10 (by omega)
    have := w988088
    nlinarith
  have a := w074027 δ h1 (show 16 ≤ 333 by norm_num)
  have b : 2 * δ ^ 333 ≤ δ ^ 334 := w620557 δ 333 2 (by omega)
  have c := w074027 δ h1 (show 334 ≤ 20000 by norm_num)
  omega

theorem w275103 : w575353 ℤ = C 2 * (X 0 * X 0 * X 1) + (C (-2) * (X 0 * X 1) + C (-1)) := by
  unfold w575353 w545725 w192082
  simp only [map_neg, map_ofNat, map_one]
  ring

theorem w117332 {σ : Type} (i : σ) : w061632 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, w688363.w594352]; rfl

theorem w415960 : w061632 (w575353 ℤ) ≤ 5 := by
  rw [w275103]
  have hX : ∀ i : Fin 5, w061632 (X i : MvPolynomial (Fin 5) ℤ) ≤ 1 := fun i => (w117332 i).le
  have m1 : w061632 (X 0 * X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 := by
    refine le_trans (w688363.w311333 _ _) ?_
    refine le_trans (Nat.mul_le_mul (le_trans (w688363.w311333 _ _)
      (Nat.mul_le_mul (hX 0) (hX 0))) (hX 1)) (by norm_num)
  have w066881 : w061632 (X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 :=
    le_trans (w688363.w311333 _ _) (le_trans (Nat.mul_le_mul (hX 0) (hX 1)) (by norm_num))
  refine le_trans (w688363.w932969 _ _) ?_
  refine le_trans (Nat.add_le_add (w688363.w311333 _ _) (w688363.w932969 _ _)) ?_
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul (le_of_eq (w688363.w249352 _)) m1)
    (Nat.add_le_add (w688363.w311333 _ _) (le_of_eq (w688363.w249352 _)))) ?_
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul (le_of_eq (w688363.w249352 _)) w066881) _) _) ?_
  norm_num

theorem w873856 : (w575353 ℤ).totalDegree ≤ 3 := by
  rw [w275103]
  refine le_trans (totalDegree_add _ _) (max_le ?_ (le_trans (totalDegree_add _ _) (max_le ?_ ?_)))
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
    simp [totalDegree_X]
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    simp [totalDegree_X]
  · simp

end w852330

open MvPolynomial w733392.G w852330 in
theorem w834922 (h5 : w873100) : w481180 := by
  classical
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hst w505940 w871030 _ _ η hgen
  obtain ⟨hz, w159769, hx, w631905, hm⟩ := hst
  have hdesc : ∀ G : MvPolynomial (Fin 10) ℤ, aeval η G = 0 → aeval ξ G = 0 := fun G h => by
    have := hgen.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G) (by rwa [aeval_map_algebraMap])
    rwa [aeval_map_algebraMap] at this
  have w323894 : (fun i : Fin 5 => aeval ξ (lam (Fin.castAdd 5 i))) = y := by
    funext i; rw [hx]; exact Fin.append_left y q i
  have w401847 : (fun i : Fin 5 => aeval ξ (lam (Fin.natAdd 5 i))) = q := by
    funext i; rw [hx]; exact Fin.append_right y q i
  have key : ∀ V : MvPolynomial (Fin 10) ℤ, V.totalDegree ≤ 3 → w061632 V ≤ 2 ^ (δ ^ 2 * 3 + 3) →
      aeval ξ V = 0 → aeval η V = 0 := by
    intro V w553822 w869904 w485426
    by_contra w442535
    obtain ⟨b, w055743, hb, hsum⟩ := h5 F w871030 z δ 3 (δ ^ 2 * 3 + 3) ξ m η V hz hδ (by norm_num)
      (by omega) w631905 hgen w553822 w869904 w442535
    have h1 : aeval η (∑ i : Fin (w957363 δ + 1), b i * V ^ (i : ℕ)) = 0 := by
      rw [map_sum]; simpa only [map_mul, map_pow] using hsum
    have h2 := hdesc _ h1
    rw [map_sum, Fin.sum_univ_succ] at h2
    simp only [map_mul, map_pow, w485426, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero] at h2
    refine w505940 (b 0) w055743 (hb 0).1 ⟨?_, ?_⟩ h2
    · unfold v821188
      exact le_trans (hb 0).2.1 (le_trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (show 14 ≤ 19999 by norm_num)))
        (by rw [mul_comm]; exact w620557 δ 19999 3 (by omega)))
    · have hc := w797177 (b 0) (δ ^ 14 * 3) (hb 0).2.1
      have hn := w810371 (b 0) _ (hb 0).2.2
      have he := w003020 z δ hz hδ
      unfold w198710 at hn
      unfold v821188
      have w462571 : (δ ^ 14 * 3 + 1) ^ 10 ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 10
      calc w061632 (b 0) ≤ (δ ^ 14 * 3 + 1) ^ 10 * 2 ^ (w802810 z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * w957363 δ) + w802810 z δ 3)) :=
            le_trans hn (Nat.mul_le_mul_right _ hc)
        _ ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) * 2 ^ (w802810 z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * w957363 δ) + w802810 z δ 3)) := Nat.mul_le_mul_right _ w462571
        _ ≤ 2 ^ (δ ^ 20000) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) he
  have hbound : ∀ P : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, ∃ j, P i = lam j) →
      (bind₁ P (w575353 ℤ)).totalDegree ≤ 3 ∧ w061632 (bind₁ P (w575353 ℤ)) ≤ 2 ^ (δ ^ 2 * 3 + 3) := by
    intro P hP
    have w795580 : ∀ i, (P i).totalDegree ≤ 1 := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (w159769.1 j).1.totalDegree_le
    have w254702 : ∀ i, w061632 (P i) ≤ 2 ^ (δ ^ 2) := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (w159769.1 j).2
    obtain ⟨hs1, w344415⟩ := w836432 (Fin 5) (Fin 10) (w575353 ℤ) P
    refine ⟨le_trans (w344415 w795580) w873856, le_trans (hs1 _ Nat.one_le_two_pow w254702) ?_⟩
    calc w061632 (w575353 ℤ) * (2 ^ (δ ^ 2)) ^ (w575353 ℤ).totalDegree ≤ 8 * (2 ^ (δ ^ 2)) ^ 3 :=
          Nat.mul_le_mul (le_trans w415960 (by norm_num))
            (Nat.pow_le_pow_right Nat.one_le_two_pow w873856)
      _ = 2 ^ (δ ^ 2 * 3 + 3) := by rw [← pow_mul]; ring
  have hyr : aeval (w140923 lam η) (w575353 ℤ) = 0 := by
    obtain ⟨w110546, hn1⟩ := hbound (fun i => lam (Fin.castAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ w110546 hn1 (by rw [aeval_bind₁, w323894]; exact hy.1)
    rwa [aeval_bind₁] at this
  have hqr : aeval (w656543 lam η) (w575353 ℤ) = 0 := by
    obtain ⟨w110546, hn1⟩ := hbound (fun i => lam (Fin.natAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ w110546 hn1 (by rw [aeval_bind₁, w401847]; exact hq.1)
    rwa [aeval_bind₁] at this
  refine ⟨hyr, hqr, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : aeval η (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) = 0 := by
      rw [map_sub]; exact h0
    have h2 := hdesc _ h1
    rw [map_sub, hx, hx] at h2
    apply ht
    have e1 : w178212 y q (Fin.natAdd 5 (0 : Fin 5)) = q 0 := Fin.append_right y q 0
    have e2 : w178212 y q (Fin.castAdd 5 (0 : Fin 5)) = y 0 := Fin.append_left y q 0
    rw [← e1, ← e2]; exact h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.castAdd 5 i)) (v601280 ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, w323894] at h2
    exact hy.2 h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.natAdd 5 i)) (v601280 ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, w401847] at h2
    exact hq.2 h2
  · intro h0
    have h2 := hdesc _ h0
    unfold v774328 at h2
    rw [map_prod] at h2
    exact (Finset.prod_ne_zero_iff.mpr fun j hj => (hm j (Finset.mem_filter.mp hj).2).2) h2

end w733392.E
