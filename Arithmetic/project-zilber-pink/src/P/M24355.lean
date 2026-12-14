import Mathlib
import P.M55075

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w704895

open MvPolynomial

noncomputable section

section w711835

variable {w871030 : Type*} [Field w871030] [CharZero w871030] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
theorem w688963 (φ : R →+* w871030) (η : Fin 10 → w871030) (δ : Derivation ℚ w871030 w871030)
    (hφ : ∀ r, δ (φ r) = 0) (G : MvPolynomial (Fin 10) R) :
    δ (eval₂ φ η G) = ∑ m, eval₂ φ η (pderiv m G) * δ (η m) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    rw [Finset.sum_congr rfl (fun m _ => by rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, add_mul])]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ m, eval₂ φ η p * eval₂ φ η (pderiv m (X k)) * δ (η m) = eval₂ φ η p * δ (η k) := by
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [pderiv_X_of_ne hb.symm]; simp) (by simp)]
      simp
    rw [h2]
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => by ring)

omit [IsDomain R] [CharZero R] in
theorem w207910 (S : Finset (Fin 10)) (G : MvPolynomial (Fin 10) R)
    (hS : ∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) (m : Fin 10) (hm : m ∉ S) : pderiv m G = 0 := by
  ext α
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : G.coeff (α + Finsupp.single m 1) = 0
  · rw [h, zero_mul]
  · have := hS _ h m hm
    simp at this

theorem w918736 (φ : R →+* w871030) (η : Fin 10 → w871030) (S : Finset (Fin 10)) (δ : Fin 10 → Derivation ℚ w871030 w871030)
    (hφ : ∀ j ∈ S, ∀ r, δ j (φ r) = 0)
    (hη : ∀ j ∈ S, ∀ m ∈ S, δ j (η m) = if m = j then 1 else 0) :
    ∀ (n : ℕ) (G : MvPolynomial (Fin 10) R), G.totalDegree < n → G ≠ 0 →
      (∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) → eval₂ φ η G = 0 →
        ∃ α, G.coeff α ≠ 0 ∧ φ (G.coeff α) = 0 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ n ih =>
    intro G w795580 hG hS w000881
    by_cases hj : ∃ j ∈ S, pderiv j G ≠ 0
    · obtain ⟨j, w839087, hj0⟩ := hj
      have hsupp : ∀ α, (pderiv j G).coeff α ≠ 0 → G.coeff (α + Finsupp.single j 1) ≠ 0 := by
        intro α h h'
        rw [coeff_pderiv, h', zero_mul] at h
        exact h rfl
      have w237745 : (pderiv j G).totalDegree < n := by
        obtain ⟨α0, hα0⟩ : ∃ α, (pderiv j G).coeff α ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hj0 (MvPolynomial.ext _ _ (fun α => by rw [hc α, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]))
        have key : ∀ α, (pderiv j G).coeff α ≠ 0 → (α.sum fun _ e => e) < n := by
          intro α hα
          have h1 := le_totalDegree (mem_support_iff.mpr (hsupp α hα))
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
          omega
        have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (key α0 hα0)
        unfold totalDegree
        rw [Finset.sup_lt_iff (by simpa using hn)]
        intro α hα
        exact key α (mem_support_iff.mp hα)
      have hS' : ∀ α, (pderiv j G).coeff α ≠ 0 → ∀ m ∉ S, α m = 0 := by
        intro α hα m hm
        have := hS _ (hsupp α hα) m hm
        simp only [Finsupp.add_apply] at this
        omega
      have w597734 : eval₂ φ η (pderiv j G) = 0 := by
        have h1 := w688963 φ η (δ j) (hφ j w839087) G
        rw [w000881, Derivation.map_zero, Finset.sum_eq_single j] at h1
        · rw [hη j w839087 j w839087, if_pos rfl, mul_one] at h1
          exact h1.symm
        · intro b _ hb
          by_cases w418262 : b ∈ S
          · rw [hη j w839087 b w418262, if_neg hb, mul_zero]
          · rw [w207910 S G hS b w418262, eval₂_zero, zero_mul]
        · simp
      obtain ⟨α, hα, w590017⟩ := ih _ w237745 hj0 hS' w597734
      refine ⟨α + Finsupp.single j 1, hsupp α hα, ?_⟩
      rw [coeff_pderiv, map_mul] at w590017
      rcases mul_eq_zero.mp w590017 with h | h
      · exact h
      · exfalso
        rw [map_add, map_natCast, map_one] at h
        exact (Nat.cast_add_one_ne_zero (α j)) h
    · push Not at hj
      have w579418 : ∀ α, G.coeff α ≠ 0 → α = 0 := by
        intro α hα
        ext m
        by_cases hm : m ∈ S
        · by_contra w713276
          simp only [Finsupp.coe_zero, Pi.zero_apply] at w713276
          have h1 : (pderiv m G).coeff (α - Finsupp.single m 1) ≠ 0 := by
            rw [coeff_pderiv]
            have hle : Finsupp.single m 1 ≤ α :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr w713276)
            rw [tsub_add_cancel_of_le hle]
            refine mul_ne_zero hα ?_
            have hm1 : (α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 = α m := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            rw [show (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m : ℕ) : R) + 1 =
                (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 : ℕ) : R) by push_cast; ring, hm1]
            exact_mod_cast w713276
          rw [hj m hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
          exact h1 rfl
        · simpa using hS α hα m hm
      have h0 : G.coeff 0 ≠ 0 := by
        by_contra hc
        apply hG
        ext α
        by_cases hα : G.coeff α = 0
        · rw [hα, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [w579418 α hα] at hα; exact absurd hc hα
      refine ⟨0, h0, ?_⟩
      rw [eval₂_eq, Finset.sum_eq_single 0] at w000881
      · simpa using w000881
      · intro b hb w055743
        exact absurd (w579418 b (mem_support_iff.mp hb)) w055743
      · intro h; exact absurd (mem_support_iff.mpr h0) h

end w711835

end

end w733392.M.w704895

namespace w733392.M.w704895

open MvPolynomial

noncomputable section

section Chain

variable {w871030 : Type*} [Field w871030] [CharZero w871030]

theorem w194554 (d : Derivation ℚ w871030 w871030) (w580876 : Fin 5 → w871030)
    (hd : ∀ k, d (w580876 k) = d (w580876 0) * aeval w580876 (D ℚ (X k))) (B : w550267 ℚ) :
    d (aeval w580876 B) = d (w580876 0) * aeval w580876 (D ℚ B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hd k, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    ring

theorem w909688 (w580876 : Fin 5 → w871030) : aeval w580876 (D ℚ (X 0)) = 1 := by
  simp [D, e, w511031, w234395, w545725, w192082, w689860, w987438, w891027, pderiv_X]

theorem w771290 (w580876 : Fin 5 → w871030) : aeval w580876 (D ℚ (X 1)) = -(2 * w580876 1 ^ 2 * (2 * w580876 0 - 1)) := by
  simp [D, e, w511031, w234395, w545725, w192082, w689860, w987438, w891027, pderiv_X]

theorem w865468 (w580876 : Fin 5 → w871030) (k : Fin 5) : aeval w580876 (D ℚ (X k)) = aeval w580876 (D ℤ (X k)) := by
  fin_cases k <;> simp [D, e, w511031, w234395, w545725, w192082, w689860, w987438, w891027, pderiv_X]

theorem w055373 (d : Derivation ℚ w871030 w871030) (w580876 : Fin 5 → w871030) (h : aeval w580876 (w575353 ℤ) = 0) :
    d (w580876 1) = d (w580876 0) * (-(2 * w580876 1 ^ 2 * (2 * w580876 0 - 1))) := by
  have h1 : 2 * w580876 0 * (w580876 0 - 1) * w580876 1 - 1 = 0 := by simpa [w575353, w545725, w192082] using h
  have d2 : d (2 : w871030) = 0 := by
    have := d.map_natCast 2
    simpa using this
  have h2 := congrArg d h1
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_zero, d2] at h2
  linear_combination w580876 1 * h2 - d (w580876 1) * h1

theorem w141315 (d : Derivation ℚ w871030 w871030) (w580876 : Fin 5 → w871030) (hr : aeval w580876 (w575353 ℤ) = 0)
    (hn : w224396 d w580876 0) : ∀ k, d (w580876 k) = d (w580876 0) * aeval w580876 (D ℚ (X k)) := by
  intro k
  fin_cases k
  · simp [w909688]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [w055373 d w580876 hr, w771290]
  · have := hn 0
    rw [w865468]
    simpa [w645909] using this
  · have := hn 1
    rw [w865468]
    simpa [w645909] using this
  · have := hn 2
    rw [w865468]
    simpa [w645909] using this

theorem w625574 (d : Derivation ℚ w871030 w871030) (w580876 : Fin 5 → w871030)
    (hd : ∀ k, d (w580876 k) = d (w580876 0) * aeval w580876 (D ℚ (X k))) (w579870 : d (w580876 0) ≠ 0) (B : w550267 ℚ)
    (hB : aeval w580876 B = 0) : ∀ j, aeval w580876 ((D ℚ)^[j] B) = 0 := by
  intro j
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := w194554 d w580876 hd ((D ℚ)^[j] B)
    rw [ih, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left w579870

theorem w027180 (d : Derivation ℚ w871030 w871030) (u : Fin 2 → w871030) (hu : ∀ b, d (u b) = 0)
    (r : MvPolynomial (Fin 2) ℚ) : d (aeval u r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hu k, mul_zero, mul_zero,
      add_zero]

theorem transfer {F : Type*} [Field F] [CharZero F] (y q : Fin 5 → F) (ξ : Fin 10 → F)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030)
    (hx : ∀ i, aeval ξ (lam i) = w733392.E.w178212 y q i)
    (hG : ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0) (B : w550267 ℚ)
    (hB : aeval (w733392.E.w140923 lam η) B = 0) : aeval y B = 0 := by
  set L : Fin 5 → MvPolynomial (Fin 10) ℚ := fun k => map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 k))
  have e1 : aeval (w733392.E.w140923 lam η) B = aeval η (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval η (L k)) = w733392.E.w140923 lam η := by
      funext k
      simp only [L, w733392.E.w140923, aeval_map_algebraMap]
    rw [this]
  have e2 : aeval y B = aeval ξ (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval ξ (L k)) = y := by
      funext k
      simp only [L, aeval_map_algebraMap, hx, w733392.E.w178212, Fin.append_left]
    rw [this]
  rw [e2]
  exact hG _ (e1 ▸ hB)

end Chain

end

end w733392.M.w704895

namespace w733392.M.w704895

open MvPolynomial w733392.E w733392.G

noncomputable section

section Rel

theorem w765631 {j : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (h : w813283 j p) :
    w813283 j (map (algebraMap ℤ ℚ) p) := by
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hsupp : (map (algebraMap ℤ ℚ) p).support = p.support := support_map_of_injective p hinj
  have w795580 : (map (algebraMap ℤ ℚ) p).totalDegree = p.totalDegree := by
    unfold totalDegree; rw [hsupp]
  obtain ⟨⟨w573381, hc⟩, hpos⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_of_injective _ hinj]; exact w573381
  · rw [w795580, coeff_map]
    intro h0
    apply hc
    exact hinj (by rw [h0, map_zero])
  · rw [w795580]; exact hpos

theorem w955726 (p : MvPolynomial (Fin 10) ℤ) :
    (map (algebraMap ℤ ℚ) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

def w521034 (z' w219224 : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (w219224 + 1)) : Fin 10 →₀ ℕ :=
  ∑ k : Fin z', Finsupp.single (⟨k.val, by omega⟩ : Fin 10) (ι (Sum.inr k)).val

def w947968 {z' w219224 : ℕ} (ι : Fin 2 ⊕ Fin z' → Fin (w219224 + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (ι (Sum.inl 0)).val + Finsupp.single 1 (ι (Sum.inl 1)).val

theorem w788799 (z' w219224 : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (w219224 + 1)) (k : Fin z') :
    w521034 z' w219224 hz ι ⟨k.val, by omega⟩ = (ι (Sum.inr k)).val := by
  unfold w521034
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h
    apply hb
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · simp

theorem w983333 (z' w219224 : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (w219224 + 1)) (m : Fin 10)
    (hm : z' ≤ m.val) : w521034 z' w219224 hz ι m = 0 := by
  unfold w521034
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [Finsupp.single_apply, if_neg]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem w412181 (z' w219224 : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (w219224 + 1)) :
    ((w521034 z' w219224 hz ι).sum fun _ e => e) ≤ z' * w219224 := by
  unfold w521034
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index]
  calc ∑ k : Fin z', (ι (Sum.inr k)).val ≤ ∑ _k : Fin z', w219224 :=
        Finset.sum_le_sum (fun k _ => Nat.lt_succ_iff.mp (ι (Sum.inr k)).isLt)
    _ = z' * w219224 := by simp

theorem w586511 {z' w219224 : ℕ} (hz : z' ≤ 9) (ι ι' : Fin 2 ⊕ Fin z' → Fin (w219224 + 1))
    (h1 : w521034 z' w219224 hz ι = w521034 z' w219224 hz ι') (h2 : w947968 ι = w947968 ι') : ι = ι' := by
  funext c
  rcases c with b | k
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f b) h2
    fin_cases b <;> simp [w947968] at this <;> exact Fin.ext this
  · have := congrArg (fun f : Fin 10 →₀ ℕ => f ⟨k.val, by omega⟩) h1
    simp only [w788799] at this
    exact Fin.ext this

theorem w629382 (z' δ P : ℕ) (hz : z' ≤ 9) (hδ : 1 ≤ δ) (hP : P ≤ δ ^ 10) :
    1 * P * ((z' + 2) * w957363 δ + 0 * 1 + 1) ^ (z' + 1) < (w957363 δ + 1) ^ (2 + z') := by
  set w219224 := w957363 δ with w058584
  have hk : w219224 = 11 ^ 10 * δ ^ 10 := by rw [w058584]; unfold w957363 w687699; rfl
  have h1 : (z' + 2) * w219224 + 0 * 1 + 1 ≤ (z' + 2) * (w219224 + 1) := by nlinarith
  have h2 : (z' + 2) ^ (z' + 1) ≤ 11 ^ 10 :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc 1 * P * ((z' + 2) * w219224 + 0 * 1 + 1) ^ (z' + 1)
      ≤ δ ^ 10 * ((z' + 2) * (w219224 + 1)) ^ (z' + 1) := by
        rw [one_mul]; exact Nat.mul_le_mul hP (Nat.pow_le_pow_left h1 _)
    _ = δ ^ 10 * (z' + 2) ^ (z' + 1) * (w219224 + 1) ^ (z' + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ δ ^ 10 * 11 ^ 10 * (w219224 + 1) ^ (z' + 1) := by gcongr
    _ = w219224 * (w219224 + 1) ^ (z' + 1) := by rw [hk]; ring
    _ < (w219224 + 1) * (w219224 + 1) ^ (z' + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (w219224 + 1) ^ (2 + z') := by ring

variable {w871030 : Type*} [Field w871030] [CharZero w871030]

theorem w315432 (w370334 : w711892) (z' δ : ℕ) (hz : z' ≤ 9) (w840034 : 1024 ≤ δ)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (w631905 : w279396 (z' + 1) δ m)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (w605702 : ∀ i, (lam i).IsHomogeneous 1)
    (η : Fin 10 → w871030) (hm0 : ∀ j : Fin 10, z' + 1 ≤ j.val → aeval η (m j) = 0) (i : Fin 5) :
    ∃ G : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ), G ≠ 0 ∧
      (∀ α, G.coeff α ≠ 0 → ∀ m' : Fin 10, z' ≤ m'.val → α m' = 0) ∧
      (∀ α, (G.coeff α).totalDegree ≤ 2 * w957363 δ) ∧
      eval₂ (aeval (![w140923 lam η 0, w140923 lam η i] : Fin 2 → w871030)).toRingHom η G = 0 := by
  set w219224 := w957363 δ
  set I := Fin 2 ⊕ Fin z' → Fin (w219224 + 1)
  set w763331 : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 0))
  set w670450 : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 i))
  let Ψ : I → MvPolynomial (Fin 10) ℚ := fun ι =>
    w763331 ^ (ι (Sum.inl 0)).val * w670450 ^ (ι (Sum.inl 1)).val * monomial (w521034 z' w219224 hz ι) 1
  let Rel : Fin 10 → Polynomial (MvPolynomial (Fin 10) ℚ) := fun j =>
    Polynomial.C (map (algebraMap ℤ ℚ) (m j))
  have hL : ∀ i', (map (algebraMap ℤ ℚ) (lam i')).totalDegree ≤ 1 := fun i' =>
    le_trans (w955726 _) (w605702 i').totalDegree_le
  have w544836 : ∀ ι, (Ψ ι).totalDegree ≤ (z' + 2) * w219224 := by
    intro ι
    have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
    have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
    have a3 := w412181 z' w219224 hz ι
    calc (Ψ ι).totalDegree
        ≤ (w763331 ^ (ι (Sum.inl 0)).val).totalDegree + (w670450 ^ (ι (Sum.inl 1)).val).totalDegree +
            (monomial (w521034 z' w219224 hz ι) (1 : ℚ)).totalDegree :=
          le_trans (totalDegree_mul _ _) (Nat.add_le_add_right (totalDegree_mul _ _) _)
      _ ≤ (ι (Sum.inl 0)).val * 1 + (ι (Sum.inl 1)).val * 1 + ((w521034 z' w219224 hz ι).sum fun _ e => e) := by
          gcongr
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact totalDegree_monomial_le _ _
      _ ≤ (z' + 2) * w219224 := by nlinarith
  have hP : (∏ j ∈ w534134 (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree) ≤ δ ^ 10 := by
    calc (∏ j ∈ w534134 (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree)
        ≤ δ ^ (w534134 (n := 10) (z' + 1)).card := by
          apply Finset.prod_le_pow_card
          intro j hj
          have hj' : z' + 1 ≤ j.val := by simpa [w534134] using hj
          simp only [Rel, Polynomial.coeff_C_zero]
          exact le_trans (w955726 _) (w631905 j hj').2.1
      _ ≤ δ ^ 10 := by
          apply Nat.pow_le_pow_right (by omega)
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hcard : Fintype.card I = (w219224 + 1) ^ (2 + z') := by
    simp [I, Fintype.card_sum]
  obtain ⟨v, w573381, A, -, hA⟩ := w370334 10 (z' + 1) 1 0 ((z' + 2) * w219224) Rel I Ψ
    (fun j hj => by simpa [Rel] using w765631 (w631905 j hj).1)
    (fun j _ i' hi' => by
      simp only [Rel, Polynomial.coeff_C, if_neg (show i' ≠ 0 by omega), totalDegree_zero]
      exact Nat.zero_le _)
    w544836
    (by rw [hcard]; exact w629382 z' δ _ hz (by omega) hP)
  have w671926 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C, sub_eq_zero] at w671926
  have w579418 : aeval η (∑ ι, v ι • Ψ ι) = 0 := by
    rw [w671926, map_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : z' + 1 ≤ j.val := by simpa [w534134] using hj
    rw [map_mul, aeval_map_algebraMap, hm0 j hj', mul_zero]
  let w718346 : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ) :=
    ∑ ι, monomial (w521034 z' w219224 hz ι) (monomial (w947968 ι) (v ι))
  have hcoeff : ∀ α, w718346.coeff α =
      ∑ ι, if w521034 z' w219224 hz ι = α then monomial (w947968 ι) (v ι) else 0 := by
    intro α
    simp only [w718346, coeff_sum, coeff_monomial]
  refine ⟨w718346, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w994948, w886568⟩ := Function.ne_iff.mp w573381
    intro hG
    have h := congrArg (fun G => (G.coeff (w521034 z' w219224 hz w994948)).coeff (w947968 w994948)) hG
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [hcoeff, coeff_sum, Finset.sum_eq_single w994948] at h
    · simp at h; exact w886568 h
    · intro b _ hb
      by_cases h1 : w521034 z' w219224 hz b = w521034 z' w219224 hz w994948
      · rw [if_pos h1, coeff_monomial, if_neg]
        exact fun h2 => hb (w586511 hz b w994948 h1 h2)
      · rw [if_neg h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  · intro α hα m' hm'
    rw [hcoeff] at hα
    obtain ⟨ι, -, hι⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    by_cases h1 : w521034 z' w219224 hz ι = α
    · rw [← h1]; exact w983333 z' w219224 hz ι m' hm'
    · rw [if_neg h1] at hι; exact absurd rfl hι
  · intro α
    rw [hcoeff]
    unfold totalDegree
    apply Finset.sup_le
    intro s hs
    obtain ⟨ι, -, hι⟩ := Finset.mem_biUnion.mp (support_sum hs)
    by_cases h1 : w521034 z' w219224 hz ι = α
    · rw [if_pos h1] at hι
      have := support_monomial_subset hι
      rw [Finset.mem_singleton] at this
      subst this
      have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
      have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
      simp only [w947968]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega
    · rw [if_neg h1] at hι; simp at hι
  · rw [← coe_eval₂Hom, map_sum]
    rw [map_sum] at w579418
    rw [← w579418]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [coe_eval₂Hom, eval₂_monomial]
    change aeval (![w140923 lam η 0, w140923 lam η i] : Fin 2 → w871030) (monomial (w947968 ι) (v ι)) * _ = _
    rw [aeval_monomial]
    simp only [w947968]
    rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [Ψ, w763331, w670450, map_mul, map_pow, aeval_map_algebraMap, aeval_monomial, map_one,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, w140923, Algebra.smul_def, AlgHom.commutes]
    ring

end Rel

end

end w733392.M.w704895

namespace w733392.M.w704895

theorem w238294 (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * w733392.E.w957363 δ ≤ δ ^ 14 := by
  unfold w733392.E.w957363 w733392.E.w687699
  have h4 : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
  calc 2 * (11 ^ 10 * δ ^ 10) = (2 * 11 ^ 10) * δ ^ 10 := by ring
    _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ (by norm_num at h4 ⊢; omega)
    _ = δ ^ 14 := by ring

end w733392.M.w704895

namespace w733392.M

open MvPolynomial w733392.E w733392.G

theorem w542872 (w370334 : w733392.E.w711892) : w733392.M.w882884 := by
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hz hst w871030 _ _ η d hgen hr0 w637352 w hw w959680 hN
  obtain ⟨w563695, w745081, hx, w631905, -⟩ := hst
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  set w580876 := w140923 lam η with w315725
  have hd : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, d j (w580876 k) = d j (w580876 0) * aeval w580876 (D ℚ (X k)) :=
    fun j hj => w704895.w141315 (d j) w580876 hr0 (hN j hj)
  have hwz : w.val < z' + 1 := by omega
  intro i hi
  obtain ⟨w718346, w736210, hS, w389036, w000881⟩ := w704895.w315432 w370334 z' δ (by omega) hδ m w631905 lam
    (fun i => (w745081.1 i).1) η hgen.2.2.2.1 i
  let S : Finset (Fin 10) := Finset.univ.filter (fun k => k.val < z')
  let δ' : Fin 10 → Derivation ℚ w871030 w871030 := fun j => d j - (d j (w580876 0) / d w (w580876 0)) • d w
  have w404934 : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, δ' j (w580876 k) = 0 := by
    intro j hj k
    simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rw [hd j hj k, hd w hwz k, ← mul_assoc, div_mul_cancel₀ _ w959680, sub_self]
  obtain ⟨α, hα, w590017⟩ := w704895.w918736 (aeval (![w580876 0, w580876 i] : Fin 2 → w871030)).toRingHom η S δ'
    (fun j hj r => by
      have hj' : j.val < z' := by simpa [S] using hj
      exact w704895.w027180 (δ' j) ![w580876 0, w580876 i]
        (fun b => by fin_cases b <;> simp [w404934 j (by omega)]) r)
    (fun j hj m' hm' => by
      have hj' : j.val < z' := by simpa [S] using hj
      have w272399 : m'.val < z' := by simpa [S] using hm'
      have w713276 : m' ≠ w := fun h => by rw [h] at w272399; omega
      simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [w637352 j (by omega) m' (by omega), w637352 w hwz m' (by omega), if_neg w713276, mul_zero, sub_zero])
    (w718346.totalDegree + 1) w718346 (Nat.lt_succ_self _) w736210
    (fun α h m' hm' => hS α h m' (by simpa [S] using hm')) w000881
  refine ⟨w718346.coeff α, hα, le_trans (w389036 α) (w704895.w238294 δ hδ), fun j => ?_⟩
  apply w704895.transfer y q ξ lam η hx hgen.2.2.2.2.2.2
  apply w704895.w625574 (d w) w580876 (hd w hwz) w959680
  have hc : aeval w580876 (aeval (![X 0, X i] : Fin 2 → w550267 ℚ) (w718346.coeff α)) =
      aeval (![w580876 0, w580876 i] : Fin 2 → w871030) (w718346.coeff α) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun b => aeval w580876 ((![X 0, X i] : Fin 2 → w550267 ℚ) b)) = ![w580876 0, w580876 i] := by
      funext b
      fin_cases b <;> simp
    rw [this]
  rw [hc]
  exact w590017

end w733392.M
