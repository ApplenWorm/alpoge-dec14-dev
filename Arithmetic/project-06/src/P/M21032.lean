import P.M36312

noncomputable section
namespace w439130.w906888
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def w657104 (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ ν ∈ p.support, ν.degree < m → t ≤ f ν}
  add_mem' {p q} hp hq ν hν w795580 := by
    classical
    rcases Finset.mem_union.1 (support_add hν) with h | h
    exacts [hp ν h w795580, hq ν h w795580]
  zero_mem' ν hν := by simp at hν
  smul_mem' c p hp ν hν w795580 := by
    classical
    rw [smul_eq_mul] at hν
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul c p hν)
    rw [map_add] at w795580 ⊢
    exact le_add_left (hp b hb (by omega))

private theorem w871286 (f : (Fin r →₀ ℕ) →+ ℕ) (m s t : ℕ) :
    w657104 (R := R) f m s * w657104 f m t ≤ w657104 f m (s + t) := by
  classical
  refine Ideal.mul_le.2 fun p hp q hq ν hν w795580 => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hν)
  rw [map_add] at w795580 ⊢
  exact add_le_add (hp a ha (by omega)) (hq b hb (by omega))

private theorem w623248 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    w657104 (R := R) f m t ≤ w657104 f m s :=
  fun _ hp ν hν w795580 => h.trans (hp ν hν w795580)

private theorem w084872 (f : (Fin r →₀ ℕ) →+ ℕ) (m s : ℕ) :
    ∀ n : ℕ, w657104 (R := R) f m s ^ n ≤ w657104 f m (n * s)
  | 0 => fun _ _ _ _ _ => by simp
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left (w084872 f m s n)).trans (w871286 f m _ _)

private theorem w596110 (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) :
    w657104 (R := R) Finsupp.degree m m ≤ w657104 f m t :=
  fun _ hp ν hν w795580 => absurd (hp ν hν w795580) (by omega)

private theorem w745093 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ) :
    monomial α (1 : R) ∈ w657104 f m (f α) := fun ν hν _ => by
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)]

private theorem w566730 {m : ℕ} {a b : MvPolynomial (Fin r) R} (h : w923389 m a b) :
    a - b ∈ w657104 Finsupp.degree m m :=
  fun ν hν w795580 => absurd (by rw [coeff_sub, h ν w795580, sub_self]) (mem_support_iff.1 hν)

private theorem w425928 {m : ℕ} {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    p ∈ w657104 Finsupp.degree m 1 := fun ν hν _ => by
  by_contra h0
  have w221587 : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
  subst w221587
  exact mem_support_iff.1 hν h

private theorem w898093 {m : ℕ} {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) :
    low R r m ≤ Ideal.comap (aeval Φ) (w657104 Finsupp.degree m m) := by
  have h1 : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) ≤
      Ideal.comap (aeval Φ) (w657104 (R := R) Finsupp.degree m 1) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.2 ?_
    rw [aeval_X]
    exact w425928 (hΦ i)
  refine (Ideal.pow_right_mono h1 m).trans ((Ideal.le_comap_pow _ m).trans (Ideal.comap_mono ?_))
  simpa using w084872 (R := R) Finsupp.degree m 1 m

private def w920740 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin r) R) : Prop :=
  a - monomial α 1 ∈ w657104 f m (f α + 1)

private theorem w920740.v509008 {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : w920740 f m α a) : a ∈ w657104 f m (f α) := by
  have := add_mem (w623248 f m (Nat.le_succ _) h) (w745093 f m α)
  rwa [sub_add_cancel] at this

private theorem w920740.mul {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α β : Fin r →₀ ℕ}
    {a b : MvPolynomial (Fin r) R} (ha : w920740 f m α a) (hb : w920740 f m β b) :
    w920740 f m (α + β) (a * b) := by
  have e : a * b - monomial (α + β) (1 : R) =
      (a - monomial α 1) * b + monomial α 1 * (b - monomial β 1) := by
    rw [show monomial (α + β) (1 : R) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, one_mul]]
    ring
  unfold w920740
  rw [e, map_add]
  exact add_mem
    (w623248 f m (by omega) (w871286 f m _ _ (Ideal.mul_mem_mul ha hb.v509008)))
    (w623248 f m (by omega)
      (w871286 f m _ _ (Ideal.mul_mem_mul (w745093 f m α) hb)))

private theorem w937876 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) :
    w920740 (R := R) f m 0 1 := by
  unfold w920740
  rw [← C_apply, C_1, sub_self]
  exact zero_mem _

private theorem w161059 {ι : Type} (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (s : Finset ι)
    (α : ι → Fin r →₀ ℕ) (a : ι → MvPolynomial (Fin r) R) (h : ∀ i ∈ s, w920740 f m (α i) (a i)) :
    w920740 f m (∑ i ∈ s, α i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w937876 f m
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w920740.pow {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : w920740 f m α a) (n : ℕ) :
    w920740 f m (n • α) (a ^ n) := by
  simpa [Finset.sum_const, Finset.prod_const] using
    w161059 f m (Finset.range n) (fun _ => α) (fun _ => a) fun _ _ => h

private def w313714 (i₁ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun i => if i = i₁ then 0 else 1

private theorem w800457 (i₁ : Fin r) (ν : Fin r →₀ ℕ) :
    w313714 i₁ ν + ν i₁ = ν.degree := by
  classical
  rw [w313714, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    Finset.sum_congr rfl (g := fun i => ν i) fun i hi => by
      simp [Finset.ne_of_mem_erase hi]]
  simp [add_comm]

private def w369492 (K : ℕ) (i₁ i₂ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  K • w313714 i₁ + Finsupp.applyAddHom i₂

private theorem w229554 (K : ℕ) (i₁ i₂ : Fin r) (ν : Fin r →₀ ℕ) :
    w369492 K i₁ i₂ ν = K * w313714 i₁ ν + ν i₂ := by
  simp [w369492]

private theorem w318705 (K : ℕ) (i₁ i₂ i : Fin r) :
    w369492 K i₁ i₂ (Finsupp.single i 1) =
      K * (if i = i₁ then 0 else 1) + if i = i₂ then 1 else 0 := by
  classical
  rw [w229554, w313714, Finsupp.weight_single, one_smul, Finsupp.single_apply]

private theorem w943302 {m : ℕ} {i₁ i₂ : Fin r} {ν μ : Fin r →₀ ℕ} (hν : ν.degree < m)
    (h : ¬ w636965 i₁ i₂ ν μ) : w369492 (m + 2) i₁ i₂ ν ≤ w369492 (m + 2) i₁ i₂ μ := by
  rw [w229554, w229554]
  have hν' := w800457 i₁ ν
  have hμ' := w800457 i₁ μ
  have h2 := Finsupp.le_degree i₂ ν
  unfold w636965 at h
  rcases Nat.lt_or_ge (w313714 i₁ ν) (w313714 i₁ μ) with hlt | w112245
  · have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · have he : w313714 i₁ ν = w313714 i₁ μ := by omega
    rw [he]
    omega

private theorem w451057 {m : ℕ} {i₁ i₂ : Fin r}
    {Φ G Γ : Fin r → MvPolynomial (Fin r) R}
    (h12 : i₁ ≠ i₂) (hinv : w521411 m Φ G) (hrep : v760179 m i₁ i₂ G Γ) (i : Fin r) :
    w920740 (w369492 (m + 2) i₁ i₂) m (Finsupp.single i 1) (aeval Φ (Γ i)) := by
  set f := w369492 (m + 2) i₁ i₂ with hf
  have hX : ∀ j, X j ∈ w657104 (R := R) f m (f (Finsupp.single j 1)) := fun j =>
    w745093 f m _
  have hG : ∀ j, aeval Φ (G j) - X j ∈ w657104 (R := R) Finsupp.degree m m := fun j => by
    have := (hinv.2 (X j)).1
    rw [aeval_X] at this
    exact w566730 this
  have w089497 : ∀ j t, f (Finsupp.single j 1) ≥ t → aeval Φ (G j) ∈ w657104 (R := R) f m t :=
    fun j t ht => by
      have := add_mem (w596110 f m t (hG j)) (w623248 f m ht (hX j))
      rwa [sub_add_cancel] at this
  have hS : Ideal.span (G '' {i₁}ᶜ) ≤ Ideal.comap (aeval Φ) (w657104 f m (m + 2)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine w089497 j _ ?_
    have hj' : j ≠ i₁ := hj
    rw [hf, w318705]
    split_ifs <;> omega
  have hS2 : Ideal.span (G '' {i₁}ᶜ) ^ 2 ≤
      Ideal.comap (aeval Φ) (w657104 f m (2 * (m + 2))) :=
    (Ideal.pow_right_mono hS 2).trans ((Ideal.le_comap_pow _ 2).trans
      (Ideal.comap_mono (w084872 f m _ 2)))
  have hT : Ideal.span {G i₂} ≤ Ideal.comap (aeval Φ) (w657104 f m (m + 3)) := by
    refine Ideal.span_le.2 ?_
    rintro _ rfl
    refine w089497 i₂ _ ?_
    rw [hf, w318705]
    split_ifs <;> omega
  have hL : ∀ t, low R r m ≤ Ideal.comap (aeval Φ) (w657104 f m t) := fun t =>
    (w898093 fun j => (hinv.1 j).1).trans (Ideal.comap_mono (w596110 f m t))
  have w137697 : Γ i - G i ∈
      Ideal.comap (aeval Φ) (w657104 f m (f (Finsupp.single i 1) + 1)) := by
    by_cases h1 : i = i₁
    · subst h1
      have hw : f (Finsupp.single i 1) + 1 = 1 := by
        rw [hf, w318705]
        split_ifs <;> omega
      rw [hw]
      refine (sup_le (hS.trans (Ideal.comap_mono (w623248 f m (by omega)))) (hL _))
        hrep.1
    · by_cases h2 : i = i₂
      · subst h2
        have hw : f (Finsupp.single i 1) + 1 = m + 4 := by
          rw [hf, w318705]
          split_ifs <;> omega
        rw [hw]
        refine (sup_le (hS2.trans (Ideal.comap_mono (w623248 f m (by omega)))) (hL _))
          hrep.2.1
      · have hw : f (Finsupp.single i 1) + 1 = m + 3 := by
          rw [hf, w318705]
          split_ifs
          omega
        rw [hw]
        refine (sup_le (sup_le (hS2.trans (Ideal.comap_mono (w623248 f m (by omega))))
          (hT.trans (Ideal.comap_mono (w623248 f m (by omega))))) (hL _)) (hrep.2.2 i h1)
  have e : aeval Φ (Γ i) - monomial (Finsupp.single i 1) 1 =
      aeval Φ (Γ i - G i) + (aeval Φ (G i) - X i) := by
    rw [map_sub, X]
    ring
  unfold w920740
  rw [e]
  exact add_mem w137697 (w596110 f m _ (hG i))

theorem w130261 : w159064 := by
  intro R _ r m i₁ i₂ Φ G Γ h12 hinv hrep μ ν hν w845670
  classical
  set f := w369492 (m + 2) i₁ i₂
  have hlead : w920740 f m μ (aeval Φ (∏ i, Γ i ^ μ i)) := by
    rw [map_prod]
    have := w161059 f m Finset.univ (fun i => μ i • Finsupp.single i 1)
      (fun i => aeval Φ (Γ i ^ μ i)) fun i _ => by
        rw [map_pow]
        exact (w451057 h12 hinv hrep i).pow (μ i)
    simpa [Finsupp.smul_single_one] using this
  have hw : f ν ≤ f μ := w943302 hν w845670
  have hc : (aeval Φ (∏ i, Γ i ^ μ i) - monomial μ 1).coeff ν = 0 := by
    by_contra h
    have := hlead ν (mem_support_iff.2 h) hν
    omega
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at hc
  rw [hc]
  by_cases h : ν = μ
  · simp [h]
  · simp [h, Ne.symm h]

end w439130.w906888
