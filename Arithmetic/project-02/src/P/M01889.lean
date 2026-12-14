import P.M67895

noncomputable section
namespace w439130.w906888
open NumberField MvPolynomial

section w205247
variable {R : Type} [CommRing R] {r : ℕ}

private def w843473 (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    simp [ha μ hμ, hb μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    classical
    intro c η hη μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp
    rw [map_add] at h
    have h2 : p.2.degree < m := by omega
    simp [hη _ h2]

private theorem w048942 {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ w843473 R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem w801835 (η : MvPolynomial (Fin r) R) : η ∈ w843473 R r 0 :=
  w048942.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem w483429 {a b : ℕ} (h : a ≤ b) : w843473 R r b ≤ w843473 R r a :=
  fun _ hη => w048942.2 fun μ hμ => w048942.1 hη μ (lt_of_lt_of_le hμ h)

private theorem w437638 {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ w843473 R r a) (hy : y ∈ w843473 R r b) : x * y ∈ w843473 R r (a + b) := by
  classical
  refine w048942.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [w048942.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [w048942.1 hy _ h2]

private theorem w504150 (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ w843473 R r 1 := by
  refine w048942.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem w867530 (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ w843473 R r ν.degree := by
  classical
  refine w048942.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem w871622 {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ w843473 R r 1 := by
  refine w048942.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem w919380 {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    w923389 m η η' ↔ η - η' ∈ w843473 R r m := by
  simp only [w923389, w048942, coeff_sub, sub_eq_zero]

private theorem w207868 {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ w843473 R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ w843473 R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ w843473 R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ w843473 R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨w801835 _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have w578897 := hx k (Finset.mem_insert_self k S)
    have w053627 := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨w437638 w578897 h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := w437638 w053627 h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ w843473 R r (a k) := by
        have h4 := Ideal.sub_mem _ w578897 (w483429 (Nat.le_succ _) w053627)
        simpa using h4
      have h5 := w437638 hyk h2
      rwa [← add_assoc] at h5

private theorem w615887 {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ w843473 R r a) (hxy : x - y ∈ w843473 R r (a + 1)) (n : ℕ) :
    x ^ n ∈ w843473 R r (n * a) ∧ x ^ n - y ^ n ∈ w843473 R r (n * a + 1) := by
  have h := w207868 (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end w205247

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem w247804 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    w576920 s (P + Q) = w576920 s P + w576920 s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem w459146 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    w576920 s (P * Q) = w576920 s P * w576920 s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem w065310 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    w576920 s (P ^ n) = w576920 s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem w885598 {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : w576920 s (∏ k ∈ S, P k) = ∏ k ∈ S, w576920 s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem w691223 (s : Fin r → 𝓞 F) : w576920 s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem w355892 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (w576920 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem w298428 (s : Fin r → 𝓞 F) (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a :=
  hs a

private def w773426 (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - w576920 s P ∈ w843473 (𝓞 F) r m

private theorem w747845 (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ w843473 (𝓞 F) r m) : w773426 s m η :=
  ⟨0, by rwa [w691223, sub_zero]⟩

private theorem w773426.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : w773426 s m η) (h' : w773426 s m η') : w773426 s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [w247804, show η + η' - (w576920 s P + w576920 s P') =
    (η - w576920 s P) + (η' - w576920 s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem w841899 {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, w773426 s m (η k)) :
    w773426 s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (w773426 s m) (fun _ _ => w773426.add)
    (w747845 s (Submodule.zero_mem _)) h

private theorem w773426.w459146 {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : w773426 s m η) (Q : MvPolynomial (Fin r) ℤ) : w773426 s m (w576920 s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [w439130.w906888.w459146, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

private theorem w410195 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - w576920 s (Q i) ∈ w843473 (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    w773426 s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨w563048, hPa⟩ := w298428 s hs a
  have w660390 : ∀ i, d * X i ∈ w843473 (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (w504150 i)
  have w462571 : ∀ i, (d * X i) ^ μ i ∈ w843473 (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - w576920 s (Q i) ^ μ i ∈ w843473 (𝓞 F) r (μ i + 1) := fun i => by
    simpa using w615887 (w660390 i) (hQ i) (μ i)
  have w728137 := w207868 μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => w576920 s (Q i) ^ μ i) (fun i _ => (w462571 i).1) (fun i _ => (w462571 i).2)
  rw [← Finsupp.degree_apply] at w728137
  have w775492 : C a - w576920 s w563048 ∈ w843473 (𝓞 F) r 1 := by
    have h := w871622 (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := w871622 (R := 𝓞 F) (η := w576920 s w563048)
      ((w355892 s w563048).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨w563048 * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, w439130.w906888.w459146, w885598]
  simp only [w065310]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      w576920 s w563048 * ∏ i ∈ μ.support, w576920 s (Q i) ^ μ i =
      (C a - w576920 s w563048) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        w576920 s w563048 * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, w576920 s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ w728137.2)
  have h := w437638 w775492 w728137.1
  rwa [add_comm 1] at h

private theorem w861851 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - w576920 s (Q i) ∈ w843473 (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ w843473 (𝓞 F) r j) :
    w773426 s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine w841899 _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [w048942.1 hη ν h, monomial_zero, mul_zero]
    exact w747845 s (Submodule.zero_mem _)
  · subst h
    exact w410195 hs hQ ν _
  · exact w747845 s (Ideal.mul_mem_left _ _
      (w483429 (by omega) (w867530 ν _)))

private theorem w091652 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {w123052 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, w576920 s w123052 * X i - w576920 s (Q i) ∈ w843473 (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : w773426 s k (w576920 s w123052 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact w747845 s (w801835 _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := w861851 hs hQ k hP
    refine ⟨w123052 ^ (2 * k + 1) * P + w123052 ^ (k + 1) * Q', ?_⟩
    rw [w247804, w439130.w906888.w459146, w439130.w906888.w459146, w065310,
      w065310]
    rw [show w576920 s w123052 ^ ((k + 1) ^ 2) * η -
        (w576920 s w123052 ^ (2 * k + 1) * w576920 s P + w576920 s w123052 ^ (k + 1) * w576920 s Q') =
        w576920 s w123052 ^ (k + 1) * (w576920 s w123052 ^ k * (w576920 s w123052 ^ (k ^ 2) * η -
          w576920 s P) - w576920 s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem w976569 {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega

end Taylor

theorem w606985 : w520344 := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨w123052, w849476⟩ := w298428 s hs δ
  set d := w576920 s w123052 with hd
  have hε : C δ - d ∈ w843473 (𝓞 F) r 1 := by
    have h := w871622 (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := w871622 (R := 𝓞 F) (η := d) ((w355892 s w123052).trans w849476)
    simpa using Ideal.sub_mem _ h h'
  have w311473 : ∀ i, d * X i - w576920 s (Q i) ∈ w843473 (𝓞 F) r 2 := fun i => by
    have h1 := w437638 hε (w504150 (R := 𝓞 F) i)
    have h2 := (w919380 (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - w576920 s (Q i) =
      -((C δ - d) * X i) - (w576920 s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have w137697 : w773426 s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine w841899 _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases w815056 : m ≤ m ^ 3 - k
    · refine w747845 s ?_
      have h := (w615887 (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (w483429 w815056 h)
    · have w053627 : m ^ 2 ≤ k := w976569 hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (w091652 hs w311473 m ((C δ - d) ^ (m ^ 3 - k) * c * η)).w459146
        (w123052 ^ (k - m ^ 2))
      rw [w065310, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel w053627, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := w137697
  exact ⟨P, (w919380 (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩

end w439130.w906888
