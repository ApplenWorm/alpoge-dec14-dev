import P.M20549

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module w439130.D

section Ring
variable {R : Type*} [CommRing R]

private theorem w480874 (G : MvPolynomial (Fin 2) R) :
    w691968 G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [w691968, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem w331468 (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (w691968 G).coeff j = ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [w480874, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem w514940 {G : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) :
    d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem w397228 {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    w691968 (G.map f) = (w691968 G).map (mapRingHom f) := by
  simp only [w691968]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem w593219 (G : MvPolynomial (Fin 2) R) : (w691968 G).natDegree ≤ G.totalDegree := by
  rw [w480874]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := w514940 hd; omega)

theorem w508856 {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (j : ℕ) :
    ((w691968 G).coeff j).natDegree ≤ δ - j := by
  rw [w331468]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := w514940 hd; omega)
  · simp

private theorem w140829 (δ : ℕ) (e : R) (p : R[X]) :
    (w529409 δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have w745081 : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have w462571 : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k w745081)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree :=
          natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le w462571))
            (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem w166374 (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem w435382 (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [w166374, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
theorem w694953 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : (w080843 δ e G).Monic :=
  monic_X_pow_add (w435382 _ _)

theorem w963946 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (w080843 δ e G).natDegree = (w691968 G).natDegree := by
  rw [w080843, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact w435382 _ _

theorem w240395 {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R)
    (hδ : G.totalDegree ≤ δ)
    (i : ℕ) : ((w080843 δ e G).coeff i).natDegree ≤ δ * ((w080843 δ e G).natDegree - i) := by
  rw [w963946, w080843, coeff_add, coeff_X_pow, w166374]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (w140829 _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (w140829 _ _ _)))).trans ?_
    have : (w691968 G).natDegree - i = ((w691968 G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp
end Ring

private theorem w543773 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {δ : ℕ} (e : R)
    {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (w529409 δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [w529409, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem w872593 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : S)
    (G : MvPolynomial (Fin 2) R) : (w691968 G).eval₂ (eval₂RingHom g x) y =
        MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (w691968 G) = _
  rw [w691968, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem w980862 {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (T A y : S) (b : ℕ → S) :
    (A * T * y) ^ N + ∑ j ∈ Finset.range N, T * b j * (T * A) ^ (N - 1 - j) * (A * T * y) ^ j =
      T ^ N * A ^ (N - 1) * (∑ j ∈ Finset.range N, b j * y ^ j + A * y ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, M = j + k := ⟨M - j, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + k + 1 - 1 - j = k by omega, show j + k + 1 - 1 = j + k by omega]
    ring
  · rw [Nat.add_sub_cancel]
    ring

private theorem w218593 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (hN : 0 < (w691968 G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (w080843 δ e G).eval₂ (eval₂RingHom g t) ((w691968 G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (w691968 G).natDegree) * (w691968 G).leadingCoeff.eval₂ g x ^ ((w691968 G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have w795580 : ∀ j, ((w691968 G).coeff j).natDegree ≤ δ :=
    fun j => (w508856 hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (w529409 δ e ((w691968 G).coeff j)).eval₂ g t =
      t ^ δ * ((w691968 G).coeff j).eval₂ g x :=
    fun j => w543773 g e (w795580 j) ht
  have hsN : (w529409 δ e (w691968 G).leadingCoeff).eval₂ g t =
      t ^ δ * (w691968 G).leadingCoeff.eval₂ g x :=
    w543773 g e (w795580 _) ht
  rw [← w872593, eval₂_eq_sum_range (p := w691968 G), Finset.sum_range_succ, w080843]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact w980862 hN (t ^ δ) _ y (fun j => ((w691968 G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem w385213 {L : Type} [Field L] (φ : K →+* L) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) (hN : 0 < (w691968 G₀).natDegree) (e : ℕ) (x y t : L)
    (ht : (x - e) * t = 1) :
    v080867 φ t ((w691968 G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * t ^ δ * y)
        (w080843 δ (e : 𝓞 K) G₀) =
      t ^ (δ * (w691968 G₀).natDegree) * (w691968 G₀).leadingCoeff.eval₂
          (φ.comp (algebraMap (𝓞 K) K)) x ^
        ((w691968 G₀).natDegree - 1) * MvPolynomial.eval₂
            (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by rw [map_natCast]; exact ht
  exact w218593 _ G₀ hδ hN _ x y t hte

end w403962.w578840
