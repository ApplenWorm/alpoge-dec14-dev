import P.M43338

noncomputable section
namespace w439130.D
open Polynomial

section w603376
variable {K : Type} [Field K]

theorem w612701 (u : K[X][X]) (n : ℕ) : (w277076 u).coeff n = derivative (u.coeff n) := by
  simp only [w277076, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

theorem w137213 : w277076 (0 : K[X][X]) = 0 :=
  Polynomial.ext fun n => by rw [w612701, coeff_zero, derivative_zero]

theorem w847251 (a b : K[X][X]) : w277076 (a + b) = w277076 a + w277076 b :=
  Polynomial.ext fun n => by simp only [w612701, coeff_add, derivative_add]

theorem w680196 (a b : K[X][X]) : w277076 (a * b) = w277076 a * b + a * w277076 b :=
  Polynomial.ext fun n => by
    simp only [w612701, coeff_add, coeff_mul, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem w070902 (q : K[X]) : w277076 (C q) = C (derivative q) :=
  Polynomial.ext fun n => by
    rw [w612701, coeff_C, coeff_C]
    split_ifs <;> simp

theorem w316413 (Q : K[X][X]) : (w277076 Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    rw [w612701, coeff_eq_zero_of_natDegree_lt hN, derivative_zero]

variable (G : K[X][X])

theorem w976030 (a b : K[X][X]) : w443779 G (a + b) = w443779 G a + w443779 G b := by
  simp only [w443779, w847251, derivative_add]; ring

theorem w037419 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    w443779 G (∑ i ∈ s, f i) = ∑ i ∈ s, w443779 G (f i) :=
  map_sum (AddMonoidHom.mk' (w443779 G) (w976030 G)) f s

theorem w813109 (a b : K[X][X]) : w443779 G (a * b) = w443779 G a * b + a * w443779 G b := by
  simp only [w443779, w680196, derivative_mul]; ring

theorem w622955 (q : K[X]) : w443779 G (C q) = derivative G * C (derivative q) := by
  simp only [w443779, w070902, derivative_C]; ring

theorem w535988 : w443779 G 1 = 0 := by
  simpa using w622955 G 1

theorem w774365 : w443779 G G = 0 := by
  simp only [w443779]; ring

variable {G}

theorem w625637 {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * w443779 G x - (a : K[X][X]) * x * w443779 G (derivative G))
    (hy : G ∣ derivative G * w443779 G y - (b : K[X][X]) * y * w443779 G (derivative G)) :
    G ∣ derivative G * w443779 G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * w443779 G (derivative G) := by
  have h : derivative G * w443779 G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * w443779 G (derivative G) =
      (derivative G * w443779 G x - (a : K[X][X]) * x * w443779 G (derivative G)) * y +
        x * (derivative G * w443779 G y - (b : K[X][X]) * y * w443779 G (derivative G)) := by
    rw [w813109]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

theorem w940457 {x : K[X][X]}
    (hx : G ∣ derivative G * w443779 G x - ((1 : ℕ) : K[X][X]) * x * w443779 G (derivative G)) (k : ℕ) :
    G ∣ derivative G * w443779 G (x ^ k) - (k : K[X][X]) * x ^ k * w443779 G (derivative G) := by
  induction k with
  | zero => simp [w535988]
  | succ k ih => rw [pow_succ]; exact w625637 ih hx

end w603376

section Homogenize
variable {K : Type} [Field K]

def w744530 (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

theorem w001273 {G u : K[X][X]} (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * w443779 G u - u * w443779 G (derivative G)) (N : ℕ) (Q : K[X][X])
    (hQ : G ∣ w744530 N u (derivative G) Q) :
    G ∣ w744530 N u (derivative G) (w277076 Q) := by
  have hu : G ∣ derivative G * w443779 G u - ((1 : ℕ) : K[X][X]) * u * w443779 G (derivative G) := by
    simpa using hD
  have w731111 : G ∣ derivative G * w443779 G (derivative G) -
      ((1 : ℕ) : K[X][X]) * derivative G * w443779 G (derivative G) := by simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ derivative G * w443779 G (u ^ i * derivative G ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * w443779 G (derivative G) := by
    intro i hi
    have h := w625637 (w940457 hu i) (w940457 w731111 (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ w443779 G (w744530 N u (derivative G) Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, w813109, w774365, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : derivative G ^ 2 * w744530 N u (derivative G) (w277076 Q) =
      derivative G * w443779 G (w744530 N u (derivative G) Q) -
        (N : K[X][X]) * w744530 N u (derivative G) Q * w443779 G (derivative G) -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (derivative G * w443779 G (u ^ i * derivative G ^ (N - i)) -
          (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * w443779 G (derivative G)) := by
    simp only [w744530, w037419, w612701, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w813109 G (C (Q.coeff i)), w622955]
    ring
  have h2 : G ∣ derivative G ^ 2 * w744530 N u (derivative G) (w277076 Q) := by
    rw [key]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _) ?_)
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _
  rcases hP.dvd_or_dvd h2 with h | h
  · exact absurd (hP.dvd_of_dvd_pow h) hg
  · exact h

theorem w203509 {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  have hn : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hn, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

theorem w997928 {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X]) (hg : φ g ≠ 0)
    (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (w744530 N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [w744530, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← w203509 (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem w218608 {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]}
    (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * w443779 G u - u * w443779 G (derivative G)) (Q : K[X][X])
    (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (w277076 Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ w744530 Q.natDegree u (derivative G) Q := by
    rw [← hφ, w997928 φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (w001273 hP hg hD _ Q h1)
  rw [w997928 φ u _ (w277076 Q) hg0 _ (w316413 Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end Homogenize

section Kernel

theorem w130435 {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {L : Type} [Field L]
    (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G)
    (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * w443779 G u - u * w443779 G (derivative G))
    (hex : ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    ∃ c : K, G ∣ u - C (C c) * derivative G := by
  classical
  set e := φ u / φ (derivative G) with he
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have hS : ∃ m, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ (φ.comp C) e = 0 := by
    obtain ⟨Q, hQ, w573381⟩ := hex
    exact ⟨_, Q, hQ, rfl, w573381⟩
  have w159613 : ∀ Q : K[X][X], Q ≠ 0 → Q.eval₂ (φ.comp C) e = 0 → Nat.find hS ≤ Q.natDegree :=
    fun Q hQ w573381 => Nat.find_min' hS ⟨Q, hQ, rfl, w573381⟩
  have hT : ∃ k, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = Nat.find hS ∧ Q.eval₂ (φ.comp C) e = 0 ∧
      Q.leadingCoeff.natDegree = k := by
    obtain ⟨Q, hQ, hd, w573381⟩ := Nat.find_spec hS
    exact ⟨_, Q, hQ, hd, w573381, rfl⟩
  obtain ⟨Q, hQ, hd, w573381, hk⟩ := Nat.find_spec hT
  have w783841 : ∀ Q' : K[X][X], Q' ≠ 0 → Q'.natDegree = Nat.find hS → Q'.eval₂ (φ.comp C) e = 0 →
      Nat.find hT ≤ Q'.leadingCoeff.natDegree :=
    fun Q' h1 h2 h3 => Nat.find_min' hT ⟨Q', h1, h2, h3, rfl⟩
  have w958299 : w277076 Q = 0 := by
    by_contra h
    have hv' := w218608 φ hφ hP hg hD Q w573381
    have hd' : (w277076 Q).natDegree = Nat.find hS :=
      le_antisymm ((w316413 Q).trans hd.le) (w159613 _ h hv')
    have hlc : (w277076 Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, w612701]
    have w713276 : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      w713276 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := w783841 _ h hd' hv'
    rw [hlc] at h4
    omega
  have hconst : ∀ i, Q.coeff i = C ((Q.coeff i).coeff 0) := fun i => by
    have h : derivative (Q.coeff i) = 0 := by rw [← w612701, w958299, coeff_zero]
    exact eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)
  obtain ⟨P0, hQP⟩ : ∃ P0 : K[X], Q = P0.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      rw [coeff_map, coeff_map, constantCoeff_apply, ← hconst]⟩
  have hP0 : P0 ≠ 0 := by
    rintro rfl
    exact hQ (by rw [hQP, Polynomial.map_zero])
  have w795580 : P0.natDegree = Nat.find hS := by
    rw [← hd, hQP, natDegree_map_eq_of_injective C_injective]
  have w961853 : P0.eval₂ ((φ.comp C).comp C) e = 0 := by
    rw [← eval₂_map, ← hQP]
    exact w573381
  have hpos : 0 < Nat.find hS := by
    by_contra h0
    have w783849 : Q.natDegree = 0 := by omega
    have hc := w573381
    rw [eq_C_of_natDegree_eq_zero w783849, eval₂_C] at hc
    exact hQ (by rw [eq_C_of_natDegree_eq_zero w783849, hC _ ((hφ _).mp hc), map_zero])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P0 (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hfac : (X - C r) * (P0 /ₘ (X - C r)) = P0 := mul_divByMonic_eq_iff_isRoot.mpr hr
  set w047994 := P0 /ₘ (X - C r)
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at w961853
  rcases mul_eq_zero.mp w961853 with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    have w681963 : e = φ (C (C r)) := sub_eq_zero.mp h
    rw [he, div_eq_iff hg0] at w681963
    rw [map_sub, map_mul, sub_eq_zero]
    exact w681963
  · exfalso
    have hP1 : w047994 ≠ 0 := fun h1 => hP0 (by rw [← hfac, h1, mul_zero])
    have w146387 : w047994.map C ≠ 0 := fun h1 =>
      hP1 (Polynomial.map_injective _ C_injective (by rw [h1, Polynomial.map_zero]))
    have hv1 : (w047994.map C).eval₂ (φ.comp C) e = 0 := by
      rw [eval₂_map]
      exact h
    have h5 := w159613 _ w146387 hv1
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have w911673 : P0.natDegree = w047994.natDegree + 1 := by
      rw [← hfac, natDegree_mul (X_sub_C_ne_zero r) hP1, natDegree_X_sub_C]
      omega
    omega

theorem w198403 {K : Type} [Field K] {G : K[X][X]} (w295639 : G.Monic) {L : Type} [Field L]
    (α : AdjoinRoot G →+* L) (a b : K[X][X]) (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' w295639
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G := fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have w804191 : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp w804191
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · have h1 := congrArg (fun p : K[X][X] => p.coeff (i₀ : ℕ)) h
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using h1
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have w220495 : ∀ i : Fin (pb.dim + 1), α (c i • v i) =
        α (AdjoinRoot.mk G (C (c i))) * (α (AdjoinRoot.mk G a) ^ (i : ℕ) *
          α (AdjoinRoot.mk G b) ^ (pb.dim - i)) := fun i => by
      simp only [v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow, AdjoinRoot.mk_C]
    have hsum := congrArg α hc
    rw [map_sum, map_zero] at hsum
    simp only [w220495] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, w203509 hb (Nat.lt_succ_iff.mp i.is_lt)]

theorem w693549 : w932530 := by
  intro K _ _ _ G u w295639 hirr hD
  have hP : Prime G := hirr.prime
  have w795580 : G.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero h, ← h, Polynomial.Monic.coeff_natDegree w295639, C_1]
      exact isUnit_one)
  have hg : ¬ G ∣ derivative G := fun h => by
    have w713276 : derivative G ≠ 0 := fun h0 => w795580 (derivative_eq_zero.mp h0)
    have h1 := natDegree_le_of_dvd h w713276
    have h2 := natDegree_derivative_lt w795580
    omega
  have hC : ∀ q : K[X], G ∣ C q → q = 0 := fun q h => by
    by_contra hq
    have h1 := natDegree_le_of_dvd h (C_ne_zero.mpr hq)
    rw [natDegree_C] at h1
    omega
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hP
  let α : AdjoinRoot G →+* FractionRing (AdjoinRoot G) := algebraMap _ _
  have hφ : ∀ x, (α.comp (AdjoinRoot.mk G)) x = 0 ↔ G ∣ x := fun x => by
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _), AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact w130435 _ hφ hP hg hC hD (w198403 w295639 α u _ hg0)

end Kernel

end w439130.D
