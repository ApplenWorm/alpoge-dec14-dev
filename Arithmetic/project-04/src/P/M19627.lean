module
public import P.M34581
public import P.M58619

@[expose] public section

namespace w439130.V.w618655.w798481
open MvPolynomial w682428

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w761753 {G : ℕ → ℕ} (hG : w767388 G) {c x y : ℕ} (hx : x ≤ c + 2)
    (hy : y ≤ c + 2) : x ^ y ≤ G c :=
  (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right (by omega) hy).trans (hG.2 c))

private theorem w469123 {G : ℕ → ℕ} (hG : w767388 G) (b i k : ℕ) :
    G^[i] b ≤ G^[i + k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (w331226 hG _).le

private theorem w483221 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (g + 1) ≤ G' g ∧ (2 ^ G (G (g + 1))).factorial ≤ G' g ∧ 2 ^ g ≤ G' g ∧
      G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial * 2 ^ G (G (g + 1)))) *
        (2 ^ g) ^ G (g + 1) ≤ 2 ^ G' g := by
  obtain ⟨hG, hG'⟩ := h
  have hs : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' _ _ _
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    exact (hk ▸ w469123 hG g i k).trans (hG' g)
  have h1 : G g = G^[1] g := rfl
  have hB : G (g + 1) ≤ G^[2] g := by
    rw [hs 1, ← h1]
    exact hG.1 (w331226 hG g)
  have hg2 : g ≤ G^[2] g := w469123 hG g 0 2
  have w297803 : G (G (g + 1)) ≤ G^[3] g := by rw [hs 2]; exact hG.1 hB
  have hN : 2 ^ G (G (g + 1)) ≤ G^[4] g := by
    rw [hs 3]
    exact (w761753 hG (by omega) (by omega)).trans (hG.1 w297803)
  have hR : (2 ^ G (G (g + 1))).factorial ≤ G^[5] g := by
    rw [hs 4]
    exact (Nat.factorial_le_pow _).trans ((w761753 hG (by omega) (by omega)).trans (hG.1 hN))
  have w341115 : G^[3] g ≤ G^[4] g := w469123 hG g 3 1
  have w238474 : G^[4] g ≤ G^[5] g := w469123 hG g 4 1
  have w429335 : G^[2] g ≤ G^[3] g := w469123 hG g 2 1
  have w524026 : (G (g + 1) + 1) ^ g ≤ G^[3] g := by
    rw [hs 2]
    exact w761753 hG (by omega) (by omega)
  have w354342 : (2 ^ g) ^ G (g + 1) ≤ G^[4] g := by
    rw [← pow_mul, hs 3]
    refine w761753 hG (by omega) ?_
    have : g * G (g + 1) ≤ G^[3] g := by
      rw [hs 2]
      have hsq : G^[2] g * G^[2] g ≤ (G^[2] g + 2) ^ 2 := by nlinarith
      exact (Nat.mul_le_mul hg2 hB).trans (hsq.trans (w761753 hG (le_refl _) (by omega)))
    omega
  have h4 : 4 ≤ G^[5] g := by
    have w147580 : G^[1] g ≤ G^[5] g := w469123 hG g 1 4
    rw [Function.iterate_one] at w147580
    refine le_trans ?_ ((hG.2 g).trans w147580)
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have w728137 : G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial *
      2 ^ G (G (g + 1)))) * (2 ^ g) ^ G (g + 1) ≤ (G^[5] g) ^ 5 := by
    calc _ ≤ G^[5] g * (G^[5] g * (G^[5] g * G^[5] g)) * G^[5] g :=
          Nat.mul_le_mul (Nat.mul_le_mul (hB.trans (w429335.trans (w341115.trans w238474)))
            (Nat.mul_le_mul (w524026.trans (w341115.trans w238474)) (Nat.mul_le_mul hR (hN.trans w238474))))
            (w354342.trans w238474)
      _ = (G^[5] g) ^ 5 := by ring
  refine ⟨hB.trans (hle 2 (by norm_num)), hR.trans (hle 5 (by norm_num)),
    (w761753 (c := g) hG (by omega) (by omega)).trans ((hG.1 hg2).trans ?_), ?_⟩
  · rw [← hs 2]
    exact hle 3 (by norm_num)
  · refine w728137.trans ((w761753 (c := G^[5] g) hG (by omega) (by omega)).trans ?_)
    rw [← hs 5]
    exact (hle 6 (by norm_num)).trans Nat.lt_two_pow_self.le

private theorem w722959 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ}
    {p : MvPolynomial τ ℤ} (hp : v992012 g p) : w854558 (g + 1) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ⟨?_, ?_⟩, ?_⟩
  · have := congrArg (eval fun o : Option τ => o.elim (eval 0 p + 1) 0) h0
    simp [eval_rename, Function.comp_def] at this
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (by omega))
      ((totalDegree_rename_le _ _).trans (hp.1.trans (by omega))))
  · change w879643 (X none - rename some p) ≤ 2 ^ (g + 1)
    have w994600 : w879643 (rename some p) ≤ w879643 p := by
      rw [rename_eq_aeval]
      refine (w861881 _ le_rfl (fun i => ?_) p).trans (by simp)
      simpa using (w075989 (some i) 1).le
    have hX : w879643 (X none : MvPolynomial (Option τ) ℤ) = 1 := by simpa using w075989 none 1
    have := (w940600 (X none) (-rename some p)).trans
      (Nat.add_le_add hX.le ((w995382 _).le.trans (w994600.trans hp.2)))
    rw [sub_eq_add_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    omega
  · simp [aeval_rename, Function.comp_def]

private theorem w814191 {K : Type} [Field K] [CharZero K] {n : ℕ}
    {w : Empty → K} {x : K} (h : w913216 n w x) : ∃ p q : ℤ, q ≠ 0 ∧ p.natAbs ≤ 2 ^ n ∧
      q.natAbs ≤ 2 ^ n ∧ (q : K) * x = p := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := h
  have w986238 : aeval w a = (a.coeff 0 : K) := by
    conv_lhs => rw [a.eq_C_of_isEmpty]
    simp
  have w779527 : aeval w b = (b.coeff 0 : K) := by
    conv_lhs => rw [b.eq_C_of_isEmpty]
    simp
  rw [w986238, w779527] at hab
  rw [w779527] at w055743
  exact ⟨a.coeff 0, b.coeff 0, fun h => w055743 (by simp [h]),
    (w815113 a 0).trans ha.2, (w815113 b 0).trans hb.2, hab⟩

private theorem w751979 {ι K : Type} [CommRing K] [Algebra (MvPolynomial ι ℚ) K]
    (p : MvPolynomial ι ℤ) : aeval (fun i => algebraMap (MvPolynomial ι ℚ) K (X i)) p =
      algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w236424 {G G' : ℕ → ℕ} (hlift : Lift G G') (w362630 : v074912.Quot G)
    (hInt : v074912.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) (hcard : Fintype.card ι + Fintype.card κ + m ≤ g)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ v992012 g (f k)) (hι : 1 ≤ Fintype.card ι)
    (w459184 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range fun k =>
      map (Int.castRingHom ℚ) (f k))) (X i : MvPolynomial ι ℚ))
    (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial ι ℚ) K]
    (hK : Function.Injective (algebraMap (MvPolynomial ι ℚ) K)) (i : ι) :
    ∃ a : κ → MvPolynomial ι ℤ,
      (∀ k, (a k).IsHomogeneous (G (g + 1) - m) ∧ v992012 (G' g) (a k)) ∧
        ∑ k, a k * f k = C ((2 ^ G (G (g + 1))).factorial : ℤ) * X i ^ G (g + 1) := by
  classical
  obtain ⟨w489823, -, -, w728137⟩ := w483221 hlift g
  set B := G (g + 1) with w332491
  set w856897 := 2 ^ G B with w815254
  set R := w856897.factorial with w726349
  have hgB : g + 1 ≤ B := (w331226 hlift.1 (g + 1)).le
  let ψ := (algebraMap (MvPolynomial ι ℚ) K).toRatAlgHom
  let y : ι → K := fun j => algebraMap (MvPolynomial ι ℚ) K (X j)
  have hy : AlgebraicIndependent ℚ y := (algebraicIndependent_X ι ℚ).map' (f := ψ) hK
  let E : w198150 := { K := K, τ := ι, y := y, indep := hy }
  have hyp : ∀ p : MvPolynomial ι ℤ,
      aeval y p = algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) :=
    w751979
  have hinj : Function.Injective (aeval y : MvPolynomial ι ℤ → K) := fun p q h => by
    rw [hyp, hyp] at h
    exact map_injective _ Int.cast_injective (hK h)
  let z : κ → K := fun k => aeval y (f k)
  let c0 : Empty → K := fun e => e.elim
  have w010605 : E.w889322 (g + 1) c0 := ⟨by change Fintype.card ι ≤ g + 1; omega, by simp,
    fun e => e.elim⟩
  have w625199 : E.w889322 (g + 1) z := ⟨by change Fintype.card ι ≤ g + 1; omega, by omega,
    fun k => w722959 y (hf k).2⟩
  have w584348 : E.w889322 B c0 := ⟨by change Fintype.card ι ≤ B; omega, by simp, fun e => e.elim⟩
  have hx : w854558 (g + 1) E.y (y i) := by
    have w598021 : v992012 g (X i : MvPolynomial ι ℤ) := ⟨(totalDegree_X i).le.trans (by omega),
      by change w879643 _ ≤ _; simpa using (w075989 i 1).le.trans Nat.one_le_two_pow⟩
    simpa using w722959 y w598021
  have hint : IsIntegral (Algebra.adjoin (gen c0) (Set.range z)) (y i) := by
    let w160042 := Algebra.adjoin ℚ (Set.range fun k => map (Int.castRingHom ℚ) (f k))
    let S0 := Algebra.adjoin (gen c0) (Set.range z)
    have hle : w160042 ≤ (S0.restrictScalars ℚ).comap ψ := Algebra.adjoin_le (by
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars]
      have : ψ (map (Int.castRingHom ℚ) (f k)) = z k := (hyp (f k)).symm
      rw [this]
      exact Algebra.subset_adjoin ⟨k, rfl⟩)
    let φ : w160042 →+* S0 :=
      { toFun := fun r => ⟨ψ r, hle r.2⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' := fun a b => Subtype.ext (map_mul ψ (a : MvPolynomial ι ℚ) b)
        map_zero' := Subtype.ext (map_zero ψ)
        map_add' := fun a b => Subtype.ext (map_add ψ (a : MvPolynomial ι ℚ) b) }
    exact IsIntegral.map_of_comp_eq φ ψ.toRingHom (RingHom.ext fun r => rfl) (w459184 i)
  obtain ⟨W, w939007, w040182, w292249, w179694⟩ := hInt E (g + 1) Empty κ c0 z (y i) w010605 w625199 hx hint
  set d := W.natDegree with hd
  have hq : ∀ j α, ∃ e : ℤ, (e : K) = R * ((W.coeff j).coeff α : K) ∧ e.natAbs ≤ R * w856897 := by
    intro j α
    obtain ⟨p, q, w190203, hp, hqb, hpq⟩ := w814191
      (w362630 E B Empty c0 _ w584348 ((w292249 j).2 α) ((W.coeff j).coeff α).2)
    have hdvd : q ∣ (R : ℤ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial (Int.natAbs_pos.2 w190203) hqb))
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨p * t, ?_, ?_⟩
    · have w858620 : (R : K) = (q : K) * t := by exact_mod_cast ht
      rw [w858620, Int.cast_mul, ← hpq]
      ring
    · have w733085 : t.natAbs ≤ R := by
        have := congrArg Int.natAbs ht
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        rw [this]
        exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 w190203)
      rw [Int.natAbs_mul, mul_comm]
      exact Nat.mul_le_mul w733085 hp
  choose cf hcf using hq
  let qp : ℕ → MvPolynomial κ ℤ := fun j => ∑ α ∈ (W.coeff j).support, monomial α (cf j α)
  have w469301 : ∀ j, aeval z (qp j) = R * aeval z (W.coeff j) := by
    intro j
    conv_rhs => rw [(W.coeff j).as_sum]
    simp only [qp, map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc]
    congr 1
    simp only [eq_intCast]
    exact (hcf j α).1
  have hrel : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, aeval f (qp j) * X i ^ j = 0 := by
    apply hinj
    have haf : ∀ q, aeval y (aeval f q) = aeval z q := fun q => by
      rw [← AlgHom.comp_apply, comp_aeval]
    have hW := w179694
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, w939007.coeff_natDegree] at hW
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one, one_mul] at hW
    simp only [map_add, map_mul, map_pow, aeval_X, map_sum, haf, w469301, map_zero]
    have w784561 : aeval y (C (R : ℤ)) = (R : K) := by simp
    rw [w784561]
    calc _ = (R : K) * (∑ j ∈ Finset.range d, aeval z (W.coeff j) * y i ^ j + y i ^ d) := by
          rw [mul_add, Finset.mul_sum, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hW, mul_zero]
  choose s hs using fun j => w007020 (qp j)
  let b : κ → MvPolynomial ι ℤ := fun k => ∑ j ∈ Finset.range d, aeval f (s j k) * X i ^ j
  have w813154 : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j +
      ∑ k, b k * f k = 0 := by
    rw [← hrel, add_assoc]
    congr 1
    have w354342 : ∀ j, aeval f (qp j) = C ((qp j).coeff 0) + ∑ k, aeval f (s j k) * f k := by
      intro j
      conv_lhs => rw [(hs j).1]
      simp [mul_comm]
    simp only [w354342, add_mul, Finset.sum_add_distrib, Finset.sum_mul, b]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hmid : homogeneousComponent d
      (∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_C_mul_X_pow _ _ _)), ite_eq_right]
    simp only [Finset.mem_range] at hj
    omega
  have hlast : homogeneousComponent d (∑ k, b k * f k) =
      ∑ k, if m ≤ d then homogeneousComponent (d - m) (b k) * f k else 0 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => w216889 (hf k).1 d
  have h := congrArg (homogeneousComponent d) w813154
  rw [map_add, map_add, map_zero, homogeneousComponent_eq_self (isHomogeneous_C_mul_X_pow _ _ _),
    hmid, add_zero, hlast] at h
  have w221876 : (R : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  by_cases w424745 : m ≤ d
  swap
  · simp only [w424745, ite_false, Finset.sum_const_zero, add_zero] at h
    rw [C_mul_X_pow_eq_monomial, monomial_eq_zero] at h
    exact absurd h w221876
  simp only [w424745, ite_true] at h
  have w600512 : d ≤ B := w040182
  have w862310 : ∀ j, (qp j).totalDegree ≤ B := fun j => by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hα).trans (w292249 j).1)
  have w826185 : ∀ j, w879643 (qp j) ≤ (B + 1) ^ g * (R * w856897) := fun j => by
    refine (w948875 _ _).trans ?_
    simp_rw [w697656]
    refine (Finset.sum_le_card_nsmul _ _ _ fun α _ => (hcf j α).2).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((w797177 _).trans ?_)
    exact (Nat.pow_le_pow_left (by have := (w292249 j).1; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨fun k => -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)), fun k => ?_, ?_⟩
  · have hhom : (-(X i ^ (B - d) * homogeneousComponent (d - m) (b k))).IsHomogeneous (B - m) := by
      have := ((isHomogeneous_X_pow (R := ℤ) i (B - d)).mul
        (homogeneousComponent_isHomogeneous (d - m) (b k))).neg
      rwa [show B - d + (d - m) = B - m by omega] at this
    refine ⟨hhom, hhom.totalDegree_le.trans (by omega), ?_⟩
    have w723588 : ∀ j, w879643 (aeval f (s j k)) ≤ (B + 1) ^ g * (R * w856897) * (2 ^ g) ^ B := fun j =>
      (w861881 f Nat.one_le_two_pow (fun k => (hf k).2.2) _).trans
        (Nat.mul_le_mul (((hs j).2 k).1.trans (w826185 j))
          (Nat.pow_le_pow_right (by positivity) ((((hs j).2 k).2).trans (w862310 j))))
    have w496579 : w879643 (b k) ≤ B * ((B + 1) ^ g * (R * w856897) * (2 ^ g) ^ B) := by
      refine (w948875 _ _).trans ((Finset.sum_le_card_nsmul _ _
        ((B + 1) ^ g * (R * w856897) * (2 ^ g) ^ B) fun j _ => ?_).trans ?_)
      · exact (w807457 _ _).trans (by rw [w075989, mul_one]; exact w723588 j)
      · rw [Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ w600512
    change w879643 _ ≤ _
    rw [w995382]
    refine (w807457 _ _).trans ?_
    rw [w075989, one_mul]
    exact (w812080 _ _).trans
      (w496579.trans (le_trans (le_of_eq (by ring)) w728137))
  · calc ∑ k, -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)) * f k
        = -(X i ^ (B - d) * ∑ k, homogeneousComponent (d - m) (b k) * f k) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = X i ^ (B - d) * (C (R : ℤ) * X i ^ d) := by
          rw [eq_neg_of_add_eq_zero_right h]
          ring
      _ = C (R : ℤ) * X i ^ B := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel w600512]

theorem w174525 : w681193 := by
  intro G G' hlift w947525 g m ι κ _ _ f hcard hf w579418
  obtain ⟨-, -, -, -, w362630, -, -, -, -, -, hInt, -⟩ := w947525
  obtain ⟨w489823, w889387, w119071, w728137⟩ := w483221 hlift g
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, 1, 0, one_pos, Nat.one_le_two_pow.trans w119071, fun i => isEmptyElim i⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hC : ∀ k, f k = C ((f k).coeff 0) := fun k =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hf k).1.totalDegree_le)
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra h
      push Not at h
      have := congrFun (w579418 (fun _ => 1) fun k => by rw [hC k, h k]; simp) i₀
      simp at this
    set c := (f k₀).coeff 0 with hc
    have w715245 : f k₀ = C c := hC k₀
    refine ⟨0, c.natAbs, fun _ k => if k = k₀ then C c.sign else 0, Int.natAbs_pos.2 hk₀,
      (w815113 _ _).trans ((hf k₀).2.2.trans w119071), fun i => ⟨fun k => ?_, ?_⟩⟩
    · dsimp only
      split_ifs
      · refine ⟨isHomogeneous_C _ _, (totalDegree_C _).le.trans (Nat.zero_le _), ?_⟩
        change w879643 _ ≤ _
        rw [C_apply, w697656]
        refine le_trans ?_ Nat.one_le_two_pow
        rcases Int.sign_trichotomy c with h | h | h <;> simp [h]
      · exact ⟨isHomogeneous_zero _ _ _, by simp, by simp⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [w715245, ← C_mul, Int.sign_mul_self]
      simp
  · obtain ⟨N, hN⟩ := w945877 f w579418
    have w713276 : Nonempty ι := ⟨i₀⟩
    have hgB : g + 1 ≤ G (g + 1) := (w331226 hlift.1 (g + 1)).le
    choose a ha using w236424 hlift w362630 hInt f hcard hf Fintype.card_pos
      (w420376 _ hm (fun k => (hf k).1.map _) hN)
      (FractionRing (MvPolynomial ι ℚ)) (IsFractionRing.injective _ _)
    exact ⟨G (g + 1) - m, _, a, Nat.factorial_pos _, w889387, fun i => ⟨fun k => (ha i).1 k, by
      rw [Nat.sub_add_cancel (by omega)]
      exact (ha i).2⟩⟩

end w439130.V.w618655.w798481
