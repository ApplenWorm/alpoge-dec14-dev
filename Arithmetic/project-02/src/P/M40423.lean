import P.M15797
import P.M25704

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379
open w439130.w705092.w541206 v476208.w267173

variable {R : Type} [CommRing R]

private theorem w431628 {a b K : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    (H : MvPolynomial (Fin 2) R) (hH : ∀ m ∈ H.support, m 0 * a + m 1 * b < K) :
    ∀ n ≤ -(K : ℤ), (aeval ![y, z] H).coeff n = 0 := by
  intro n hn
  rw [w191003]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hlt : ((m 0 * a + m 1 * b : ℕ) : ℤ) < K := by exact_mod_cast hH m hm
  have w295639 := w882896.w558704 (w510329 hy (m 0)) (w510329 hz (m 1))
  rw [w295639.2 n (by linarith), mul_zero]

private theorem w465731 {a b : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    {F : MvPolynomial (Fin 2) R} (hF : w723258 a b F) : ∀ n : ℕ, a * b ≤ n → (aeval ![y, z] F).coeff (-(n : ℤ)) = 0 := by
  intro n hn
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hab : ((a * b : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
  have w137131 := w431628 hy hz G (K := a * b) hF
  rw [hFG, map_add, map_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub, w137131 _ (by linarith)]
  simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hza := w510329 hz a
  have hyb : w371391 (a * b) (y ^ b) := Nat.mul_comm b a ▸ w510329 hy b
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [hza.1, hyb.1, sub_self, add_zero]
  · have h' : ((a * b : ℕ) : ℤ) < n := by exact_mod_cast h
    rw [hza.2 _ (by linarith), hyb.2 _ (by linarith), sub_self, add_zero]

open Classical in
private def w971265 (a b : ℕ) : Finset ℕ :=
  (Finset.range (a * b)).filter fun n => ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n

open Classical in
private def w443103 (a b n : ℕ) : Fin 2 →₀ ℕ :=
  if h : ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n then h.choose else 0

private theorem w207387 {a b n : ℕ} :
    n ∈ w971265 a b ↔ n < a * b ∧ ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n := by
  simp only [w971265, Finset.mem_filter, Finset.mem_range]

private theorem w189736 {a b n : ℕ} (hn : n ∈ w971265 a b) :
    w443103 a b n 0 * a + w443103 a b n 1 * b = n := by
  have h := (w207387.1 hn).2
  unfold w443103
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

private def w702455 (a b : ℕ) (y z : R⸨X⸩) : Matrix (w971265 a b) (w971265 a b) R :=
  Matrix.of fun q p => (y ^ w443103 a b p 0 * z ^ w443103 a b p 1).coeff (-((q : ℕ) : ℤ))

private def w698133 (a b : ℕ) (y z : R⸨X⸩) : w971265 a b → R :=
  fun q => (z ^ a - y ^ b).coeff (-((q : ℕ) : ℤ))

private theorem w133857 {a b : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z) :
    (w702455 a b y z).det = 1 := by
  have w295639 : ∀ p : w971265 a b,
      w371391 (p : ℕ) (y ^ w443103 a b p 0 * z ^ w443103 a b p 1) := by
    intro p
    have h := w882896.w558704 (w510329 hy (w443103 a b p 0))
      (w510329 hz (w443103 a b p 1))
    rwa [w189736 p.2] at h
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun p _ => (w295639 p).1
  · intro q p hpq
    have h : (p : ℕ) < q := hpq
    exact (w295639 p).2 _ (by omega)

private def w358675 (a b : ℕ) (y z : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  X 1 ^ a - X 0 ^ b + ∑ p : w971265 a b,
    monomial (w443103 a b p) (-(Matrix.mulVec (w702455 a b y z).adjugate (w698133 a b y z)) p)

private theorem w651537 {a b : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z) :
    w331596 a b y z (w358675 a b y z) := by
  set M := w702455 a b y z with hM
  set r := w698133 a b y z with hr
  set c := -(Matrix.mulVec M.adjugate r) with hc
  have w317217 : Matrix.mulVec M c = -r := by
    rw [hc, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hM, w133857 hy hz, one_smul,
      Matrix.one_mulVec]
  have hmono : ∀ (m : Fin 2 →₀ ℕ) (d : R), aeval ![y, z] (monomial m d) = d • (y ^ m 0 * z ^ m 1) := by
    intro m d
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, HahnSeries.algebraMap_apply']
    simp
  have w835976 : aeval ![y, z] (w358675 a b y z) =
      z ^ a - y ^ b + ∑ p : w971265 a b, c p • (y ^ w443103 a b p 0 * z ^ w443103 a b p 1) := by
    simp only [w358675, map_add, map_sub, map_pow, aeval_X, map_sum, hmono, hc, hM, hr]
    simp
  have w353262 : w723258 a b (w358675 a b y z) := by
    intro m hm
    have e : w358675 a b y z - X 1 ^ a + X 0 ^ b =
        ∑ p : w971265 a b, monomial (w443103 a b p) (c p) := by
      show X 1 ^ a - X 0 ^ b + (∑ p : w971265 a b, monomial (w443103 a b p) (c p)) - X 1 ^ a + X 0 ^ b = _
      ring
    rw [e] at hm
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hp), w189736 p.2]
    exact (w207387.1 p.2).1
  refine ⟨w353262, fun i j => ?_⟩
  by_cases hn : i * a + j * b < a * b
  · have hq : i * a + j * b ∈ w971265 a b :=
      w207387.2 ⟨hn, Finsupp.single 0 i + Finsupp.single 1 j, by simp⟩
    have h1 := congrFun w317217 ⟨_, hq⟩
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, hr, w702455, w698133, Matrix.of_apply] at h1
    rw [w835976, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [show (∑ p : w971265 a b, c p * (y ^ w443103 a b p 0 * z ^ w443103 a b p 1).coeff
        (-((i * a + j * b : ℕ) : ℤ))) = -(z ^ a - y ^ b).coeff (-((i * a + j * b : ℕ) : ℤ)) by
      rw [← h1]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _]
    ring
  · exact w465731 hy hz w353262 _ (not_lt.1 hn)

private theorem w187841 {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  omega

private theorem w304339 {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    {F F' : MvPolynomial (Fin 2) R} (hF : w331596 a b y z F) (hF' : w331596 a b y z F') : F = F' := by
  set D := F - F' with hD
  have key : D = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by rw [hD]; ring
  have w800715 : ∀ m ∈ D.support, m 0 * a + m 1 * b < a * b := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact hF.1 m h
    · exact hF'.1 m h
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) D.support :=
    (w045475 hab).mono fun m hm => w187841 (w800715 m hm)
  by_contra w713276
  have hD0 : D ≠ 0 := sub_ne_zero.2 w713276
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup D.support
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
    (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
  have w362322 := (w998395 hy hz D
    (N := D.support.sup fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    fun m' hm' => Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm').2
  have w579418 : (aeval ![y, z] D).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 0 := by
    rw [hD, map_sub, HahnSeries.coeff_sub, hF.2, hF'.2, sub_zero]
  rw [hmax] at w362322
  rw [w579418, Finset.sum_eq_single_of_mem (s := D.support.filter fun m' : Fin 2 →₀ ℕ =>
    m' 0 * a + m' 1 * b = m 0 * a + m 1 * b) m (Finset.mem_filter.2 ⟨hm, rfl⟩)] at w362322
  · exact (MvPolynomial.mem_support_iff.1 hm) w362322.symm
  · intro m' hm' w713276
    exact absurd (hinj (Finset.mem_filter.1 hm').1 hm (Finset.mem_filter.1 hm').2) w713276

private theorem w902736 {R' : Type} [CommRing R'] (ρ : R →+* R') {k l M : ℕ} {u v : R⸨X⸩}
    {u' v' : R'⸨X⸩} (hu : ∀ n < -(k : ℤ), u.coeff n = 0) (w573381 : ∀ n < -(l : ℤ), v.coeff n = 0)
    (hu' : ∀ n < -(k : ℤ), u'.coeff n = 0) (hv' : ∀ n < -(l : ℤ), v'.coeff n = 0)
    (w391890 : ∀ w ≤ M, u'.coeff ((w : ℤ) - k) = ρ (u.coeff ((w : ℤ) - k)))
    (w920957 : ∀ w ≤ M, v'.coeff ((w : ℤ) - l) = ρ (v.coeff ((w : ℤ) - l))) :
    ∀ w ≤ M, (u' * v').coeff ((w : ℤ) - (k + l : ℕ)) = ρ ((u * v).coeff ((w : ℤ) - (k + l : ℕ))) := by
  intro w hw
  rw [w877196 hu' hv' w, w877196 hu w573381 w, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_mul, w391890 _ (by omega), w920957 _ (by omega)]

private theorem w120243 {R' : Type} [CommRing R'] (ρ : R →+* R') {a M : ℕ} {y : R⸨X⸩} {y' : R'⸨X⸩}
    (hy : w371391 a y) (hy' : w371391 a y') (h : ∀ w ≤ M, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)))
    (n : ℕ) : ∀ w ≤ M, (y' ^ n).coeff ((w : ℤ) - (n * a : ℕ)) = ρ ((y ^ n).coeff ((w : ℤ) - (n * a : ℕ))) := by
  induction n with
  | zero =>
    intro w _
    rw [pow_zero, pow_zero, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact w902736 ρ (w510329 hy n).2 hy.2 (w510329 hy' n).2 hy'.2 ih h

private theorem w418494 {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : w723258 a b F) :
    ∀ m ∈ F.support, m 0 * a + m 1 * b ≤ a * b := by
  intro m hm
  by_contra hlt
  push Not at hlt
  have hG : m ∉ (F - X 1 ^ a + X 0 ^ b).support := fun h => by have := hF m h; omega
  rw [MvPolynomial.notMem_support_iff] at hG
  have h1 : Finsupp.single 1 a ≠ m := by
    rintro rfl
    simp at hlt
  have h0 : Finsupp.single 0 b ≠ m := by
    rintro rfl
    simp [mul_comm] at hlt
  rw [MvPolynomial.mem_support_iff] at hm
  exact hm (by simpa [coeff_X_pow, h1, h0] using hG)

private theorem w432611 {a b : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    {F : MvPolynomial (Fin 2) R} (hF : w331596 a b y z F) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (y' z' : R'⸨X⸩) (hy' : w371391 a y') (hz' : w371391 b z')
    (h : ∀ w ≤ a * b, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧
      z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) :
    w331596 a b y' z' (map ρ F) := by
  have w353262 : w723258 a b (map ρ F) := by
    intro m hm
    have e : map ρ F - X 1 ^ a + X 0 ^ b = map ρ (F - X 1 ^ a + X 0 ^ b) := by simp
    rw [e] at hm
    exact hF.1 m (MvPolynomial.support_map_subset _ _ hm)
  refine ⟨w353262, fun i j => ?_⟩
  set n := i * a + j * b with hn
  by_cases hnab : a * b ≤ n
  · exact w465731 hy' hz' w353262 n hnab
  have hle := w418494 hF.1
  have w220495 : ∀ m ∈ F.support, (y' ^ m 0 * z' ^ m 1).coeff (-(n : ℤ)) =
      ρ ((y ^ m 0 * z ^ m 1).coeff (-(n : ℤ))) := by
    intro m hm
    have hk := hle m hm
    have w295639 := w882896.w558704 (w510329 hy (m 0)) (w510329 hz (m 1))
    have w690994 := w882896.w558704 (w510329 hy' (m 0)) (w510329 hz' (m 1))
    by_cases hnk : m 0 * a + m 1 * b < n
    · rw [w295639.2 _ (by omega), w690994.2 _ (by omega), map_zero]
    · have hw := w902736 ρ (w510329 hy (m 0)).2 (w510329 hz (m 1)).2 (w510329 hy' (m 0)).2
        (w510329 hz' (m 1)).2 (w120243 ρ hy hy' (fun w hw => (h w hw).1) (m 0))
        (w120243 ρ hz hz' (fun w hw => (h w hw).2) (m 1)) (m 0 * a + m 1 * b - n) (by omega)
      have e : ((m 0 * a + m 1 * b - n : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ) = -(n : ℤ) := by
        push_cast [Nat.cast_sub (not_lt.1 hnk)]
        ring
      rw [e] at hw
      exact hw
  rw [w191003, Finset.sum_subset (MvPolynomial.support_map_subset ρ F)]
  · rw [← map_zero ρ, ← hF.2 i j, w191003, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.coeff_map, w220495 m hm, map_mul]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]

private theorem w150339 {a b : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    {F : MvPolynomial (Fin 2) R} (hF : w723258 a b F) (t : R) (ht : a * t = 1) :
    w371391 ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F)) := by
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hd : pderiv 1 F = C (a : R) * X 1 ^ (a - 1) + pderiv 1 G := by
    rw [hFG, map_add, map_sub, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
    simp
  have hsupp : ∀ m ∈ (pderiv 1 G).support, m 0 * a + m 1 * b < (a - 1) * b := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single 1 1 ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      rw [h, zero_mul] at hm
      exact hm rfl
    have h1 := hF _ hm'
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    simp at h1
    rw [Nat.sub_mul, one_mul]
    have : m 0 * a + m 1 * b + b < a * b := by linarith
    omega
  have hE := w431628 hy hz (pderiv 1 G) hsupp
  have w172296 := w510329 hz (a - 1)
  have w107972 : aeval ![y, z] (pderiv 1 F) =
      HahnSeries.single 0 (a : R) * z ^ (a - 1) + aeval ![y, z] (pderiv 1 G) := by
    rw [hd, map_add, map_mul, aeval_C, map_pow, aeval_X, w752861]
    rfl
  refine ⟨?_, fun n hn => ?_⟩
  · rw [w107972, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ le_rfl, w172296.1]
    simp [mul_comm t, ht]
  · rw [w107972, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ hn.le, w172296.2 _ hn]
    simp

private theorem w266739 {x y : ℕ} (h : x ≤ y) : ex x ≤ ex y := by
  unfold ex
  calc (x + 2) ^ (x + 2) ≤ (y + 2) ^ (x + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w506686 (s : ℕ) :
    2 + s * (s * (2 ^ ex (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1)) *
      2 ^ (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1) + 1))) ≤ 2 ^ ex^[3] s := by
  set S := 2 ^ (s + 1) * (s + 1) with hS
  set E := S * (S + 1) with hE
  have hS2 : 2 * (s + 1) ≤ S := Nat.mul_le_mul_right _ (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have w328357 : S ≤ ex s := by
    unfold ex
    calc S ≤ (s + 2) ^ (s + 1) * (s + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
      _ = (s + 2) ^ (s + 2) := by ring
  have w818071 : E + 1 ≤ ex (ex s) := by
    have h1 : E + 1 ≤ (ex s + 2) ^ 2 := by
      have : S + 1 ≤ ex s + 2 := by omega
      calc E + 1 ≤ (S + 1) ^ 2 := by rw [hE]; nlinarith
        _ ≤ (ex s + 2) ^ 2 := Nat.pow_le_pow_left this _
    exact h1.trans (by unfold ex; exact Nat.pow_le_pow_right (by omega) (by omega))
  have w453135 : ex (E + 1) ≤ ex^[3] s := w266739 w818071
  set X := ex E with hX
  have hX2 : E + 2 ≤ X := by
    rw [hX]; unfold ex
    calc E + 2 = (E + 2) ^ 1 := (pow_one _).symm
      _ ≤ (E + 2) ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w540874 : (E + 3) * X ≤ ex (E + 1) := by
    rw [hX]; unfold ex
    calc (E + 3) * (E + 2) ^ (E + 2) ≤ (E + 3) * (E + 3) ^ (E + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (E + 1 + 2) ^ (E + 1 + 2) := by ring
  have w354342 : X + E + 1 + (2 * s + 1) ≤ ex^[3] s := by
    refine le_trans ?_ (w540874.trans w453135)
    nlinarith
  have hsq : 2 + s * s ≤ 2 ^ (2 * s + 1) := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2 : s * s < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h1
    have h3 : 2 ^ (2 * s + 1) = 2 * (2 ^ s * 2 ^ s) := by ring
    omega
  calc 2 + s * (s * (2 ^ X * 2 ^ (E + 1))) ≤ (2 + s * s) * 2 ^ (X + E + 1) := by
        have e : (2 : ℕ) ^ (X + E + 1) = 2 ^ X * 2 ^ (E + 1) := by rw [← pow_add, add_assoc]
        rw [e]
        have : 1 ≤ 2 ^ X * 2 ^ (E + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
    _ ≤ 2 ^ (2 * s + 1) * 2 ^ (X + E + 1) := Nat.mul_le_mul_right _ hsq
    _ = 2 ^ (X + E + 1 + (2 * s + 1)) := by ring
    _ ≤ 2 ^ ex^[3] s := Nat.pow_le_pow_right (by norm_num) w354342

private theorem w988540 (ν : RingSeminorm R) {ι : Type} (A : Finset ι) (f : ι → R) :
    ν (∑ i ∈ A, f i) ≤ ∑ i ∈ A, ν (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem w237285 (w848280 : w899759) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y z : R⸨X⸩}
    (ν : RingSeminorm R) (s : ℕ) (hν : ν 1 ≤ 1) (w336925 : w488775 ν s y) (hzs : w488775 ν s z) (hs : a * b ≤ s) (m : Fin 2 →₀ ℕ) :
    ν ((w358675 a b y z).coeff m) ≤ 2 ^ ex^[3] s := by
  obtain ⟨w240005, w374840, -, -, w557112⟩ := w848280 R ν hν
  set S := 2 ^ (s + 1) * (s + 1) with w677583
  set E := S * (S + 1) with w730890
  have hsS : s ≤ S := le_trans (Nat.le_succ s) (Nat.le_mul_of_pos_left _ (by positivity))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have w424931 : ∀ (T : ℕ) (u v : R⸨X⸩), s ≤ T → w488775 ν s u → w488775 ν T v → w488775 ν (2 * T + 1) (u * v) :=
    fun T u v hT hu w573381 => (w374840 T u ((w374840 s u hu).1 T hT)).2.2.2.2.1 v w573381
  have w313712 : w488775 ν s (1 : R⸨X⸩) := by
    have h := w240005 s 0 1 (by omega) (hν.trans (one_le_pow₀ (by norm_num)))
    simpa using h
  have w670458 : ∀ k, 2 * (2 ^ k * (s + 1) - 1) + 1 = 2 ^ (k + 1) * (s + 1) - 1 := by
    intro k
    have h1 : 1 ≤ 2 ^ k * (s + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    have h2 : 2 ^ (k + 1) * (s + 1) = 2 * (2 ^ k * (s + 1)) := by ring
    omega
  have hle : ∀ k, s ≤ 2 ^ k * (s + 1) - 1 := by
    intro k
    have : s + 1 ≤ 2 ^ k * (s + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    omega
  have w176754 : ∀ j, w488775 ν (2 ^ j * (s + 1) - 1) (z ^ j) := by
    intro j
    induction j with
    | zero => simpa using w313712
    | succ j ih =>
      rw [← w670458, pow_succ']
      exact w424931 _ _ _ (hle j) hzs ih
  have w462571 : ∀ i j, w488775 ν (2 ^ (i + j) * (s + 1) - 1) (y ^ i * z ^ j) := by
    intro i j
    induction i with
    | zero => simpa using w176754 j
    | succ i ih =>
      rw [show i + 1 + j = i + j + 1 by ring, ← w670458, pow_succ', mul_assoc]
      exact w424931 _ _ _ (hle (i + j)) w336925 ih
  have hmono : ∀ i j, i + j ≤ s + 1 → w488775 ν S (y ^ i * z ^ j) := by
    intro i j hij
    refine (w374840 _ _ (w462571 i j)).1 S ?_
    have : 2 ^ (i + j) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) hij
    have : 2 ^ (i + j) * (s + 1) ≤ S := Nat.mul_le_mul_right _ this
    omega
  have w639332 : ∀ u : R⸨X⸩, w488775 ν S u → ∀ q : ℕ, q ≤ S → ν (u.coeff (-(q : ℤ))) ≤ 2 ^ E := by
    intro u hu q hq
    have h := hu.2 (S - q)
    rw [show ((S - q : ℕ) : ℤ) - S = -(q : ℤ) by push_cast [Nat.cast_sub hq]; ring] at h
    refine h.trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.mul_le_mul_left _ (by omega)
  have w800715 : ∀ p : w971265 a b, (p : ℕ) < a * b := fun p => (w207387.1 p.2).1
  have hM : ∀ q p, ν (w702455 a b y z q p) ≤ 2 ^ E := by
    intro q p
    have hw := w189736 p.2
    have h0 : w443103 a b p 0 ≤ w443103 a b p 0 * a := Nat.le_mul_of_pos_right _ ha
    have h1 : w443103 a b p 1 ≤ w443103 a b p 1 * b := Nat.le_mul_of_pos_right _ hb
    have := w800715 p
    have := w800715 q
    exact w639332 _ (hmono _ _ (by omega)) q (by omega)
  have haS : a ≤ s := le_trans (Nat.le_mul_of_pos_right _ hb) hs
  have w418262 : b ≤ s := le_trans (Nat.le_mul_of_pos_left _ ha) hs
  have hr : ∀ q, ν (w698133 a b y z q) ≤ 2 ^ (E + 1) := by
    intro q
    have := w800715 q
    have hz' : w488775 ν S (z ^ a) := by simpa using hmono 0 a (by omega)
    have hy' : w488775 ν S (y ^ b) := by simpa using hmono b 0 (by omega)
    simp only [w698133, HahnSeries.coeff_sub]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [pow_succ]
    linarith [w639332 _ hz' q (by omega), w639332 _ hy' q (by omega)]
  have hcard : Fintype.card (w971265 a b) ≤ s := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_card fun n hn => Finset.mem_range.2 (w207387.1 hn).1).trans ?_
    simpa using hs
  have hadj := (w557112 (w971265 a b) (w702455 a b y z) E (hcard.trans (hsS.trans hSE)) hM).2
  set c := -(Matrix.mulVec (w702455 a b y z).adjugate (w698133 a b y z)) with hc
  have hcb : ∀ p, ν (c p) ≤ s * (2 ^ ex E * 2 ^ (E + 1)) := by
    intro p
    rw [hc, Pi.neg_apply, map_neg_eq_map]
    simp only [Matrix.mulVec, dotProduct]
    refine (w988540 ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ ex E * 2 ^ (E + 1)) fun q _ => ?_).trans ?_
    · exact (map_mul_le_mul ν _ _).trans (mul_le_mul (hadj p q) (hr q) (apply_nonneg ν _) (by positivity))
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hX : ∀ (i : Fin 2) (n : ℕ), ν ((X i ^ n : MvPolynomial (Fin 2) R).coeff m) ≤ 1 := by
    intro i n
    rw [coeff_X_pow]
    split_ifs
    · exact hν
    · simp
  have hF : (w358675 a b y z).coeff m = ((X 1 ^ a : MvPolynomial (Fin 2) R).coeff m -
      (X 0 ^ b : MvPolynomial (Fin 2) R).coeff m) + ∑ p : w971265 a b, (monomial (w443103 a b p) (c p)).coeff m := by
    rw [w358675, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_sum]
    rfl
  have hsum : ν (∑ p : w971265 a b, (monomial (w443103 a b p) (c p)).coeff m) ≤
      s * (s * (2 ^ ex E * 2 ^ (E + 1))) := by
    refine (w988540 ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((s : ℝ) * (2 ^ ex E * 2 ^ (E + 1))) fun p _ => ?_).trans ?_
    · rw [coeff_monomial]
      split_ifs
      · exact hcb p
      · simp only [map_zero]; positivity
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hnum : (2 : ℝ) + s * (s * (2 ^ ex E * 2 ^ (E + 1))) ≤ 2 ^ ex^[3] s := by
    exact_mod_cast w506686 s
  rw [hF]
  refine le_trans ?_ hnum
  refine (map_add_le_add ν _ _).trans (add_le_add ?_ hsum)
  refine (map_sub_le_add ν _ _).trans ?_
  linarith [hX 1 a, hX 0 b]

theorem w691649 : w673716 := by
  intro w848280 R _ a b y z ha hb hab hy hz
  refine ⟨⟨w358675 a b y z, w651537 hy hz,
    fun F hF => w304339 hab hy hz hF (w651537 hy hz)⟩, fun F hF => ?_⟩
  obtain rfl := w304339 hab hy hz hF (w651537 hy hz)
  refine ⟨fun R' _ ρ y' z' hy' hz' h => w432611 hy hz hF ρ y' z' hy' hz' h,
    fun t ht => w150339 hy hz hF.1 t ht, fun ν s hν w336925 hzs hs m => ?_⟩
  exact w237285 w848280 ha hb ν s hν w336925 hzs hs m

end w439130.w705092.w541206.v228379
