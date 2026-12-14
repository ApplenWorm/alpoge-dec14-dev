module
public import P.M40232

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w607030.w870249
open MvPolynomial w439130.V.w618655

variable {S : Type} [Field S]

theorem w829185 {k : Type} [Ring k] (p : ℕ) [CharP k p] {c : ℤ} (hc : c ≠ 0) (hlt : c.natAbs < p) :
    (c : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p]
  intro h
  exact hc (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hlt))

theorem w775949 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 s P) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ 2 ^ s := by
  by_cases hm : m ∈ P.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) h.2
  · simp [MvPolynomial.notMem_support_iff.mp hm]

theorem w743875 {σ k : Type} [Field k] (p : ℕ) [CharP k p] {s : ℕ} {P : MvPolynomial σ ℤ}
    (h : v992012 s P) (hp : 2 ^ s < p) {m : σ →₀ ℕ} (hm : P.coeff m ≠ 0) :
    (map (Int.castRingHom k) P).coeff m ≠ 0 := by
  rw [coeff_map]
  simpa using w829185 (k := k) p hm (lt_of_le_of_lt (w775949 h m) hp)

theorem w022776 {σ k : Type} [Field k] (p : ℕ) [CharP k p] {s : ℕ} {P : MvPolynomial σ ℤ}
    (h : v992012 s P) (hp : 2 ^ s < p) (hP : P ≠ 0) : map (Int.castRingHom k) P ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hP
  intro h0
  exact w743875 p h hp hm (by rw [h0]; simp)

theorem w104209 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (g : MvPolynomial σ ℤ) : φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem w954271 (p : ℕ) [Fact p.Prime] [CharP S p] (O : ValuationSubring S) (n : ℕ) :
    (n : S)⁻¹ ∈ O := by
  have : (n : S)⁻¹ = (((n : ZMod p)⁻¹).val : S) := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) S) n, ← map_inv₀, ← map_natCast (ZMod.castHom (dvd_refl p) S),
      ZMod.natCast_zmod_val]
  rw [this]
  exact natCast_mem O _

theorem w937454 {A : Type} [CommRing A] {p : ℕ} (O : ValuationSubring S) {π : A →+* S} {δ : A → S}
    (h : v160468.w221475 p π 1 δ) (n : ℕ) : δ n ∈ O := by
  induction n with
  | zero => rw [Nat.cast_zero, h.v558892]; exact zero_mem O
  | succ n ih =>
    rw [Nat.cast_succ, h.map_add, h.v117787, map_natCast, map_one]
    refine sub_mem (add_mem ih (zero_mem _)) (mul_mem (one_mem _) ?_)
    unfold v160468.v978183
    exact sum_mem fun i _ => mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (one_mem _) _)) (natCast_mem _ _)

theorem w496037 {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP S p] (O : ValuationSubring S)
    {π : A →+* S} {δ : A → S} (h : v160468.w221475 p π 1 δ) (n : ℕ) (e : A) (hn : (n : S) ≠ 0)
    (he : π e ∈ O) (w713276 : δ (n * e) ∈ O) : δ e ∈ O := by
  have key : δ e = (δ (n * e) - π e ^ p * δ n) * ((n : S)⁻¹) ^ p := by
    rw [h.map_mul, map_natCast, add_sub_cancel_right, inv_pow, mul_comm ((n : S) ^ p),
      mul_inv_cancel_right₀ (pow_ne_zero p hn)]
  rw [key]
  exact mul_mem (sub_mem w713276 (mul_mem (pow_mem he _) (w937454 O h n))) (pow_mem (w954271 p O n) _)

theorem w671795 (O : ValuationSubring S) {q : Polynomial S} (hq : q.Monic) (hc : ∀ i, q.coeff i ∈ O)
    {r : S} (hr : q.eval r = 0) : r ∈ O := by
  have hl : q ∈ Polynomial.lifts (algebraMap O S) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 fun i => ⟨⟨q.coeff i, hc i⟩, rfl⟩
  obtain ⟨q', w100917, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hint : IsIntegral O r := ⟨q', hq', by rw [← Polynomial.eval_map, w100917, hr]⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← ha]
  exact a.2

theorem w263771 {κ μ : Type} [Fintype κ] [DecidableEq κ] (O : ValuationSubring S) (r : ℕ)
    (rel : μ → MvPolynomial κ ℤ) (z : κ → O) (h : w106353 r rel (fun k => IsLocalRing.residue O (z k)) (· ≠ 0)) :
    w106353 r rel (fun k => (z k : S)) (O.valuation · = 1) := by
  obtain ⟨B, e, hcard, w557112⟩ := h
  refine ⟨B, e, hcard, ?_⟩
  set w463224 : Matrix B B O := Matrix.of fun i j : B => aeval z (pderiv (j : κ) (rel (e i)))
  have hS : (Matrix.of fun i j : B => aeval (fun k => (z k : S)) (pderiv (j : κ) (rel (e i)))).det =
      algebraMap O S w463224.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w463224]
    rw [w104209]
    rfl
  have hR : IsLocalRing.residue O w463224.det ≠ 0 := by
    rw [RingHom.map_det]
    convert w557112 using 2
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w463224]
    rw [w104209]
  rw [hS]
  refine le_antisymm (O.valuation_le_one _) (not_lt.mp fun hlt => hR ?_)
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 hlt)

theorem w232124 {Q : Type} [Fintype Q] (O : ValuationSubring S) (e : Q → S) (l : Q → ℤ)
    (he : ∀ q, e q ∈ O) (h : ¬ O.valuation (∑ q, (l q : S) * e q) < 1) : ∃ q, O.valuation (e q) = 1 := by
  by_contra w713276
  push_neg at w713276
  apply h
  refine Valuation.map_sum_lt _ one_ne_zero fun q _ => ?_
  rw [map_mul]
  calc O.valuation (l q : S) * O.valuation (e q) ≤ 1 * O.valuation (e q) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (intCast_mem O _)) _
    _ = O.valuation (e q) := one_mul _
    _ < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (he q)) (w713276 q)

theorem w237097 (O : ValuationSubring S) (p : ℕ) {m xa w698452 w471388 w478759 μ : S} (hM : O.valuation (m * xa) = 1)
    (w686179 : m ^ p * w471388 + xa ^ p * μ ∈ O) (w148147 : m ^ p * w478759 + w698452 ^ p * μ ∈ O) (w718680 : m * w698452 ∈ O) :
    (xa ^ p * w478759 - w698452 ^ p * w471388) / xa ^ (2 * p) ∈ O := by
  have w646646 : m * xa ≠ 0 := by
    intro h
    rw [h, map_zero] at hM
    exact zero_ne_one hM
  have hm : m ≠ 0 := left_ne_zero_of_mul w646646
  have hxa : xa ≠ 0 := right_ne_zero_of_mul w646646
  have hinv : (m * xa)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, hM, inv_one]
  have w487710 : m * xa ∈ O := O.mem_of_valuation_le_one _ hM.le
  have key : (xa ^ p * w478759 - w698452 ^ p * w471388) / xa ^ (2 * p) =
      ((m * xa) ^ p * (m ^ p * w478759 + w698452 ^ p * μ) - (m * w698452) ^ p * (m ^ p * w471388 + xa ^ p * μ)) *
        (m * xa)⁻¹ ^ (2 * p) := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hxa) (pow_ne_zero _ w646646)]
    ring
  rw [key]
  exact mul_mem (sub_mem (mul_mem (pow_mem w487710 _) w148147) (mul_mem (pow_mem w718680 _) w686179)) (pow_mem hinv _)

theorem w875513 (O : ValuationSubring S) (p ρ b : ℕ) {c' w139685 w541791 ta w615437 w152509 T : S}
    (w387345 : O.valuation (c' * w139685 ^ p) ≤ O.valuation (w152509 ^ p * ta ^ (p * ρ + b)))
    (hθ : O.valuation w541791 ≤ O.valuation ta) (h1 : 1 ≤ O.valuation ta)
    (hs1 : T * w152509 * ta ^ ρ * ta ∈ O) (w344415 : T * w615437 * ta ^ ρ * ta ∈ O) :
    c' * (w139685 * w541791) ^ p * w615437 ^ b * T ^ (p + b) ∈ O := by
  rw [← O.valuation_le_one_iff]
  have e1 : c' * (w139685 * w541791) ^ p * w615437 ^ b * T ^ (p + b) * ta ^ (ρ * b) =
      (c' * w139685 ^ p) * (w541791 ^ p * w615437 ^ b * T ^ (p + b) * ta ^ (ρ * b)) := by ring
  have e2 : (w152509 ^ p * ta ^ (p * ρ + b)) * (ta ^ p * w615437 ^ b * T ^ (p + b) * ta ^ (ρ * b)) =
      (T * w152509 * ta ^ ρ * ta) ^ p * (T * w615437 * ta ^ ρ * ta) ^ b := by ring
  have hle : O.valuation (c' * (w139685 * w541791) ^ p * w615437 ^ b * T ^ (p + b) * ta ^ (ρ * b)) ≤ 1 := by
    rw [e1, map_mul]
    calc O.valuation (c' * w139685 ^ p) * O.valuation (w541791 ^ p * w615437 ^ b * T ^ (p + b) * ta ^ (ρ * b))
        ≤ O.valuation (w152509 ^ p * ta ^ (p * ρ + b)) *
            O.valuation (ta ^ p * w615437 ^ b * T ^ (p + b) * ta ^ (ρ * b)) := by
          refine mul_le_mul' w387345 ?_
          simp only [map_mul, map_pow]
          exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hθ p) _) _) _
      _ = O.valuation ((T * w152509 * ta ^ ρ * ta) ^ p * (T * w615437 * ta ^ ρ * ta) ^ b) := by rw [← map_mul, e2]
      _ ≤ 1 := by
          rw [map_mul, map_pow, map_pow]
          exact (mul_le_mul' (pow_le_one₀ zero_le' ((O.valuation_le_one_iff _).2 hs1))
            (pow_le_one₀ zero_le' ((O.valuation_le_one_iff _).2 w344415))).trans_eq (one_mul 1)
  rw [map_mul] at hle
  calc O.valuation (c' * (w139685 * w541791) ^ p * w615437 ^ b * T ^ (p + b))
      = O.valuation (c' * (w139685 * w541791) ^ p * w615437 ^ b * T ^ (p + b)) * 1 := (mul_one _).symm
    _ ≤ O.valuation (c' * (w139685 * w541791) ^ p * w615437 ^ b * T ^ (p + b)) * O.valuation (ta ^ (ρ * b)) := by
        refine mul_le_mul_right ?_ _
        rw [map_pow]
        exact one_le_pow₀ h1
    _ ≤ 1 := hle

end w439130.w611278.w960669.w607030.w870249
