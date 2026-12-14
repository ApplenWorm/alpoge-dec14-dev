module
public import Q.M38002
public import Q.M54411

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : w560912 K} {τ : K}

namespace w867448

theorem w114204 {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem w282287 {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (w573381 : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    w189424 w573381, one_pow, mul_one]

omit [Fact p.Prime] in
theorem w395379 {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    w261492 p (fun j => a.coeff j) = a := by
  ext j
  simp only [w261492, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl

end w867448

open w867448 in
theorem w345638 (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (w512847 : w265716 Φ 0 m Z) (w019127 : Z.coeff 0 = τ) (hS : ∀ i, w265716 Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, w265716 Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (w961203 p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (w667821 p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have w654578 : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have w336062 : Z = t τ * u := by rw [hu, ← mul_assoc, w654578, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, w019127,
      inv_mul_cancel₀ hΦ.ne]
  have w560246 : w265716 Φ 1 m u := by
    have := (w265716.w742607 (p := p) (m := m) hΦ.inv).mul w512847
    simpa using this
  have w020529 : w790130 Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (w560246 j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have w527694 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have w857782 : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, w189424 hu0, one_pow]
  have w952656 : ∀ r : ℕ, w265716 Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (w790130.pow hm w020529 ((p ^ m - 1) * r)).toI hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have w946691 : ∀ i, w265716 Φ (-1) m (ζ i) := by
    intro i
    have h := ((w265716.pow (w265716.w742607 (p := p) (m := m) hΦ.inv) (e i)).mul (w952656 (e i))).mul (hη i)
    refine w265716.mono hm h ?_
    have := hE i
    push_cast
    omega
  have w963464 : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, w654578, one_pow, one_mul, map_mul, w857782, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have w924187 : ∀ i, w265716 Φ 0 m (S' i) := fun i => (hS i).add ((w946691 i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have w372342 : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using w946691 i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with w573381
  have w961853 : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [w573381, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (w372342 i).1
  have w421000 : ∀ i, w265716 Φ 0 m (v i) := by
    intro i
    simpa using (w265716.w742607 (p := p) (m := m) (w372342 i).2.2).mul (w924187 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with w605702
  have w137697 : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (w372342 i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [w605702, t]; rw [map_mul, map_pow]
      rw [this]; simp only [w573381, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, w963464, w336062, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with w681963
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have w446516 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [w681963, ← pow_succ', Nat.sub_add_cancel w446516]
    exact this
  set ρ := v i0 ^ e' with hρ
  have w401770 : ρ.coeff 0 = 1 := by rw [hρ, w114204, w961853, one_pow]
  set u' := u * ρ with hu'
  have w343311 : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, w401770, one_mul]
  have w338763 : w265716 Φ 1 m u' := by
    simpa using w560246.mul (w265716.pow (w421000 i0) e' : w265716 Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have w619794 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, w961853, w114204, w401770, one_pow, one_mul]
  have w612831 : ∀ i, w265716 Φ 0 m (v' i) := by
    intro i
    simpa using (w421000 i).mul (w265716.pow (w265716.pow (w421000 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, if_pos rfl, w605702]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (w372342 i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, if_neg hj0, w961203]
    by_cases hi : i = i0
    · subst hi
      simp only [if_true, true_and, if_pos hj0]
      simpa using w338763 j hjm
    · rw [if_neg (fun h => hi h.1), if_neg hi]
      simpa using w612831 i j hjm
  · intro i
    have w313712 : w261492 p (fun j => y (i0, j)) = u' := by
      rw [← w395379 u' w343311]; ext j
      rcases j with _ | j
      · simp [w261492, WittVector.coeff_mk]
      · simp [w261492, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [w137697 i]
    simp only [w667821, w313712, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        w282287 (w961853 i) (e' * e i), mul_comm e' (e i), hee, ← w282287 (w961853 i), pow_one]
      simp only [T, t, mul_assoc]
    · have w220635 : w261492 p (fun j => y (i, j)) = v' i := by
        rw [← w395379 (v' i) (w619794 i)]; ext j
        rcases j with _ | j
        · simp [w261492, WittVector.coeff_mk]
        · simp [w261492, WittVector.coeff_mk, y, hi]
      rw [if_neg hi, w220635, hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, w189424 w401770, one_pow, mul_one]

end w548559
