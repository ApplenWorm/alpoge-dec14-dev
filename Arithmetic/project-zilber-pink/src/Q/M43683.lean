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
  | succ r ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, ih]
theorem w282287 {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (w573381 : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.div_add_mod a (p ^ m), pow_add, pow_mul]
  rw [map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m), w189424 w573381, one_pow, one_mul]
omit [Fact p.Prime] in
theorem w395379 {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    w261492 p (fun j => a.coeff j) = a :=
  WittVector.ext fun j => by rcases j with _ | j <;> simp [w261492, ha]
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
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  have hτ := hΦ.ne
  obtain ⟨u, w336062, w862832⟩ : ∃ u, Z = WittVector.teichmuller p τ * u ∧
      u = WittVector.teichmuller p τ⁻¹ * Z :=
    ⟨_, by rw [← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ hτ, map_one,
      one_mul], rfl⟩
  have hu0 : u.coeff 0 = 1 := by rw [w862832, w704070]; simp [w019127, hτ]
  have hu1 : w265716 Φ 1 m u := by rw [w862832]; exact (w265716.mul (w265716.w742607 hΦ.inv) w512847).v712382 (add_zero 1)
  have w020529 : w790130 Φ 0 m u := fun j hj => by
    rcases j with _ | j
    · simpa [hu0] using Φ.one
    · exact hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (hu1 _ hj)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K, ∀ i, c i = (Z ^ e i * S i + η i).coeff 0 := ⟨_, fun _ => rfl⟩
  have hq : ∀ i, Φ.U ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i =>
    hΦ.loc _ _ (hS0 i) (hm (by have := hE i; simp only [pow_zero, mul_one]; omega)
      (Φ.mul (hη i 0 (Nat.zero_le _)) (Φ.pow hΦ.inv (e i))))
  have hc' : ∀ i, c i = τ ^ e i * ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i => by
    rw [hc, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, w114204, w019127]
    linear_combination (-(η i).coeff 0) * mul_inv_cancel₀ (pow_ne_zero (e i) hτ)
  have w076920 : ∀ i, c i ≠ 0 := fun i => by rw [hc' i]; exact mul_ne_zero (pow_ne_zero _ hτ) (hq i).1
  obtain ⟨B, w259668⟩ : ∃ B : _ → WittVector p K,
      ∀ i, B i = WittVector.teichmuller p (c i)⁻¹ * (Z ^ e i * S i + η i) := ⟨_, fun _ => rfl⟩
  have hAB : ∀ i, Z ^ e i * S i + η i = WittVector.teichmuller p (c i) * B i := fun i => by
    rw [w259668 i, ← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ (w076920 i),
      map_one, one_mul]
  have hB0 : ∀ i, (B i).coeff 0 = 1 := fun i => by
    rw [w259668 i, w704070, ← hc i]; simp [w076920 i]
  obtain ⟨G, w779249⟩ : ∃ G : _ → WittVector p K, ∀ i, G i =
      WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * u ^ (p ^ m * e i - e i) := ⟨_, fun _ => rfl⟩
  have hpe : ∀ k : ℕ, k + (p ^ m * k - k) = p ^ m * k := fun k =>
    Nat.add_sub_of_le (Nat.le_mul_of_pos_left k (pow_pos hp.pos m))
  have w489823 : ∀ i, WittVector.truncate (m + 1) (B i) =
      WittVector.truncate (m + 1) (u ^ e i * G i) := fun i => by
    have e1 : B i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i := by
      simp only [w259668 i, w336062, mul_pow, ← map_pow, map_mul]; ring
    have e2 : u ^ e i * G i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * (u ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, w779249 i]; ring
    rw [e1, e2, map_add, map_add, map_mul (WittVector.truncate (m + 1))
      (WittVector.teichmuller p (c i)⁻¹ * η i), map_pow, w189424 hu0, one_pow, mul_one]
  have w736210 : ∀ i, (G i).coeff 0 = 1 := fun i => by
    simpa [hB0, WittVector.mul_coeff_zero, w114204, hu0] using
      (w763967.1 (w489823 i) 0 (Nat.zero_le m)).symm
  have w669937 : ∀ i, w265716 Φ 0 m (G i) := fun i => by
    rw [w779249 i]
    refine (w265716.mul (w265716.w742607 (γ := 0) ?_) (hS i)).add ((w790130.toI hm
      (w790130.mul hm (w265716.toR hm (w265716.mul (w265716.w742607 (γ := e i) ?_) (hη i))) (w790130.pow hm w020529 _))).mono
        hm (by have := hE i; omega))
    · rw [hc' i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hτ), one_mul]
      exact (hq i).2.2
    · rw [hc' i, mul_inv, ← inv_pow]; simpa using Φ.mul (Φ.pow hΦ.inv (e i)) (hq i).2.2
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_of_coprime 1
    (Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm) (pow_pos hp.pos m).ne'
  obtain ⟨R, w528665⟩ : ∃ R, R = G i0 ^ a := ⟨_, rfl⟩
  have w221876 : R.coeff 0 = 1 := by rw [w528665, w114204, w736210, one_pow]
  have hRI : w265716 Φ 0 m R := by rw [w528665]; simpa using w265716.pow (w669937 i0) a
  obtain ⟨v, w624778⟩ : ∃ v, v = u * R := ⟨_, rfl⟩
  have w074818 : WittVector.truncate (m + 1) (v ^ e i0) = WittVector.truncate (m + 1) (B i0) := by
    rw [w489823 i0, w624778, mul_pow, map_mul, map_mul, w528665, ← pow_mul', w282287 (w736210 i0), ha,
      ← w282287 (w736210 i0), pow_one]
  obtain ⟨D, w296089⟩ : ∃ D : _ → WittVector p K, ∀ i, D i = G i * R ^ (p ^ m * e i - e i) :=
    ⟨_, fun _ => rfl⟩
  have w889214 : ∀ i, WittVector.truncate (m + 1) (v ^ e i * D i) =
      WittVector.truncate (m + 1) (B i) := fun i => by
    have w694113 : v ^ e i * D i = u ^ e i * G i * (R ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, w624778, w296089 i]; ring
    rw [w694113, w489823 i, map_mul (WittVector.truncate (m + 1)) (u ^ e i * G i),
      map_pow (WittVector.truncate (m + 1)) (R ^ p ^ m), w189424 w221876, one_pow, mul_one]
  obtain ⟨y, hy0, w358124, hyi⟩ : ∃ y : V n → K, (∀ i, y (i, 0) = c i) ∧
      (∀ j, j ≠ 0 → y (i0, j) = v.coeff j) ∧
      (∀ i j, i ≠ i0 → j ≠ 0 → y (i, j) = (D i).coeff j) :=
    ⟨fun x => if x.2 = 0 then c x.1 else if x.1 = i0 then v.coeff x.2 else (D x.1).coeff x.2,
      fun i => by simp, fun j hj => by simp [hj], fun i j hi hj => by simp [hi, hj]⟩
  have w313712 : ∀ i (w : WittVector p K), w.coeff 0 = 1 →
      (∀ j, j ≠ 0 → y (i, j) = w.coeff j) → w261492 p (fun j => y (i, j)) = w := fun i w hw h =>
    WittVector.ext fun j => by rcases j with _ | j <;> simp [w261492, hw, h]
  have hv1 := w313712 i0 v (by rw [w624778, WittVector.mul_coeff_zero, hu0, w221876, one_mul]) w358124
  refine ⟨y, fun i => by rw [hy0, hc' i]; simpa using Φ.mul (Φ.pow hΦ.mem (e i)) (hq i).2.1,
    fun i j hj1 hjm => ?_, fun i => ?_⟩
  · have hj0 : j ≠ 0 := by omega
    by_cases hi : i = i0
    · rw [hi, w358124 j hj0, w624778]; simpa [w961203, hj0] using w265716.mul hu1 hRI j hjm
    · rw [hyi i j hi hj0, w296089 i]
      simpa [w961203, hi] using (w669937 i).mul (w265716.pow hRI _) j hjm
  · rw [hAB i, map_mul]
    unfold w667821
    by_cases hi : i = i0
    · subst hi
      rw [← w074818, if_pos rfl, mul_one, hy0, hv1, map_mul]
    · rw [← w889214 i, if_neg hi, hy0, hv1, w313712 i (D i) (by
        rw [w296089 i, WittVector.mul_coeff_zero, w114204, w736210, w221876, one_pow, one_mul])
          (fun j hj => hyi i j hi hj), mul_assoc,
        map_mul (WittVector.truncate (m + 1)) (WittVector.teichmuller p (c i))]
end w548559
