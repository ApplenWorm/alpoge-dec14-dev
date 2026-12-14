module
public import Q.M31110

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : w560912 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace w582300

def w326395 (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] (i : ℕ) (x : S) : WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)

theorem w109176 (i : ℕ) (x : S) (j : ℕ) : (w326395 p i x).coeff j = if j = i then x else 0 := by
  unfold w326395
  rcases lt_trichotomy j i with h | h | h
  · rw [if_neg h.ne]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ h
  · rw [if_pos h, h]
    have e := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) i 0
    rwa [zero_add, WittVector.teichmuller_coeff_zero] at e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_neg (by omega), show i + k + 1 = k + 1 + i by omega,
      WittVector.iterate_verschiebung_coeff, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]
theorem w218519 (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, w326395 p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  rw [WittVector.sum_coeff_eq_coeff_sum]
  · simp [w109176, Finset.mem_range]
  · refine fun n => ⟨?_⟩
    rintro ⟨r, -, hr⟩ ⟨s, -, hs⟩
    rw [w109176] at hr hs
    split_ifs at hr hs <;> simp_all
theorem w354802 (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), w326395 p i (a.coeff i)) :=
  w763967.2 fun j hj => by rw [w218519, if_pos (by omega)]
theorem w698046 [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  refine WittVector.ext fun k => ?_
  rcases k with _ | k <;> simp [WittVector.iterate_frobenius_coeff,
    WittVector.teichmuller_coeff_pos, (Fact.out : p.Prime).ne_zero, -map_pow]
theorem w943349 [CharP S p] (i l : ℕ) (u w : S) :
    w326395 p i u * w326395 p l w = w326395 p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold w326395
  rw [WittVector.iterate_verschiebung_mul, w698046, w698046, ← map_mul]
theorem w422464 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : w790130 Φ γ m (w326395 p i x) := by
  intro j _
  rw [w109176]
  split_ifs with h
  · rw [h]; exact hx
  · exact zero_mem _
theorem w483065 (ha : w790130 Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : w790130 Φ γ m b := by
  intro j hj
  rw [← w763967.1 h j hj]
  exact ha j hj
def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

private theorem Z.v229617 {n : ℕ} {x : WittVector p S} (hx : Z n x) (y : WittVector p S) :
    Z n (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
theorem w431641 [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [← WittVector.constantCoeff_apply, map_sub, map_pow, map_one,
      WittVector.constantCoeff_apply, h, one_pow, sub_self]
  | succ k ih =>
    rw [pow_succ p k, pow_mul]
    generalize a ^ p ^ k = b at ih ⊢
    have hp : Z 1 (p : WittVector p S) := fun j hj => by
      obtain rfl : j = 0 := by omega
      exact WittVector.coeff_p_zero p S
    have e : b ^ p - 1 = (b - 1) * ∑ i ∈ Finset.range p, (b ^ i - 1) + (b - 1) * p := by
      rw [Finset.sum_sub_distrib, ← mul_geom_sum b p]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [e]
    refine (v463352.w394201 (j := k + 1 + 1) ?_ (ih.mul hp)).1
    exact fun j hj => ih.mul (Finset.sum_induction (fun i => b ^ i - 1) (Z (k + 1))
      (fun _ _ x y => (v463352.w394201 x y).1) (fun _ _ => by simp)
      fun i _ => by simpa only [mul_geom_sum] using ih.v229617 (∑ j ∈ Finset.range i, b ^ j))
      j (by omega)
end w582300

theorem w265716.toR (hm : Monotone Φ.F) (ha : w265716 Φ γ m a) : w790130 Φ γ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)
theorem w790130.toI (hm : Monotone Φ.F) (ha : w790130 Φ γ m a) : w265716 Φ (γ + m) m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)

private theorem w790130.v036057 (hm : Monotone Φ.F) (ha : w790130 Φ γ m a) {j : ℕ} (hj : j ≤ m) :
    w265716 Φ (γ + j) j a :=
  fun i hi => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha i (hi.trans hj))

theorem w790130.add (hm : Monotone Φ.F) (ha : w790130 Φ γ m a) (hb : w790130 Φ γ m b) : w790130 Φ γ m (a + b) :=
  fun j hj => (w265716.add (w790130.v036057 hm ha hj) (w790130.v036057 hm hb hj)) j le_rfl
theorem w790130.v078602 (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, w790130 Φ γ m (c i)) : w790130 Φ γ m (∑ i ∈ t, c i) :=
  fun j hj => (w265716.v078602 fun i hi => w790130.v036057 hm (h i hi) hj) j le_rfl
theorem w790130.mul [CharP S p] (hm : Monotone Φ.F) (ha : w790130 Φ γ m a) (hb : w790130 Φ δ m b) :
    w790130 Φ (γ + δ) m (a * b) := by
  refine w582300.w483065 (a := (∑ i ∈ Finset.range (m + 1), w582300.w326395 p i (a.coeff i)) *
    ∑ l ∈ Finset.range (m + 1), w582300.w326395 p l (b.coeff l)) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine w790130.v078602 hm fun i hi => w790130.v078602 hm fun l hl => ?_
    have hi' := Finset.mem_range.1 hi
    have hl' := Finset.mem_range.1 hl
    rw [w582300.w943349]
    refine w582300.w422464 ?_
    have hx := Φ.pow (ha i (by omega)) (p ^ l)
    have hy := Φ.pow (hb l (by omega)) (p ^ i)
    convert Φ.mul hx hy using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← w582300.w354802 a m, ← w582300.w354802 b m]
theorem w790130.pow [CharP S p] (hm : Monotone Φ.F) (ha : w790130 Φ 0 m a) (r : ℕ) : w790130 Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact w265716.v122109.toR hm
  | succ r ih =>
    rw [pow_succ]
    have e := w790130.mul hm ih ha
    rwa [add_zero] at e
theorem w790130.v089970 [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, w790130 Φ γ m (z i)) (i : Fin n) :
    w790130 Φ γ m (v089970 B z i) := by
  show w790130 Φ γ m (∑ j, (B.map (w220534 p k S)) i j * z j)
  refine w790130.v078602 hm fun j _ => ?_
  have e := w790130.mul hm ((w265716.w220534 hk (B i j)).toR hm) (hz j)
  rwa [zero_add] at e
theorem w189424 [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := w582300.w431641 h m
  have e : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = WittVector.truncate (m + 1) 0 :=
    w763967.2 fun j hj => by rw [WittVector.zero_coeff]; exact hz j (by omega)
  rwa [map_sub, map_one, map_zero, sub_eq_zero] at e
end w548559
