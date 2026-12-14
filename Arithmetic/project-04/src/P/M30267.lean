module
public import P.M41613

@[expose] public section

noncomputable section
namespace w439130.w534333
open w439130.V w439130.V.w618655 w439130.v875870

namespace w899844

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K}

private theorem v520641 (d : Derivation ℚ K K) (M : ℕ) (a b : K) :
    (⇑d)^[M] (a + b) = (⇑d)^[M] a + (⇑d)^[M] b := by
  induction M generalizing a b with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, map_add, ih]

private theorem w403190 (d : Derivation ℚ K K) (q : ℚ) (k : ℕ) : (⇑d)^[k + 1] (q : K) = 0 := by
  rw [Function.iterate_succ_apply, ← eq_ratCast (algebraMap ℚ K) q, d.map_algebraMap]
  exact Function.iterate_fixed (map_zero d) k

private theorem w182935 (hq : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (h : q ≠ 0) : O.valuation (q : K) = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff _).2 (hq q))
  have := (O.valuation_le_one_iff _).2 (hq q⁻¹)
  rwa [Rat.cast_inv, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Rat.cast_ne_zero.2 h))] at this

private theorem w103287 {d : Derivation ℚ K K} {M : ℕ} {a b : K} (ha : ∀ k ≤ M, (⇑d)^[k] a ∈ O)
    (hb : ∀ k ≤ M, (⇑d)^[k] b ∈ O) : ∀ k ≤ M, (⇑d)^[k] (a + b) ∈ O := fun k hk => by
  rw [v520641]; exact add_mem (ha k hk) (hb k hk)

private theorem w610430 {d : Derivation ℚ K K} : ∀ (M : ℕ) {a b : K}, (∀ k ≤ M, (⇑d)^[k] a ∈ O) →
    (∀ k ≤ M, (⇑d)^[k] b ∈ O) → ∀ k ≤ M, (⇑d)^[k] (a * b) ∈ O
  | 0, a, b, ha, hb, k, hk => by
    obtain rfl : k = 0 := by omega
    exact mul_mem (ha 0 le_rfl) (hb 0 le_rfl)
  | M + 1, a, b, ha, hb, k, hk => by
    cases k with
    | zero => exact mul_mem (ha 0 (Nat.zero_le _)) (hb 0 (Nat.zero_le _))
    | succ k =>
      have ha' : ∀ k ≤ M, (⇑d)^[k] a ∈ O := fun k hk => ha k (by omega)
      have hb' : ∀ k ≤ M, (⇑d)^[k] b ∈ O := fun k hk => hb k (by omega)
      have hda : ∀ k ≤ M, (⇑d)^[k] (d a) ∈ O := fun k hk => by
        rw [← Function.iterate_succ_apply]; exact ha (k + 1) (by omega)
      have hdb : ∀ k ≤ M, (⇑d)^[k] (d b) ∈ O := fun k hk => by
        rw [← Function.iterate_succ_apply]; exact hb (k + 1) (by omega)
      rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact w103287 (w610430 M ha' hdb) (w610430 M hb' hda) k (by omega)

private theorem w902124 {n M : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n} {y : K}
    (hq : ∀ q : ℚ, (q : K) ∈ O) (hz : ∀ l, z l ∈ O) (hD : w513250 D z) (hy : ∀ k ≤ M, (⇑(D i))^[k] y ∈ O)
    {c : K} (hc : c ∈ Algebra.adjoin ℚ (insert y (Set.range z))) : ∀ k ≤ M, (⇑(D i))^[k] c ∈ O := by
  have w775088 : ∀ (q : ℚ) (k : ℕ), (⇑(D i))^[k] (q : K) ∈ O := fun q k => by
    cases k with
    | zero => exact hq q
    | succ k => rw [w403190]; exact zero_mem O
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨l, rfl⟩
    · exact hy
    · intro k _
      cases k with
      | zero => exact hz l
      | succ k =>
        rw [Function.iterate_succ_apply, hD i l]
        split_ifs
        · simpa using w775088 1 k
        · simpa using w775088 0 k
  | algebraMap q => intro k _; rw [eq_ratCast]; exact w775088 q k
  | add x x' _ _ hx hx' => exact w103287 hx hx'
  | mul x x' _ _ hx hx' => exact w610430 M hx hx'

variable {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

private theorem w119194 (hS : w991617) (hO : w930170) (hL : w780792) (ht : IsTranscendenceBasis ℚ z)
    (hD : w513250 D z) (hA : v464271 O z i) {a : K} (ha : a ≠ 0) (hlt : O.valuation a < 1) :
    O.valuation a = O.valuation (z i) * O.valuation (D i a) := by
  obtain ⟨h, hh⟩ := (hS K n z).2 ht a
  obtain ⟨e, c, he, hc, w682459⟩ := (hO K O n h z i a ht.1 (hA h) hh ha).2 hlt
  obtain ⟨⟨hq, -⟩, -, -⟩ := hA 0
  have w333658 : z i ≠ 0 := ht.1.ne_zero i
  have w378090 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 w333658
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  set η := a ^ (e + 1) / z i ^ (c + 1) with hη
  have w458178 : η ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ w333658)
  have w356054 : O.valuation η = 1 := by
    rw [hη, map_div₀, map_pow, map_pow, w682459, div_self (pow_ne_zero _ w378090)]
  have w463900 := hL K O n z D i ht hD hA
  obtain ⟨w047094, -⟩ := w463900 a |>.1
  obtain ⟨-, w003476⟩ := w463900 η |>.1
  replace w003476 := w003476 trivial w356054
  simp only [Derivation.smul_apply, smul_eq_mul] at w047094 w003476
  have w741803 : η * z i ^ (c + 1) = a ^ (e + 1) := div_mul_cancel₀ _ (pow_ne_zero _ w333658)
  have w441784 : D i (z i) = 1 := by simpa using hD i i
  have h1 : D i (a ^ (e + 1)) = D i (η * z i ^ (c + 1)) := by rw [w741803]
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, w441784] at h1
  simp only [nsmul_eq_mul, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h1
  push_cast at h1
  set w := z i * D i η / η
  set u := z i * D i a / a with hu'
  have hw : w * η = z i * D i η := div_mul_cancel₀ _ w458178
  have hu : u * a = z i * D i a := div_mul_cancel₀ _ ha
  have w759487 : (((c + 1 : ℕ) : ℚ) : K) = ((e : K) + 1) * u - w := by
    have w713276 : η * a * z i ^ (c + 1) ≠ 0 := mul_ne_zero (mul_ne_zero w458178 ha) (pow_ne_zero _ w333658)
    apply mul_right_cancel₀ w713276
    push_cast
    linear_combination (a * z i ^ (c + 1)) * hw - ((e + 1) * η * z i ^ (c + 1)) * hu - (z i * a) * h1 -
      ((e + 1) * z i * D i a) * w741803
  have hu1 : O.valuation u = 1 := by
    by_contra w713276
    have hlt' : O.valuation u < 1 := lt_of_le_of_ne w047094 w713276
    have he1 : O.valuation ((e : K) + 1) = 1 := by
      have := w182935 hq (q := ((e + 1 : ℕ) : ℚ)) (by positivity)
      simpa using this
    have hsum : O.valuation (((e : K) + 1) * u - w) < 1 :=
      Valuation.map_sub_lt _ (by rw [map_mul, he1, one_mul]; exact hlt') w003476
    rw [← w759487, w182935 hq (by positivity)] at hsum
    exact lt_irrefl _ hsum
  rw [hu', map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 ha), map_mul] at hu1
  exact hu1.symm

private theorem w816235 (hS : w991617) (hO : w930170) (hL : w780792) (ht : IsTranscendenceBasis ℚ z)
    (hD : w513250 D z) (hA : v464271 O z i) (k : ℕ) : ∀ a : K, (∀ j ≤ k, (⇑(D i))^[j] a ∈ O) →
    a / z i ^ k ∉ O → ∃ j : ℕ, O.valuation a = O.valuation (z i) ^ j := by
  have w378090 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ht.1.ne_zero i)
  induction k with
  | zero => intro a ha hn; exact absurd (by simpa using ha 0 le_rfl) hn
  | succ k ih =>
    intro a ha hn
    have ha0 : a ∈ O := ha 0 (Nat.zero_le _)
    have w713276 : a ≠ 0 := by rintro rfl; exact hn (by simpa using zero_mem O)
    rcases lt_or_eq_of_le ((O.valuation_le_one_iff a).2 ha0) with hlt | heq
    · have hva := w119194 hS hO hL ht hD hA w713276 hlt
      have w157548 : O.valuation (a / z i ^ (k + 1)) = O.valuation (D i a / z i ^ k) := by
        rw [map_div₀, map_div₀, map_pow, map_pow, hva, pow_succ, mul_comm (O.valuation (z i) ^ k),
          mul_div_mul_left _ _ w378090]
      obtain ⟨j, hj⟩ := ih (D i a)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact ha (j + 1) (by omega))
        (fun hm => hn ((O.valuation_le_one_iff _).1 (w157548 ▸ (O.valuation_le_one_iff _).2 hm)))
      exact ⟨j + 1, by rw [hva, hj, pow_succ, mul_comm]⟩
    · exact ⟨0, by rw [heq, pow_zero]⟩

private theorem w755433 {N : ℕ} {y : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)} (hS : w991617)
    (hF : v668093) (hO : w930170) (hL : w780792) (hC : v215566) (ht : IsTranscendenceBasis ℚ z)
    (hD : w513250 D z) (hA : v464271 O z i) (hW : w153433 z y W)
    (hN : z i ^ N / w492717 z y W.derivative ∈ O) (hy : ∀ k ≤ N + 1, (⇑(D i))^[k] y ∈ O) {a : K}
    (hlt : O.valuation a < 1) : a / z i ∈ O := by
  obtain ⟨h, hh⟩ := (hS K n z).2 ht a
  have w278159 : a ∈ O := (O.valuation_le_one_iff a).1 hlt.le
  obtain ⟨b, -, w916838, hb1⟩ := hF K O n h z i a ht.1 (hA h) hh w278159
  obtain ⟨⟨hq, w490566⟩, w483633, -⟩ := hA 0
  have w333658 : z i ≠ 0 := ht.1.ne_zero i
  have w378090 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 w333658
  have w486942 : w492717 z y W.derivative ≠ 0 := by obtain ⟨-, -, hd, -⟩ := hW; exact hd
  have w055743 : b ≠ 0 := by rintro rfl; simp at hb1
  have hβ := w902124 hq w490566 hD hy (hC K n z y W ht.1 hW (b * a) w916838)
  have hd := w902124 hq w490566 hD hy (hC K n z y W ht.1 hW 1 isIntegral_one)
  rw [mul_one] at hd
  suffices hm : b * a / z i ∈ O by
    have w804725 : b⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hb1, inv_one])
    have he : a / z i = b⁻¹ * (b * a / z i) := by field_simp
    rw [he]; exact mul_mem w804725 hm
  by_contra hm
  have h1 : w492717 z y W.derivative * (b * a) / z i ^ (N + 1) ∉ O := fun h' => hm (by
    have he : b * a / z i = (z i ^ N / w492717 z y W.derivative) *
        (w492717 z y W.derivative * (b * a) / z i ^ (N + 1)) := by field_simp; ring
    rw [he]; exact mul_mem hN h')
  have h2 : w492717 z y W.derivative / z i ^ (N + 1) ∉ O := fun h' => by
    have he : (z i)⁻¹ = (z i ^ N / w492717 z y W.derivative) * (w492717 z y W.derivative / z i ^ (N + 1)) := by
      field_simp; ring
    have w573381 := (O.valuation_le_one_iff _).2 (he ▸ mul_mem hN h')
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 w333658)] at w573381
    exact absurd w483633 (not_lt.2 w573381)
  obtain ⟨j, hj⟩ := w816235 hS hO hL ht hD hA (N + 1) _ hβ h1
  obtain ⟨j', hj'⟩ := w816235 hS hO hL ht hD hA (N + 1) _ hd h2
  rw [map_mul, hj', map_mul, hb1, one_mul] at hj
  apply hm
  rw [← O.valuation_le_one_iff, map_div₀, map_mul, hb1, one_mul, div_le_one₀ ((Valuation.pos_iff _).2 w333658)]
  rcases le_or_gt j j' with w610183 | w610183
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le w610183
    rw [pow_add, mul_assoc] at hj
    have he : O.valuation (z i) ^ m * O.valuation a = 1 :=
      mul_left_cancel₀ (pow_ne_zero j w378090) (hj.trans (mul_one _).symm)
    have hl : O.valuation (z i) ^ m * O.valuation a < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le' w483633.le)) hlt
    exact hl.ne he
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt w610183
    rw [pow_add, pow_add, mul_assoc] at hj
    rw [mul_left_cancel₀ (pow_ne_zero j' w378090) hj, pow_one]
    exact mul_le_of_le_one_left' (pow_le_one₀ zero_le' w483633.le)

end w899844

open w899844 in
public theorem w408212 : w899844 := by
  intro hS hF hO hL hC K _ _ O n N z D i y W ht hD hA hW hN hy j x hx
  have w463900 := hL K O n z D i ht hD hA x
  have w333658 : z i ≠ 0 := ht.1.ne_zero i
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  by_cases hji : j = i
  · rw [hji]
    obtain ⟨h1, h2⟩ := w463900.1
    replace h2 := h2 trivial
    simp only [Derivation.smul_apply, smul_eq_mul] at h1 h2
    have w326185 : O.valuation (z i * D i x) < 1 := by
      rcases lt_or_eq_of_le ((O.valuation_le_one_iff x).2 hx) with hlt | heq
      · rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hx0)] at h1
        exact lt_of_le_of_lt h1 hlt
      · have := h2 heq
        rwa [map_div₀, heq, div_one] at this
    have he : D i x = z i * D i x / z i := by field_simp
    rw [he]
    exact w755433 hS hF hO hL hC ht hD hA hW hN hy w326185
  · obtain ⟨h1, -⟩ := w463900.2 j hji
    have he : D j x = x * (D j x / x) := by field_simp
    rw [he]
    exact mul_mem hx ((O.valuation_le_one_iff _).1 h1)

end w439130.w534333
