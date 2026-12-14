import P.M91906
import P.M55667

noncomputable section

open MvPolynomial w439130.V.w052580 Filter Topology

namespace w439130.w772194.v795747

namespace w049479

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def w252730 {N : ℕ} (W : ℕ) (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ w884518 k x ξ (W * m) j s ∧ q = j / m}

theorem w548089 {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ w884518 k x ξ (W * m) j s) {q : ℝ}
    (hq : q ∈ w252730 k W x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, w114966, rfl⟩ := hq
  have w242643 : m ≤ j := not_lt.1 fun h => hno m j s h hs w114966
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast w242643

theorem w469966 {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (w252730 k W x ξ)) (hs : s ≠ 0) :
    ¬ w884518 k x ξ (W * m) j s := by
  intro w114966
  have hbdd : BddBelow (w252730 k W x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, w114966, rfl⟩ : (j : ℝ) / m ∈ w252730 k W x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (w252730 k W x ξ)) (m : ℝ)]

theorem w746253 {a τ : ℝ} {n m E r C' : ℕ} (hn : 0 < n) (ha : 1 ≤ a) (w551961 : 0 < τ) (hτ1 : τ ≤ 1)
    (w146161 : (E + 2 : ℝ) ≤ m * τ) (hr : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤ r)
    (w725415 : r ≤ C' * (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) *
      (⌈(m : ℝ) * (a + τ)⌉₊ + E + 1) ^ (n - 1)) :
    False := by
  obtain ⟨-, hi, hj1, -⟩ := w152534.w474772 (E := E) ha w551961 hτ1 w146161
  have hm0 : (0 : ℝ) < m := by
    by_contra h0
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg m)
    rw [this, zero_mul] at w146161
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast w725415
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have w770460 : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end w049479

open w049479 w152534 in
theorem w683460 : w914583 := by
  intro hSC w247499 w755951 w673609 w569935 w739702 k K _ _ _ _ n Y C ω ε ξ D l ζ h hn w286148 hN hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, Δ, Z, u, w966771, w167635⟩ := w673609 k K n Y C ω ε ξ D l ζ h w286148 hN hh
  obtain ⟨W, hW⟩ : ∃ W : ℕ, (n + 1) * (C.k + 1) + 1 = W := ⟨_, rfl⟩
  rw [hW]
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ w884518 k Y.x ξ (W * m) j s :=
    fun m j s hjm hs w114966 => hnot ⟨m, j, s, hjm, hs, w114966⟩
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have w713276 : (w252730 k W Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, w114966⟩ := hex (W * 1)
    exact ⟨_, 1, j, s, one_pos, hs, w114966, rfl⟩
  set a := sInf (w252730 k W Y.x ξ)
  have w350689 : 1 ≤ a := le_csInf w713276 fun q hq => w548089 hno hq
  have w800715 : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.w715738, MvPolynomial.eval p.1 g ≠ 0 → C.v741303 δ' (Z.v455516 u.num 1 p) := by
    intro δ' w472162
    obtain ⟨q, ⟨m, j, s, hm, hs, w114966, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt w713276 (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact w569935 k K n Y C ξ t Δ Z u m j s δ' w286148.1 w966771 hm hj hs (hW ▸ w114966)
  have hderiv : ∀ p ∈ Z.w715738, ∃ D, ∀ᶠ x in 𝓝 (Z.v455516 u.num 1 p), C.w292626 x D :=
    fun p hp => hbound _ (u.basis p hp).1 (w167635 p hp)
  obtain ⟨w, A, hw, w500811⟩ := w755951 Y.M n C Z u (a - 1) hn (by linarith) hderiv w800715
  have w564971 : ∀ p ∈ Z.w715738, w p ≤ A + a * Real.log (1 + w142498 p.1) -
      (W : ℝ) * Real.log (w142498 (Z.v455516 u.num 1 p)) := fun p hp => by
    have hp' := w500811 p hp
    rwa [show 1 + (a - 1) = a by ring, hW] at hp'
  have w819175 : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨w551961, hτ1⟩, E, w000881⟩ := w247499 n Y.M 1 W Z u.num w a A hn (by linarith)
    u.num_zero hw w564971 (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, w911580⟩, hmN⟩ :=
    (w000881.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have w146161 : ((E : ℝ) + 2) ≤ m * τ := by
    have w651144 := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ w551961] at w651144
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at w146161
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, w935327, w336051⟩ := w739702 k K n Y.M Y.x C ξ t Δ Z u (W * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S w966771 hS w911580
  obtain ⟨hle, -, -, hj0⟩ := w474772 w350689 w551961 hτ1 w146161
  have w579418 : ∀ t', w884518 k Y.x ξ (W * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra w846707
    exact w469966 (k := k) (W := W) (x := Y.x) (ξ := ξ) hm0 hj0 w846707 ht'
  have w725415 := hC' (W * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s w579418 w935327
    (by rw [Nat.add_sub_of_le hle]; exact w336051)
  rw [Nat.add_sub_of_le hle] at w725415
  rw [Real.coe_toNNReal _ w819175] at hr
  exact w746253 hn w350689 w551961 hτ1 w146161 hr w725415

end w439130.w772194.v795747
