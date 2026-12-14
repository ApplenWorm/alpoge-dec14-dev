module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580

def w791235 (p n : ℕ) (x : ZMod (p ^ n)) (d : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((x.val + p ^ n * d.val : ℕ) : ZMod (p ^ (n + 1)))

theorem w876881 {p n x d : ℕ} (hx : x < p ^ n) (hd : d < p) : x + p ^ n * d < p ^ (n + 1) := by
  calc x + p ^ n * d < p ^ n + p ^ n * d := by omega
    _ = p ^ n * (d + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hd
    _ = p ^ (n + 1) := (pow_succ p n).symm

theorem w318718 {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (w791235 p n x d).val = x.val + p ^ n * d.val := by
  unfold w791235
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (w876881 (ZMod.val_lt x) (ZMod.val_lt d))]

theorem w720569 {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (((w791235 p n x d).val : ℕ) : ZMod (p ^ n)) = x := by
  rw [w318718, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem w251645 {p n : ℕ} [NeZero p] :
    Function.Injective fun w868890 : ZMod (p ^ n) × ZMod p => w791235 p n w868890.1 w868890.2 := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  have w573381 := congrArg ZMod.val h
  simp only [w318718] at w573381
  have hpn : 0 < p ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n
  have h1 : x.val = x'.val := by
    have := congrArg (· % p ^ n) w573381
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt x),
      Nat.mod_eq_of_lt (ZMod.val_lt x')] using this
  have h2 : d.val = d'.val := by
    have := congrArg (· / p ^ n) w573381
    simpa [Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt (ZMod.val_lt x),
      Nat.div_eq_of_lt (ZMod.val_lt x')] using this
  rw [Prod.mk.injEq]
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem w479741 {p n : ℕ} [NeZero p] (m : ℕ) :
    w791235 p n (m : ZMod (p ^ n)) ((m / p ^ n : ℕ) : ZMod p) = (m : ZMod (p ^ (n + 1))) := by
  unfold w791235
  rw [ZMod.val_natCast, ZMod.val_natCast, ← Nat.mod_mul, ← pow_succ, ZMod.natCast_mod]

def w721729 (c : ℕ) [NeZero c] (m : ℕ) : Fin c := if h : m < c then ⟨m, h⟩ else 0

theorem w697118 {c : ℕ} [NeZero c] {m : ℕ} (h : m < c) : (w721729 c m).val = m := by
  simp [w721729, h]

theorem w953141 {Q c : ℕ} [NeZero c] (hQ : 0 < Q) {L : ℤ} (h0 : 0 ≤ L) (h1 : L < (c * Q : ℕ)) :
    L % Q + Q * ((w721729 c (L.toNat / Q)).val : ℤ) = L := by
  have hm : L.toNat / Q < c := by
    rw [Nat.div_lt_iff_lt_mul hQ]
    generalize c * Q = K at h1
    omega
  rw [w697118 hm, Int.natCast_div, Int.toNat_of_nonneg h0]
  rw [Int.emod_def]
  ring

theorem w892430 {Q c : ℕ} [NeZero c] [NeZero Q] {L : ℤ} (h0 : 0 ≤ L) (h1 : L < (c * Q : ℕ)) :
    (((L : ZMod Q).val : ℕ) : ℤ) + Q * ((w721729 c (L.toNat / Q)).val : ℤ) = L := by
  rw [ZMod.val_intCast]
  exact w953141 (Nat.pos_of_ne_zero (NeZero.ne Q)) h0 h1

theorem w916507 {p n : ℕ} [NeZero p] {y : ZMod (p ^ n)} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n))) :
    ((p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  have h1 : ((y.val : ℤ) : ZMod (p ^ n)) = (Y : ZMod (p ^ n)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hy]
  rw [ZMod.intCast_eq_intCast_iff] at h1
  have h2 := Int.ModEq.mul_left' (c := (p : ℤ)) (Int.ModEq.symm (Int.ModEq.symm h1))
  have h3 : ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) = ((p ^ (n + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h3] at h2
  have h4 := (ZMod.intCast_eq_intCast_iff _ _ _).2 h2
  push_cast at h4 ⊢
  exact h4

theorem w599364 {p n : ℕ} [NeZero p] {y : ZMod (p ^ n)} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n)))
    (d : ZMod p) : (p : ZMod (p ^ (n + 1))) * w791235 p n y d = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  rw [← w916507 hy]
  unfold w791235
  have h : ((p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1)))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  push_cast at h ⊢
  linear_combination ((d.val : ZMod (p ^ (n + 1)))) * h

theorem w959511 {N : ℕ} [NeZero N] (K M : ℕ) :
    (Finset.univ.filter fun x : ZMod N => x.val < K ∨ M ≤ x.val).card ≤ K + (N - M) := by
  calc (Finset.univ.filter fun x : ZMod N => x.val < K ∨ M ≤ x.val).card
      ≤ (Finset.range K ∪ Finset.Ico M N).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro x hx
          have hx' : x.val < K ∨ M ≤ x.val := by simpa using hx
          simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
            Set.mem_Ico]
          have := ZMod.val_lt x
          omega
        · intro x _ y _ h
          exact ZMod.val_injective _ h
    _ ≤ (Finset.range K).card + (Finset.Ico M N).card := Finset.card_union_le _ _
    _ = K + (N - M) := by rw [Finset.card_range, Nat.card_Ico]

end w883580
