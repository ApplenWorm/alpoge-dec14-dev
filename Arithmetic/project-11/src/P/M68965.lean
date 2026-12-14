import P.M51623
import P.M26213
import P.M74175

namespace w403962
open w439130 w439130.E

def w658245 (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem w980021 {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    w873140.w761092 w873140.w257939 k s n k ≤ w658245 k := by
  have w778835 : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (w873140.w915111 (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
      h₁)).trans_eq (by ring)

theorem w540990 : w109773 w658245 :=
  fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (w873140.w794403 ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (w980021 hn hnk hs) (w980021 hn hnk hs)

theorem w272137 : w966260.Core.w166550 := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  ⟨_, _, w540990 ι κ φ n s k hι hκ hφ hn hnk hs⟩

theorem w815541 : Monotone w658245 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem w612099 : Primrec w658245 :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem w888900 {h y k : ℕ} (hy : 20 ≤ y) (hk : w980052.w098372 h y 0 k) :
    w980052.w098372 (h + 1) y 130 (w658245 k) :=
  ((hk.add (w980052.w049637 hy 2)).pow 80).exp.mono (by decide)

theorem w232680 {h y k : ℕ} (hy : 20 ≤ y) (hk : w980052.w098372 h y 0 k) :
    w980052.w098372 (h + 6) y 130 (w658245 k) :=
  (w888900 hy hk).up.up.up.up.up

end w403962
