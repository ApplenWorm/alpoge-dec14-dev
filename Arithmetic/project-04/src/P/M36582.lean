module
public import P.M24373

@[expose] public section

namespace w387988.w875162.w287950

open w351061

namespace w323937

theorem w521955 (q : ℕ) [NeZero q] (x : ℤ) :
    (((x : ZMod q).val : ℕ) : ℂ) = x - q * ((x / q : ℤ) : ℂ) := by
  have h1 : (((x : ZMod q).val : ℕ) : ℂ) = ((((x : ZMod q).val : ℕ) : ℤ) : ℂ) := by norm_cast
  rw [h1, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

theorem w036624 (Λ : PeriodPair) (p : ℕ) [NeZero p] (w366876 ν₁ α β : ℤ) (k : ℕ) :
    w734033 Λ ![(α : ZMod 2), β] ((-(k : ZMod p)) • ![(w366876 : ZMod p), ν₁]) =
      (α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((w366876 * Λ.ω₁ + ν₁ * Λ.ω₂) / p) +
        (((-(α / 2) - (-(k * w366876)) / p : ℤ) : ℂ) * Λ.ω₁ +
          ((-(β / 2) - (-(k * ν₁)) / p : ℤ) : ℂ) * Λ.ω₂) := by
  have e0 : -(k : ZMod p) * (w366876 : ZMod p) = ((-(k * w366876) : ℤ) : ZMod p) := by push_cast; ring
  have e1 : -(k : ZMod p) * (ν₁ : ZMod p) = ((-(k * ν₁) : ℤ) : ZMod p) := by push_cast; ring
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [w734033, w030968, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [e0, e1, w521955 p, w521955 p, w521955 2, w521955 2]
  push_cast
  field_simp
  ring

end w323937

theorem w424448 : w323937 := by
  intro Λ p _ w366876 ν₁ α β f hf
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Finset.sum_nbij' (fun k => -(k : ZMod p)) (fun t => (-t).val) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro t _
    exact Finset.mem_range.2 (ZMod.val_lt _)
  · intro k hk
    simp [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
  · intro t _
    simp
  · intro k _
    rw [w323937.w036624, hf _ _ (PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩)]

end w387988.w875162.w287950
