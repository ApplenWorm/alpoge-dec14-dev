import P.M86570
import P.M15100

namespace w595962.v240081.w064460

open w242173.K

variable {g M N c : ℕ}

def w730065 (c₀ : 0 < c) (h : c * M = N) (b : w529675 (Fin g) M) : w529675 (Fin g) N :=
  (fun i => ⟨c * b.1 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.1 i).2 c₀⟩,
    fun i => ⟨c * b.2 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.2 i).2 c₀⟩)

theorem w165978 (c₀ : 0 < c) (h : c * M = N) (b : w529675 (Fin g) M) : v749107 (w730065 c₀ h b) = v749107 b := by
  subst h
  have c₁ : (c : ℝ) ≠ 0 := by exact_mod_cast c₀.ne'
  ext i <;> simp only [v749107, w730065, Nat.cast_mul] <;> rw [mul_div_mul_left _ _ c₁]

theorem w893227 (c₀ : 0 < c) (h : c * M = N) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : w529675 (Fin g) M)
    (x : V (Fin g)) : w871485 M Ω b ((c : ℝ) • x) = w871485 N Ω (w730065 c₀ h b) x := by
  have e : (M : ℝ) • (c : ℝ) • x = (N : ℝ) • x := by rw [smul_smul, ← h]; push_cast; ring_nf
  simp only [w871485, v779970, v761929, Matrix.of_apply, w165978, e]

theorem w106022 (c₀ : 0 < c) (h : c * 8 = N) {Ω : Matrix (Fin g) (Fin g) ℂ} (w976298 : Ω.IsSymm)
    (b : w529675 (Fin g) 8) : w071700 8 Ω b = v779970 N Ω 0 (w730065 c₀ h b) := by
  simp [w071700, v779970, v761929, w165978, sym, w722466 w976298, w561525.w287139]

end w595962.v240081.w064460
