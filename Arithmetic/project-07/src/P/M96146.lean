module
public import P.M14319

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem w076961.w321672 {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R) (hp : p ≠ 2)
    {a : ZMod p} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ≠ 0) (w513829 : J.trace = 0) (hJ₀ : J ≠ 0)
    (ht : (a • 1 + J).det = t) {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (w177084 τ).lattice, α * ω ∈ (w177084 τ).lattice) → ∃ n : ℤ, α = n) :
    R (a • 1 + J) τ τ ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  have hJ' : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at w513829
    linear_combination w513829
  refine hR.ne_zero _ τ τ ht fun X hX hM => ?_
  obtain ⟨n, rfl⟩ := w764279 hτ hX
  have w428092 : (n • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) = (n : ZMod p) • 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hn : (n : ZMod p) = 0 := by
    unfold w472901 at hM
    rw [w428092] at hM
    rcases hM with h | ⟨k, hk⟩
    · rw [smul_mul, one_mul, trace_smul, trace_fin_two, adjugate_fin_two] at h
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
        Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one] at h
      rw [hJ'] at h
      have h'' : (n : ZMod p) * (2 * a) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h'').resolve_right (mul_ne_zero h2 ha)
    · have w614099 := congrFun (congrFun hk 0) 0
      have w704676 := congrFun (congrFun hk 0) 1
      have w931234 := congrFun (congrFun hk 1) 0
      have w341140 := congrFun (congrFun hk 1) 1
      simp [hJ'] at w614099 w704676 w931234 w341140
      by_cases w532320 : k = 0
      · simpa [w532320] using w614099
      · exfalso
        apply hJ₀
        have h0 : J 0 0 = 0 := by
          have : k * (2 * J 0 0) = 0 := by linear_combination w341140 - w614099
          exact ((mul_eq_zero.mp this).resolve_left w532320 |> mul_eq_zero.mp).resolve_left h2
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
  exact ⟨k, 1, by rw [hk]; rfl⟩

end w387988
