import P.M01129
import P.M06476
import P.M96398
import P.M27885
import P.M38924

namespace w595962

open w814108 NumberField Module Real w217432 w357067 w357067.w664428 w892023

def w422190 (n : ℕ) : ℕ := w032286 n + w352827 (w032286 n)

theorem w020505 : Computable w422190 := by
  have hc : Computable w032286 := by
    unfold w032286
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (w571240.comp hc)

theorem w202749.le {g M n B : ℕ} {C : ℕ → ℕ} (h : w202749 g M C) (hB : ∀ k ≤ w422190 n, C k ≤ B) {L : w870640}
    [NumberField L] (y : w644027 g M L) (deg : finrank ℚ L ≤ w032286 n) {s : ℝ} {a : ℤ} (hs : 0 ≤ s)
    (w739387 : log |(discr L : ℝ)| ≤ w352827 (w032286 n) * (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (w422190 n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ w032286 n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, w422190, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (w032286 n).cast_nonneg (add_nonneg hs (hD a))]) (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem w013556 : w656138 := by
  refine ⟨_, w020505, ?_⟩
  rintro _ M d B C hM w376869 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, ρ, k⟩ := w043553 (g := w807688.dim A) (w321856 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, w094868, w158059, w204797⟩ := w188078 (n := Fin (8 * w807688.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := w206168 k z.sg z₂ z₃ w158059 w094868 w204797 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, w739387⟩ := w360514 (n := w807688.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) w376869 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) w739387⟩

theorem w427358 : w490655 := by
  refine ⟨_, w020505, ?_⟩
  rintro _ M d m B C hM w376869 hm h hB K _ A S σ U t u Ω N hK rfl good x w976298 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN hm ker exp
  obtain ⟨L, _, y, e, deg, w739387⟩ := w360514 (n := w807688.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) w376869 good (b.v482476 hm q) (by omega) hm (by omega) fun _ => b.w384715 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) w739387⟩

end w595962
