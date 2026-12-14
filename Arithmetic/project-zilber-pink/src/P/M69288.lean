import P.M11139

set_option autoImplicit false
noncomputable section
namespace w228282.w664589
open Matrix w228282 w228282.w205746 w228282.w787881 w810138

theorem w468026 (w285968 : w810138.w129794) (hA : w228282.w205746.w207974) : w228282.w205746.v739701 := by
  intro g r m
  obtain ⟨c, hc⟩ := hA (w613553 g) (Fin r)
  refine ⟨(m * r + 3 + 2 + m) * c, fun τ hτ v ψ D X w573381 hψ hE hR => ?_⟩
  have w795422 := fun b => w293187 ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (v886128 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR w795422
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : w613553 g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, w087246, w617143, w383021, w851666, w732818, w284696⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = w554969 ψ D b i} (v708981 v) (fun i j => (w573381 i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨w747348, e, a, e0, e1, e2⟩ := hb
      have w694113 : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (w560836 ψ D b i (fun p => by exact_mod_cast w747348 p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((w554969 ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [w799589, w795422, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [v708981, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (w988202 _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, w002643 ψ D b w i = 0 := fun w => (w851666 w).trans
    ⟨fun h b hb i => (w799589 ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (w799589 ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, w087246.trans hb, fun i j => (w617143 i j).trans (by exact_mod_cast hb), w799569 w383021 hb, fun a ha w hw => ?_,
    (w284696 ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (w285968 g).2.2.2.1 (Set.range fun l => v886128 (ψ l))
    have h3 := (h1 a).1 (((w285968 g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -w040329 τ * toR (v886128 (ψ l)) = toR (v886128 (ψ l)) * -w040329 τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [w136798 ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := w732818 a ha
    have h2 : ∀ i j, (v + w343542 (w733864 q z)) i j = v i j + z i j / q := fun i j => by
      simp [w343542, w733864, div_eq_inv_mul]
    simp only [v708981, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, w314287, n, hn⟩ := w555195 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := w555195 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (w795422 n i).symm.trans (w619740 ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, w002643 ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [w002643]
      | add _ _ _ _ p p' => rw [w408281, p, p', add_zero]
      | smul _ _ _ p => rw [w566912, p, mul_zero]
    have h3 := h2 _ hs
    rw [w566912, w619740 ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 w314287.ne') (Nat.cast_ne_zero.2 P0))

end w228282.w664589
