module
public import P.M69100

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace w439130.w250134

private lemma w373353 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x y : A)
    (p : R[X][Y]) {m : ℕ} (hm : p.natDegree ≤ m) :
    aevalAeval x y p = ∑ i ∈ Finset.range (m + 1), aeval x (p.coeff i) * y ^ i := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hm)]
  simp [map_sum, map_mul, map_pow]

private lemma w852600 {T k K : Type} [CommRing T] [Field k] [Field K] [Algebra k K]
    {n : ℕ} (P : T[X][Y]) (h1 : P.coeff n = 1) (hd : P.natDegree ≤ n) (ev : T →+* k) (t u : K)
    (hu : aevalAeval t u (P.map (mapRingHom ev)) = 0) :
    u ^ n = ∑ i ∈ Finset.range n, algebraMap k⟮t⟯ K
      (((aeval (AdjoinSimple.gen k t)).toRingHom.comp (mapRingHom ev)) (-P.coeff i)) * u ^ i := by
  rw [w373353 t u _ ((natDegree_map_le).trans hd), Finset.sum_range_succ] at hu
  simp only [coeff_map, h1, map_one, one_mul] at hu
  rw [eq_neg_of_add_eq_zero_right hu, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

variable {T κ : Type} [CommRing T] [Fintype κ] {n N : ℕ} {χ : κ → T[X][Y]}
  {τ : (κ → Fin N) → T[X]}

theorem w576689 (Ψ : w925180 T[X]) (hn : n ≤ N) {c₀ c₁ : ℤ} (hc : 0 ≤ c₀)
    (hχ₁ : ∀ c, (χ c).coeff n = 1) (w307025 : ∀ c, (χ c).natDegree ≤ n)
    (hχ : ∀ c, ∀ i < n, (χ c).coeff i ∈ Ψ.F c₀ 0) (hτ : ∀ γ, τ γ ∈ Ψ.F c₁ 0) (β : κ → ℕ) :
    ∃ Q ∈ Ψ.F (c₁ + c₀ * (∑ c, β c : ℕ)) 0,
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ev : T →+* k) (t : K) (u : κ → K),
        (∀ c, aevalAeval t (u c) ((χ c).map (mapRingHom ev)) = 0) →
        (∀ γ : κ → Fin N, Algebra.trace k⟮t⟯ K (∏ c, u c ^ (γ c : ℕ)) =
          aeval (AdjoinSimple.gen k t) ((τ γ).map ev)) →
        Algebra.trace k⟮t⟯ K (∏ c, u c ^ β c) = aeval (AdjoinSimple.gen k t) (Q.map ev) := by
  classical
  let τ₀ : (κ → ℕ) → T[X] := fun β => if h : ∀ a, β a < N then τ (fun a => ⟨β a, h a⟩) else 0
  obtain ⟨Q, hQ, w931161⟩ := w249632 Ψ hc (χ := fun a i => -(χ a).coeff i)
    (fun a i hi => neg_mem (hχ a i hi)) (τ₀ := τ₀)
    (fun β _ => by
      simp only [τ₀]
      split_ifs
      exacts [hτ _, zero_mem _])
  refine ⟨Q β, hQ β, ?_⟩
  intro k K _ _ _ ev t u hu w592256
  exact w931161 k⟮t⟯ ((aeval (AdjoinSimple.gen k t)).toRingHom.comp (mapRingHom ev))
    (fun β => Algebra.trace k⟮t⟯ K (∏ a, u a ^ β a))
    (w541165 (Algebra.trace k⟮t⟯ K)
      fun a => w852600 (χ a) (hχ₁ a) (w307025 a) ev t (u a) (hu a))
    (fun β hβ => by
      have hN : ∀ a, β a < N := fun a => (hβ a).trans_le hn
      have h0 : τ₀ β = τ fun a => ⟨β a, hN a⟩ := by simp [τ₀, hN]
      rw [h0]
      exact w592256 fun a => ⟨β a, hN a⟩) β

theorem w429694 (Φ : w925180 T) (hn : n ≤ N)
    (hχ₁ : ∀ c, (χ c).coeff n = 1) (w307025 : ∀ c, (χ c).natDegree ≤ n)
    (hχ : ∀ c, ∀ i < n, ∀ e, ((χ c).coeff i).coeff e ∈ Φ.F 1 0)
    (hτ : ∀ γ e, (τ γ).coeff e ∈ Φ.F 1 0) (β : κ → ℕ) :
    ∃ Q : T[X], (∀ e, Q.coeff e ∈ Φ.F ((∑ c, β c : ℕ) + 1) 0) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ev : T →+* k) (t : K) (u : κ → K),
        (∀ c, aevalAeval t (u c) ((χ c).map (mapRingHom ev)) = 0) →
        (∀ γ : κ → Fin N, Algebra.trace k⟮t⟯ K (∏ c, u c ^ (γ c : ℕ)) =
          aeval (AdjoinSimple.gen k t) ((τ γ).map ev)) →
        Algebra.trace k⟮t⟯ K (∏ c, u c ^ β c) = aeval (AdjoinSimple.gen k t) (Q.map ev) := by
  obtain ⟨Q, hQ, w931161⟩ := w576689 (Φ.w562024 0) hn zero_le_one hχ₁ w307025
    (fun c i hi => Φ.w123251.mpr fun e => by simpa using hχ c i hi e)
    (fun γ => Φ.w123251.mpr fun e => by simpa using hτ γ e) β
  refine ⟨Q, fun e => ?_, w931161⟩
  have h := Φ.w123251.mp hQ e
  simpa [add_comm] using h

end w439130.w250134
