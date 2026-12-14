import P.M85669

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.w966260.Core (w647678)
open w439130.V.v748001 (w714333 w130144)

lemma w424896.w696899 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : w130144 p K (m + 1) w c u) (hu₁ : w130144 p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      w714333 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := w862524 p K (m + 1) η S w
  have w641280 := w424896.w201668 w862524 (m + 1) w (w424896.w745283 w862524 m c w hu) N
  have w728815 : (δ : S) ∈ w714333 p K (m + 1) w 0 := by
    have := w424896.w482401 w862524 (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ w728815 (w424896.w745283 w862524 m c w hu₁)
  have hrj := w424896.w201668 w862524 (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at w641280
  refine hmono ?_ (hmul _ _ _ _ w641280 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem w176526 : w598534 := by
  intro w862524 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 w181343 hu1 w800715
    J w513829
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, w079495, hUx, -⟩ := w181343
  obtain ⟨R, w937202, hR⟩ := hT
  have w617976 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : w130144 p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', w297813⟩ := w079495
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (w862524 p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set w548221 := w504028 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with w517647
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, w517647]
    simp [Polynomial.eval_finset_sum, w424896.w627669 (Nat.succ_pos B)]
  have key := w424896.w397113 (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ w617976
  have w639332 := w424896.w483777 (Ideal.Quotient.eq.mp key) w513829
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at w639332
  have hL := w424896.w751239 w862524 (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF w548221 J w513829 w800715
    (w424896.w696899 w862524 w u u₁ w079495.1 hu₁ w617976)
  have hW := w424896.w328881 (b := B) (D := D) (θ := θ) w617976 R w937202 u u' t y J
    (lt_of_le_of_lt (w424896.w369290 hΓ J) w513829)
  rw [w639332] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * w548221.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) * (w424896.w903662 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (w424896.w903662 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff 0 ^ (N * p ^ m) * w548221.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((w862524 p K (m + 1) _ S _).1 ?_ hW))) (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end w439130.w078010
