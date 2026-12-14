import P.M50873

set_option autoImplicit false

noncomputable section
namespace w810138.w052580
open w439130.w611278 Matrix Complex MvPolynomial

theorem w362637 (g M : ℕ) (hM : 0 < M) : w403209 g M hM := by
  obtain ⟨hdesc, w421934⟩ := w834397 w608358
    w394652 w186832 w135314
    w037557 w166538
    (fun g M => w452150 (g := g) (M := M)) w179030
    w342018 (fun g M => w955429 (g := g) (M := M))
    w147838 w958872 w522252
  exact w454311 w855702 g M hM (hdesc g M) (w421934 g M hM)

theorem w463359 {L : ℕ} (hL : 0 < L) (y : ℤ) : ∃ (a : Fin L) (p : ℤ), y = (a : ℕ) + L * p := by
  have hz : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.emod_lt_of_pos y hz
  have h2 := Int.emod_nonneg y hz.ne'
  refine ⟨⟨(y % L).toNat, by omega⟩, y / L, ?_⟩
  show y = ((y % L).toNat : ℤ) + _
  rw [Int.toNat_of_nonneg h2, Int.emod_add_mul_ediv]

theorem w623036 : w164401 := by
  intro g
  obtain ⟨M₂, p₂, h₂⟩ := w373397 g
  refine ⟨4 * M₂, by positivity, fun L hL hd σ k hk τ hτ => ?_⟩
  have w485701 : 4 ∣ L := dvd_trans ⟨M₂, rfl⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, w568829⟩ := w463359 (L := 2 * L ^ 2) (by positivity) k
  have w681501 : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast w568829
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, w228187, map_zpow₀, hk, ← w228187, mul_div_assoc]
  have w378092 : σ (w281611 L 1) = w281611 L k' := by
    have e1 : w281611 L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [w281611, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, w281611, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [w681501]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (w281611 L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [w281611] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : w281611 L k' = w281611 L 1 ^ k' := by
      rw [w281611, w281611, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [w378092, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := w691043 g L hL k' hcop
  have hε : ∀ c : w935068 g L, w566588 L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := w105417 g L hL w485701 τ hτ
  have hχ' : ∀ c ∈ T, w667951 L τ c ≠ 0 := by
    rw [w787330, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [w453003] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := h₂ L hL (dvd_trans ⟨4, by ring⟩ hd)
    (fun c => σ (w667951 L τ (w.symm c)) / w566588 L k' (w.symm c))
    (fun P hP => by
      have := w362637 g L hL σ k' hcop w378092 w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, w331960 g L hL k' w485701 hcop w hw T hT, by
      rw [w787330, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (w667951 L τ c) = w566588 L k' c * (s * w667951 L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, w453003] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => w463359 hL (-y (.inr j))
    choose b q hq using fun j => w463359 hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have w679534 : ∀ j, ((fromBlocks (k • 1) 0 0 1 : v460876 g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : v460876 g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [w416130 τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      w416130 τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, w679534]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * w681501),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [w566588, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [w679534, yr, hw, w935257]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end w810138.w052580
