import P.M57774
import P.M68518
import P.M61532
import P.M01878
import P.M35996

noncomputable section
namespace w439130.w611278.w960669
open w277889 Height Module NumberField w439130.V.w618655 w595962 w242173.K
open scoped Nat

namespace w634403

theorem v257294 {g M : ℕ} (hM : M ≠ 0) (h₄ : 4 ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) :
    ∃ χ : w529675 (Fin g) 2 → w529675 (Fin g) M, w134742 χ ∧ ∀ c, w667951 M Ω (χ c) ≠ 0 := by
  obtain ⟨χ, a, b⟩ := w501563 w814561 w359012 hM h₄ h
  exact ⟨χ, a, fun c => by
    rw [w360781 h.1]
    exact mul_ne_zero (Complex.exp_ne_zero _) (b c)⟩

theorem w845894 {G : ℕ → ℕ} (hG : w767388 G) {g M k A N : ℕ} (hM : 0 < M) (hk : 0 < k)
    (hN : 4 ^ g * (4 * k + 1) = N + 1) :
    w023460 (v071705 (G (g + M + A)) N) ≤ G^[99] (g + M + k + A) := by
  have h4 : k + 1 ≤ 4 ^ k := Nat.lt_pow_self (by norm_num)
  have hD : 2 * (4 ^ g * (4 * k + 1)) ≤ G (g + M + k + A) :=
    calc 2 * (4 ^ g * (4 * k + 1)) ≤ 2 * (4 ^ g * (8 * 4 ^ k)) := by gcongr; omega
      _ = 4 ^ (g + k + 2) := by ring
      _ ≤ (g + M + k + A + 2) ^ (g + k + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + M + k + A + 2) ^ (g + M + k + A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := hG.2 _
  rw [hN] at hD
  have hA : G (g + M + A) ≤ G (g + M + k + A) := hG.1 (by omega)
  have hB : v071705 (G (g + M + A)) N ≤ G^[1 + 1] (g + M + k + A) :=
    hG.w738684 (by rw [Function.iterate_one]; omega) (by rw [Function.iterate_one]; omega)
  exact w439130.w276051.w991617.w570959 hG hB

end w634403

open w634403 in
theorem w694227 : w634403 := by
  intro G G' hG hF g M k n A δ _ Φ hM h4 hk hcov w240261 τ hτ L _ _ i y ⟨ρ, hy⟩
  obtain ⟨S, _, X, sized, decay, -, fib, -, s, hX⟩ := hF g M k n A δ Φ hM h4 hk hcov w240261
  have M0 : 0 < M := lt_of_lt_of_le (by unfold w493923; positivity) hM
  obtain ⟨χ, hχ, ne⟩ := v257294 M0.ne' h4 hτ
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  have hρ : ρ ≠ 0 := fun o => ne (0, 0) (by simp [hy, o])
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w240261.pos.ne'
  let _ := i.toAlgebra
  have alg (j : δ) : IsIntegral L (Φ τ j / ρ ^ k) := by
    have h := (v908891 X fib).v021012 (decay χ hχ) (by positivity) (by omega) s hξ hρ
      (fun a => by
        change IsAlgebraic ℚ (X.base s ξ a / ρ)
        rw [h₀, hy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hρ]
        exact (Algebra.IsAlgebraic.isAlgebraic (y a)).algHom i.toRatAlgHom)
      (fun c => by change X.base s ξ (χ c) ≠ 0; rw [h₀]; exact ne c) j
    change IsAlgebraic ℚ (X.form s ξ j / ρ ^ (4 * k)) at h
    simp only [h₁] at h
    rw [mul_comm 4 k, pow_mul, ← div_pow] at h
    have := (isAlgebraic_natCast (R := ℚ) n).inv.mul (h.of_pow four_pos)
    rw [mul_div_assoc, inv_mul_cancel_left₀ n0] at this
    exact (this.tower_top L).isIntegral
  let E := IntermediateField.adjoin L (Set.range fun j => Φ τ j / ρ ^ k)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun _ ⟨j, e⟩ => e ▸ alg j
  haveI : NumberField E := .of_module_finite L E
  let w : δ → E := fun j => ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hw : Φ τ = ρ ^ k • (algebraMap E ℂ ∘ w) :=
    funext fun j => (mul_div_cancel₀ _ (pow_ne_zero _ hρ)).symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, algebraMap E ℂ, w, rfl, ⟨ρ ^ k, hw⟩, ?_⟩
  have card : Fintype.card (w529675 (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  obtain ⟨N, hN1⟩ : ∃ N, 4 ^ g * (4 * k + 1) = N + 1 := ⟨_, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))).symm⟩
  have hN : Fintype.card (w529675 (Fin g) 2) + 4 * k * 4 ^ g = N + 1 := by rw [card, ← hN1]; ring
  obtain ⟨Y, hd, hr, w573381⟩ := w362925 X sized (by omega) χ hN
  obtain ⟨-, cα, -, w439957, -⟩ := sized.card
  obtain ⟨b₁, b₂, -⟩ := w578367 (G (g + M + A)) N
  have hi : ∀ z, algebraMap E ℂ (algebraMap L E z) = i z := fun _ => rfl
  have w059136 : ∀ c, y (χ c) ≠ 0 := fun c o => ne c (by simp [hy, o])
  let y' : w935068 g M → E := algebraMap L E ∘ y
  have w728137 : ∏ c, y' (χ c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero (algebraMap L E)).2 (w059136 c)
  have key := w070694 _ _ _ _ _ _ Y Sum.inr Sum.inl
    ((Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul cα cα).trans b₁)) (w439957.trans (le_trans (by nlinarith) b₂))
    (w072446 X fib hr w573381) (fun j => w383443 X fib (decay χ hχ) (by positivity) hd hr w573381 j)
    E (algebraMap E ℂ) ((∏ c, y' (χ c)) • w ^ (4 * 4 ^ g)) (fun q => (y' ^ N) q.1 * y' q.2)
    (Y.value s ξ) ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩
    (ρ ^ Fintype.card (w529675 (Fin g) 2) * ((n : ℂ) ^ 4 * ρ ^ (4 * k)) ^ 4 ^ g) (ρ ^ (N + 1))
    (mul_ne_zero (pow_ne_zero _ hρ) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ hρ))))
    (funext fun j => by
      simp only [w573381, w199027, Function.comp_apply, Sum.elim_inl, h₀, h₁, hy, hw, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul, map_mul, map_prod, map_pow, y', hi, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
      ring)
    (funext fun q => by
      simp only [w573381, w199027, Function.comp_apply, Sum.elim_inr, h₀, hy, Pi.smul_apply, smul_eq_mul, map_mul,
        Pi.pow_apply, map_pow, y', hi]
      ring)
  rw [logHeight_smul_eq_logHeight _ w728137, logHeight_pow] at key
  have up := w277889.v849597 (y' ^ N) y'
  rw [logHeight_pow] at up
  have m : (0 : ℝ) < finrank L E := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ E : ℝ) = finrank ℚ L * finrank L E := by rw [← finrank_mul_finrank ℚ L E, Nat.cast_mul]
  have hy' : logHeight y' = finrank L E * logHeight y := by
    have := w823596.w384056.w276655 (algebraMap L E) y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have w271105 : (N : ℝ) + 1 = 4 ^ g * (4 * k + 1) := by exact_mod_cast hN1.symm
  have w276613 : (w023460 (v071705 (G (g + M + A)) N) : ℝ) ≤ G' (g + M + k + A) := by
    exact_mod_cast (w845894 hG.1 M0 hk hN1).trans (hG.2 _)
  have e1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have P0 : 0 ≤ (finrank L E : ℝ) * logHeight y := mul_nonneg m.le (logHeight_nonneg y)
  have A1 : (N : ℝ) * (finrank L E * logHeight y) + finrank L E * logHeight y =
      4 ^ g * (4 * k + 1) * (finrank L E * logHeight y) := by rw [← w271105]; ring
  have A2 : (w023460 (v071705 (G (g + M + A)) N) : ℝ) * (finrank ℚ L * finrank L E) ≤
      G' (g + M + k + A) * (finrank ℚ L * finrank L E) := mul_le_mul_of_nonneg_right w276613 (by positivity)
  have w800264 : (G' (g + M + k + A) : ℝ) * (finrank ℚ L * finrank L E) ≤
      4 * 4 ^ g * (G' (g + M + k + A) * (finrank ℚ L * finrank L E)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have w029086 : 0 ≤ 3 * 4 ^ g * ((finrank L E : ℝ) * logHeight y) := by positivity
  rw [hy'] at up
  rw [f] at key
  push_cast at key
  rw [w274347, div_le_iff₀ m]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * 4 ^ g)
  linarith

end w439130.w611278.w960669
