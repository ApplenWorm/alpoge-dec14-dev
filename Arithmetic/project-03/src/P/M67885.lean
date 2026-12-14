import P.M02351
import P.M84460

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private theorem w583770 {L σ ι : Type} [CommRing L] (i : K →+* L) (a : ι → MvPowerSeries σ K)
    (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem w859683 (hM : M ≠ 0) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) :
    n.Coprime M :=
  have prim := w444849 hM
  (Nat.coprime_pow_right_iff two_pos _ _).1 ((prim.pow_iff_coprime (by positivity) n).1
    (hs ▸ ((hi ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective))

theorem w266821 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2))
    (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : w421579 Ω) {y : w935068 g M → K} (hy : v760179 i y (w667951 M Ω)) :
    ∃ W, w421579 W ∧ v760179 s y (w600508 M n W 0) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  obtain ⟨σ, ε, hε, w537560, twist, theta⟩ := w755088 (g := g) hM h₄ (w859683 hM hi hs)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  obtain ⟨κ, w568087, hκ⟩ := hy
  have hy : i ∘ y ∈ w845944 g M := ⟨Ω, h, κ⁻¹, inv_ne_zero w568087, by rw [hκ, inv_smul_smul₀ w568087]⟩
  suffices key : (fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c))) ∈ w845944 g M by
    obtain ⟨W, hW, c, c₀, e⟩ := key
    refine ⟨W, hW, c⁻¹, inv_ne_zero c₀, funext fun b => ?_⟩
    have e' := congrFun e (σ b)
    simp only [Equiv.symm_apply_apply, inv_mul_eq_iff_eq_mul₀ (ε₀ b), Pi.smul_apply, smul_eq_mul] at e'
    rw [theta W 0 b hW, Pi.smul_apply, Function.comp, e', smul_eq_mul, mul_left_comm c⁻¹, inv_mul_cancel_left₀ c₀]
    rfl
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (w744081 g M hL h₄ _).1 hy
  refine (w744081 g M hL h₄ _).2 ⟨⟨σ ∘ χ, w537560 χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (w277889.w742928 (w090824 g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := w277889.w850556 s (a := w270997 M ζ) (y := y)
    (n := w090824 g M ^ 3 * w277889.w742928 (w090824 g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (w768852 g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hi, ← funext (w917168 i _), w583770, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (w768852 g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, w917168, hs, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

theorem w338128 (hM : M ≠ 0) (i s : K →+* ℂ) (h : ∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) :
    ∃ (ζ : K) (n : ℕ), n.Coprime M ∧ i ζ = ex (2 / M ^ 2) ∧ s ζ = ex (2 / M ^ 2) ^ n := by
  obtain ⟨ζ, hζ⟩ := h
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := w444849 hM
  obtain ⟨m, -, hm⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hm
  obtain ⟨n, -, hn⟩ := prim.eq_pow_of_pow_eq_one
    (((hm ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective).pow_eq_one
  exact ⟨_, n, w859683 hM hm hn.symm, hm, hn.symm⟩

end w595962
