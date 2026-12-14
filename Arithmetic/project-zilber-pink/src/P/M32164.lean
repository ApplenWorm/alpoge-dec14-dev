import Mathlib
import P.M16618
set_option autoImplicit false

namespace w230523

open Matrix Complex

private lemma w604786 (w789047 : w101995) {K : IntermediateField ℚ ℂ} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) K) (σ : K ≃ₐ[ℚ] K) (β : Fin r → ℝ)
    (h : ∀ j (ξ : Fin r → ℂ), (∀ a, ‖ξ a‖ ≤ 1) → (∀ i < j, ∑ a, ξ a * ((σ (M i a) : K) : ℂ) = 0) →
      ‖∑ a, ξ a * ((σ (M j a) : K) : ℂ)‖ ≤ β j) :
    ‖((σ M.det : K) : ℂ)‖ ≤ ∏ j, β j := by
  have e : ((σ M.det : K) : ℂ) = (Matrix.of fun j a => ((σ (M j a) : K) : ℂ)).det := by
    have := RingHom.map_det ((K.val : K →ₐ[ℚ] ℂ).toRingHom.comp (σ : K →+* K)) M
    simpa [RingHom.mapMatrix_apply, Matrix.map] using this
  rw [e]
  exact w789047 r _ β h

private lemma w527021 {m m' ρ : ℕ} {X : Type} [Nonempty X] (v : Fin m → Fin m' → ℂ)
    (w573381 : LinearIndependent ℂ v) (J : Finset (Fin m)) (P : Finset X) (hP : P.card ≤ ρ)
    (u : X → Fin m' → ℂ) (h : ∀ j ∈ J, ∃ p ∈ P, ∃ c : ℂ, v j = c • u p) : J.card ≤ ρ := by
  classical
  choose! F w190408 c hc using h
  refine (Finset.card_le_card_of_injOn F (by intro j hj; exact w190408 j hj) ?_).trans hP
  intro j hj j' hj' w610183
  by_contra w713276
  have hsum := linearIndependent_iff'.1 w573381 {j, j'} (fun i => if i = j then c j' else -c j) (by
    rw [Finset.sum_pair w713276]
    simp only [Ne.symm w713276, ↓reduceIte]
    rw [hc j hj, hc j' hj', w610183]
    module)
  have h1 := hsum j (by simp)
  have h2 := hsum j' (by simp)
  simp only [↓reduceIte] at h1
  simp only [Ne.symm w713276, ↓reduceIte, neg_eq_zero] at h2
  exact w573381.ne_zero j (by rw [hc j hj, h2, zero_smul])

private lemma w610930 {ρ ν d : ℕ} {G S L l : ℝ} (hG : 0 < G) (hl : 0 ≤ l)
    (w725415 : (ρ + 1) * G ≤ ν * S) (h4 : S * L ≤ d * G * ((2 * ρ + 1) * l))
    (w463900 : 2 * ν * d * l < L) : False := by
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have w921034 : 0 ≤ 2 * ν * d * l := by positivity
  have hL : 0 < L := lt_of_le_of_lt w921034 w463900
  have h1 : (ρ + 1) * G * L ≤ ν * (S * L) := by
    have := mul_le_mul_of_nonneg_right w725415 hL.le
    linarith
  have h2 : ν * (S * L) ≤ ν * (d * G * ((2 * ρ + 1) * l)) := mul_le_mul_of_nonneg_left h4 hν
  have h3 : ν * (d * G * ((2 * ρ + 1) * l)) ≤ (ρ + 1) * G * (2 * ν * d * l) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hν hd) hG.le) hl
    nlinarith
  have hpos : 0 < (ρ + 1) * G := by positivity
  have := le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hpos
  linarith

theorem w207839 : w971503 → w643057 → w101995 → w529457 → w553107 := by
  intro hB1 w347809 w789047 w503436 K _ _ T G R _ _ _ _ _ s S₀ w n ν d ρ Φ B ε y w209012 hw hν hd hB hε hint w700477 hγ w512847 hP w463900
  classical
  obtain ⟨S, hS0, -, w903318, w995637, w279961, w835172⟩ := hB1 T G S₀ w n ν w209012 hw hν
  let col : T → Fin (2 * ρ + 1) → K := fun b i => Φ (y i) b
  by_cases w477261 : Submodule.span K (col '' ⋃ t, S t) = ⊤
  · exfalso
    obtain ⟨p, t, hli, hpS, w786047⟩ := w347809 K T (2 * ρ + 1) col S w477261
    let M : Matrix (Fin (2 * ρ + 1)) (Fin (2 * ρ + 1)) K := Matrix.of fun j a => col (p j) a
    have hM : M.det ≠ 0 := by
      have : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
      exact (Matrix.isUnit_iff_isUnit_det M).1 this |>.ne_zero
    have w739625 : IsIntegral ℤ M.det := by
      let M' : Matrix (Fin (2 * ρ + 1)) (Fin (2 * ρ + 1)) (integralClosure ℤ K) :=
        Matrix.of fun j a => ⟨M j a, hint _ _⟩
      have e : M.det = algebraMap (integralClosure ℤ K) K M'.det := by
        rw [RingHom.map_det]; rfl
      rw [e]
      exact M'.det.2
    have w908846 : ∀ (σ : K ≃ₐ[ℚ] K) j (ξ : Fin (2 * ρ + 1) → ℂ), (∀ a, ‖ξ a‖ ≤ 1) →
        ‖∑ a, ξ a * ((σ (M j a) : K) : ℂ)‖ ≤ (2 * ρ + 1 : ℕ) * B := by
      intro σ j ξ hξ
      calc ‖∑ a, ξ a * ((σ (M j a) : K) : ℂ)‖ ≤ ∑ a, ‖ξ a * ((σ (M j a) : K) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin (2 * ρ + 1), B := Finset.sum_le_sum fun a _ => by
          rw [norm_mul]
          exact (mul_le_mul (hξ a) (w700477 σ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
        _ = (2 * ρ + 1 : ℕ) * B := by simp
    have w821773 : 1 ≤ (((2 * ρ + 1 : ℕ) : ℝ) * B) := by
      have : (1 : ℝ) ≤ ((2 * ρ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith
    have hC : ∀ σ : K ≃ₐ[ℚ] K, ‖((σ M.det : K) : ℂ)‖ ≤ (((2 * ρ + 1 : ℕ) : ℝ) * B) ^ (2 * ρ + 1) := by
      intro σ
      have := w604786 w789047 M σ (fun _ => ((2 * ρ + 1 : ℕ) : ℝ) * B)
        (fun j ξ hξ _ => w908846 σ j ξ hξ)
      simpa using this
    have : Fintype G := Fintype.ofFinite G
    let good : G → Finset (Fin (2 * ρ + 1)) := fun γ => Finset.univ.filter fun j =>
      ∃ m, t j = m + 1 ∧ ∃ k : ℤ, γ • p j - k • w ∈ S m
    have w926297 : ∀ γ : G, ‖((s γ M.det : K) : ℂ)‖ ≤
        (((2 * ρ + 1 : ℕ) : ℝ) * B) ^ (2 * ρ + 1) * Real.exp (-(-((good γ).card * Real.log ε))) := by
      intro γ
      choose A' c hc1 w009678 using hγ γ
      refine (w604786 w789047 M (s γ)
        (fun j => if j ∈ good γ then ε * (((2 * ρ + 1 : ℕ) : ℝ) * B) else ((2 * ρ + 1 : ℕ) : ℝ) * B)
        ?_).trans (le_of_eq ?_)
      · intro j ξ hξ w118788
        split_ifs with hj
        · obtain ⟨m, htm, k, hk⟩ := (Finset.mem_filter.1 hj).2
          set q := γ • p j - k • w with hq
          have w307406 : ∀ x ∈ S₀, ∑ a, ξ a * c (y a) * Φ (A' (y a)) (q + x) = 0 := by
            intro x hx
            have hz : γ⁻¹ • (q + x) ∈ S m := w903318 m γ⁻¹ _ (w995637 m q hk x hx)
            have w217862 := w786047 j m htm _ hz
            have key : ∀ v ∈ Submodule.span K ((fun i => col (p i)) '' {i | i < j}),
                ∑ a, ξ a * ((s γ (v a) : K) : ℂ) = 0 := by
              intro v w573381
              induction w573381 using Submodule.span_induction with
              | mem x hx =>
                obtain ⟨i, hi, rfl⟩ := hx
                exact w118788 i hi
              | zero => simp
              | add x x' _ _ hx hx' =>
                simp only [Pi.add_apply, map_add, IntermediateField.coe_add, mul_add,
                  Finset.sum_add_distrib, hx, hx', add_zero]
              | smul e x _ hx =>
                simp only [Pi.smul_apply, smul_eq_mul, map_mul, IntermediateField.coe_mul]
                calc ∑ a, ξ a * (((s γ e : K) : ℂ) * ((s γ (x a) : K) : ℂ))
                    = ((s γ e : K) : ℂ) * ∑ a, ξ a * ((s γ (x a) : K) : ℂ) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = 0 := by rw [hx, mul_zero]
            rw [← key _ w217862]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_assoc, w009678 (y a) (γ⁻¹ • (q + x)), smul_inv_smul]
          have hbound := w512847 (fun a => A' (y a)) (fun a => ξ a * c (y a)) q k w307406
          have e1 : ∑ a, ξ a * c (y a) * Φ (A' (y a)) (q + k • w) =
              ∑ a, ξ a * ((s γ (M j a) : K) : ℂ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hq, sub_add_cancel, mul_assoc, ← w009678 (y a) (p j)]
            rfl
          have e2 : ∑ a, ‖ξ a * c (y a)‖ ≤ ((2 * ρ + 1 : ℕ) : ℝ) := by
            calc ∑ a, ‖ξ a * c (y a)‖ ≤ ∑ _a : Fin (2 * ρ + 1), (1 : ℝ) :=
                  Finset.sum_le_sum fun a _ => by rw [norm_mul, hc1, mul_one]; exact hξ a
              _ = ((2 * ρ + 1 : ℕ) : ℝ) := by simp
          rw [← e1]
          refine hbound.trans ?_
          have : B * ∑ a, ‖ξ a * c (y a)‖ ≤ B * ((2 * ρ + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left e2 (by linarith)
          nlinarith
        · exact w908846 (s γ) j ξ hξ
      · rw [neg_neg, Real.exp_nat_mul, Real.exp_log hε]
        calc ∏ j, (if j ∈ good γ then ε * (((2 * ρ + 1 : ℕ) : ℝ) * B) else ((2 * ρ + 1 : ℕ) : ℝ) * B)
            = ∏ j, (((2 * ρ + 1 : ℕ) : ℝ) * B) * (if j ∈ good γ then ε else 1) :=
              Finset.prod_congr rfl fun j _ => by split_ifs <;> ring
          _ = (((2 * ρ + 1 : ℕ) : ℝ) * B) ^ (2 * ρ + 1) * ε ^ (good γ).card := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have h4 := w503436 K G s d M.det ((((2 * ρ + 1 : ℕ) : ℝ) * B) ^ (2 * ρ + 1))
      (fun γ => -((good γ).card * Real.log ε)) hd hM w739625 (one_le_pow₀ w821773) hC w926297
    obtain ⟨P, hPc, hPx⟩ := hP
    have w901035 : LinearIndependent ℂ fun j (i : Fin (2 * ρ + 1)) => ((M j i : K) : ℂ) := by
      have w557112 : ((K.val : K →ₐ[ℚ] ℂ).toRingHom.mapMatrix M).det ≠ 0 := by
        rw [← RingHom.map_det]
        simpa using hM
      exact Matrix.linearIndependent_rows_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit w557112))
    have w632629 : (Finset.univ.filter fun j => t j = 0).card ≤ ρ := by
      refine w527021 _ w901035 _ P hPc (fun p₀ i => ((Φ (y i) p₀ : K) : ℂ)) ?_
      intro j hj
      have hmem : p j ∈ S₀ := by
        have := hpS j
        rw [(Finset.mem_filter.1 hj).2, hS0] at this
        exact this
      obtain ⟨p₀, hp₀, c₀, hc₀⟩ := hPx _ hmem
      exact ⟨p₀, hp₀, c₀, funext fun i => by simpa [M, col] using hc₀ i⟩
    have hJ1 : ρ + 1 ≤ (Finset.univ.filter fun j => ¬ t j = 0).card := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin (2 * ρ + 1) => t j = 0)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hswap : ∑ γ, (good γ).card = ∑ j, (Finset.univ.filter fun γ => j ∈ good γ).card := by
      calc ∑ γ, (good γ).card = ∑ γ, ∑ j, if j ∈ good γ then 1 else 0 := by
            simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        _ = ∑ j, ∑ γ, if j ∈ good γ then 1 else 0 := Finset.sum_comm
        _ = ∑ j, (Finset.univ.filter fun γ => j ∈ good γ).card := by
            simp only [Finset.sum_boole, Nat.cast_id]
    have w725415 : (ρ + 1) * Nat.card G ≤ ν * ∑ γ, (good γ).card := by
      calc (ρ + 1) * Nat.card G
          ≤ (Finset.univ.filter fun j => ¬ t j = 0).card * Nat.card G := Nat.mul_le_mul_right _ hJ1
        _ = ∑ _j ∈ Finset.univ.filter fun j => ¬ t j = 0, Nat.card G := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.filter fun j => ¬ t j = 0,
              ν * (Finset.univ.filter fun γ => j ∈ good γ).card := by
            refine Finset.sum_le_sum fun j hj => ?_
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_filter.1 hj).2
            have hp : p j ∈ S (m + 1) := by rw [← Nat.succ_eq_add_one, ← hm]; exact hpS j
            refine (w279961 m (p j) hp).trans_eq ?_
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            congr 2
            ext γ
            simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, hm, Nat.succ_eq_add_one,
              Nat.add_right_cancel_iff, exists_eq_left']
        _ ≤ ∑ j, ν * (Finset.univ.filter fun γ => j ∈ good γ).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ν * ∑ γ, (good γ).card := by rw [hswap, Finset.mul_sum]
    refine w610930 (ρ := ρ) (ν := ν) (d := d) (G := (Nat.card G : ℝ))
      (S := ∑ γ, ((good γ).card : ℝ)) (L := -Real.log ε) (l := Real.log ((2 * ρ + 1) * B))
      (by exact_mod_cast Nat.card_pos) (Real.log_nonneg (by push_cast at w821773; exact w821773))
      (by exact_mod_cast w725415) ?_ w463900
    rw [Real.log_pow, Finset.sum_neg_distrib, ← Finset.sum_mul] at h4
    push_cast at h4
    linarith
  · obtain ⟨f, w029106, w657703⟩ :=
      (Submodule.span K (col '' ⋃ t, S t)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 w477261)
    let ξ : Fin (2 * ρ + 1) → K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ v, f v = ∑ i, v i * ξ i := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ]; rfl
    refine ⟨fun i => ((ξ i : K) : ℂ), ?_, ?_⟩
    · intro h0
      apply w029106
      have hξ : ∀ i, ξ i = 0 := fun i => by
        have := congrFun h0 i
        simpa using this
      refine LinearMap.ext fun v => ?_
      rw [hf v, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hξ i, mul_zero]
    · intro x hx j
      obtain ⟨t, ht⟩ := w835172 x hx j
      have hmem : col (x + j • w) ∈ Submodule.span K (col '' ⋃ t, S t) :=
        Submodule.subset_span ⟨_, Set.mem_iUnion.2 ⟨t, ht⟩, rfl⟩
      have h0 := w657703 hmem
      rw [LinearMap.mem_ker, hf] at h0
      have w918091 := congrArg (fun z : K => (z : ℂ)) h0
      push_cast at w918091
      rw [← w918091]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end w230523
