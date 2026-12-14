import P.M82765

section

noncomputable section

namespace w403962.w693281

open w357961 w357961.w560388.w846893 MvPolynomial NumberField

private theorem w991597 : w439130.v023688 0 = 0 := by simp [w439130.v023688]

private theorem w291279 (x y : ℤ) : w439130.v023688 (x * y) ≤ w439130.v023688 x + w439130.v023688 y := by
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private theorem w499742 {x y : ℤ} (h : |x| ≤ |y|) : w439130.v023688 x ≤ w439130.v023688 y := by
  unfold w439130.v023688
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem w275051 (x : ℤ) (n : ℕ) : w439130.v023688 (x ^ n) ≤ n * w439130.v023688 x := by
  induction n with
  | zero => simp [w439130.v023688]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [w291279 (x ^ n) x]

private theorem w486957 (x : ℤ) : w439130.v023688 |x| = w439130.v023688 x := by simp [w439130.v023688]

private theorem w108753 (b : Prop) [Decidable b] (x : ℤ) :
    w439130.v023688 ((if b then 1 else -1) * x) = w439130.v023688 x := by
  split_ifs <;> simp [w439130.v023688]

private theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w439130.v896959.w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold w439130.v896959.w627752
  linarith [Real.log_nonneg h]

private theorem w663215 {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * w153122 d ≤ w713114 k ∧
      w269377 d k + 1 ≤ w713114 k ∧
      w926116 d ≤ w713114 k ∧
      20 * d * w153122 d ≤ w713114 k ∧
      2 * k + 2 ≤ w713114 k ∧
      w153122 d ≤ w713114 k := by
  have hP : w153122 d ≤ w153122 k := by
    unfold w153122; gcongr
  have hN : w926116 d ≤ w926116 k := by unfold w926116; gcongr
  have hB : w269377 d k ≤ w269377 k k := by
    unfold w269377; gcongr
  have h1 : 0 < w153122 k := by unfold w153122; positivity
  have hS : w269377 k k + w926116 k + w153122 k ≤
      w713114 k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * w153122 d ≤ w713114 k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * w153122 d ≤ 20 * k ^ 2 * w153122 d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ w713114 k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem w702192 {σ R : Type} [CommRing R] (x : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem w363425 {σ τ R : Type} [CommRing R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem v851750 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R)
    (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (v089293 Δ e P) = Δ ^ e * eval x P := by
  unfold v089293
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have w795580 : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel w795580]
  rw [this]
  ring

private theorem v807463 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

theorem w499050 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : w200268 F d θ f Δ co) (hdk : d ≤ k) (w143865 : 0 < n) (hnk : n ≤ k)
    (w936500 : Nf.totalDegree ≤ d) (w464790 : ∀ a, w439130.v023688 (Nf.coeff a) ≤ w926116 d *
        w439130.v896959.w627752 F)
    (w945698 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (w815984 : ∀ q, (ρ' q).totalDegree ≤ k)
    (w262645 : ∀ q a, w439130.v023688 ((ρ' q).coeff a) ≤
      J / (((Q + 1) * w713114 k : ℕ) : ℝ) + w269377 d k *
          w439130.v896959.w627752 F)
    (w509412 : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (v089293 (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : w439130.v285448 (ι × Fin d) (κ × Fin d) Unit n s (w713114 k) J₀ Q)
    (hJ₀ : J₀ ≤ J) (w513829 : (((Q + 1) * w713114 k : ℕ) : ℝ) * w439130.v896959.w627752 F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * w713114 k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ w439130.v023688 (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (w439130.v023688 (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (w354958 : w439130.v023688 M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ w713114 k < p ∧
      w903762 p n s (w713114 k) ρ' (fun q => τ q.1 + w281334 k)
        (fun j => γ j + w281334 k * k) (w516089 co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨w937003, hrel, w581550, w770638, w186242, hpe⟩ := w663215 hdk
  set B := w713114 k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := w421693 F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have w252782 : w439130.v896959.w627752 F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have w452276 : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have w122023 : (Q : ℝ) * (B * x) ≤ J := by linarith
  have w434634 : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg w452276]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * w439130.v896959.w627752 F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) w252782 (by linarith) (by positivity)
  have w632629 : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans w122023
  have hws : w281334 k * (20 * k ^ 2) = 1 := by unfold w281334; field_simp
  have w125194 : 0 ≤ w281334 k := by unfold w281334; positivity
  have w828657 : w281334 k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have w953645 : w439130.v023688 (M * Δ) ≤ B * J := by
    have := hc _ hpe
    have w892758 : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) w632629
    linarith [w291279 M Δ, hT.w977616]
  have w225198 : ∀ j, eval z' (w516089 co Nf z u j) = |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have w665536 : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [w945698, ← hT.w026292, map_mul, v807463, hT.finrank_eq]
    rw [w516089, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [w665536]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => w516089 co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + w281334 k) (fun j => γ j + w281334 k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) w953645
  ·
    intro q
    have h1 : (w153122 d : ℝ) * w439130.v896959.w627752 F ≤ w281334 k * J := by
      have := hc _ w937003
      push_cast at this
      have e : (w153122 d : ℝ) * w439130.v896959.w627752 F =
          w281334 k * (20 * k ^ 2 * w153122 d * w439130.v896959.w627752 F) := by
        linear_combination (-(w153122 d * w439130.v896959.w627752 F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans w434634) w125194
    exact ⟨by linarith [hT.w430114 (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  ·
    intro q
    refine ⟨⟨(w815984 q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (w269377 d k : ℝ) * w439130.v896959.w627752 F ≤ w269377 d k *
        x := by
        gcongr
      have h2 : ((w269377 d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrel) (by linarith)
      push_cast at h2
      linarith [w262645 q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (w509412 i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.w026292, mul_comm]
      rw [w363425, hl, v851750 _ _ _ _ ((hρ i).1.trans k.le_succ), (hρ i).2.2,
        mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, w702192, mul_comm]
  ·
    intro j hj
    obtain ⟨hgk, w333736, w528902, w328243⟩ := hu j hj
    have w595136 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, w991597, zero_div, mul_zero] at w328243
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have w800715 : w439130.v023688 (Algebra.norm ℤ (z (u j))) ≤ w439130.v023688 (Δ ^ d * Algebra.norm ℤ (z (u j))) :=
        by
      apply w499742
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have w974735 : w439130.v023688 (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * w439130.v023688 Δ ≤ d * (w153122 d * w439130.v896959.w627752 F) := by
        gcongr; exact hT.w977616
      have e2 := hc _ w770638
      push_cast at e2
      linarith [w291279 (Δ ^ d) (Algebra.norm ℤ (z (u j))), w275051 Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold w516089
      rw [coeff_C_mul, w108753]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : w439130.v023688 ((rename
          (fun a => (u j, a)) Nf).coeff m) ≤ w926116 d * w439130.v896959.w627752 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact w464790 b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, w991597]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ w581550)
    · rw [w225198]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) w595136)
    · rw [w225198, w486957]
      exact w974735
    · rw [Fintype.sum_unique, w225198, w486957]
      have e1 : w281334 k * k = 1 / 20 * (1 / k) := by unfold w281334; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have w694113 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (w439130.v023688 (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (w439130.v023688 (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end w403962.w693281
