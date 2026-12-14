module
public import P.M81770
public import P.M59614
public import P.M42048
public import P.M26054
public import P.M09967
public import P.M23022

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups
open w387988.w688967

private theorem w917033 (p : ℕ) (hp : w336002 ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ w336002 :=
    w672791 ▸ w099248 160 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

open Classical in
private theorem w362839 {F : Type} [Field F] [NumberField F] (w703352 : w293809)
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p))
    (hr : ∀ σ v, w465311 W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range ≤ 60) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ 60 ∧
      ∀ σ ∈ K.fixingSubgroup, ∀ T : w316265 W, p • T = 0 →
        w465311 W σ T ∈ AddSubgroup.zmultiples T := by
  obtain ⟨L, w950324, -, hL⟩ := w439130.v262029.v131027.w119419 w703352 F W p hΔ hp3
  set N := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf r.range with hN
  set q := (QuotientGroup.mk' N).comp r.rangeRestrict with hq
  have w441061 : ∀ σ, σ ∈ q.ker ↔ r σ ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    intro σ
    rw [MonoidHom.mem_ker, hq, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf, MonoidHom.coe_rangeRestrict]
  have w549564 : L.fixingSubgroup ≤ q.ker := by
    intro σ hσ
    rw [w441061]
    have hfix := (hL σ).1 hσ
    have h1 : r σ = 1 := by
      refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
      apply he.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Units.val_one, Matrix.one_mulVec, ← hr]
      apply hfix
      rw [← map_nsmul, w771494, map_zero]
    rw [h1]
    exact Subgroup.one_mem _
  have hopen : IsOpen (q.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono w549564 L.fixingSubgroup_isOpen
  let H : ClosedSubgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = q.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional F (IntermediateField.fixedField H.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (hfix ▸ hopen)
  refine ⟨_, hfin, ?_, fun σ hσ T hT => ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, Subgroup.index_ker]
    have : Finite (↥r.range ⧸ N) := inferInstance
    calc Nat.card q.range ≤ Nat.card (↥r.range ⧸ N) := Subgroup.card_le_card_group _
      _ = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range := rfl
      _ ≤ 60 := hidx
  · rw [hfix, w441061] at hσ
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hσ
    obtain ⟨v, rfl⟩ := he.2 T hT
    refine w851211 W p e σ (r σ) (hr σ) v μ ?_
    rw [← hμ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]

theorem w593791 : w754395 := by
  classical
  intro w703352 w039027 w732115 w636541 hIn w911481 hTS hSc w790653 w969528 F _ _ W p hΔ hp w251034 hpd w619423
  obtain ⟨hL, w164283⟩ := w917033 p w251034
  have hh : 0 ≤ ht (w420111 W) := by unfold ht; positivity
  have w831488 : 1 ≤ log p := by linarith
  have w643367 : log p ^ 3 ≤ log p ^ 21 := pow_le_pow_right₀ w831488 (by norm_num)
  have w257914 : log p ≤ log p ^ 3 := le_self_pow₀ w831488 (by norm_num)
  have w088676 : 1 ≤ log p ^ 3 := one_le_pow₀ w831488
  have w229907 : 1000 * log p ^ 3 ≤ log p ^ 4 := by
    rw [pow_succ]
    exact mul_comm (log p ^ 3) 1000 ▸ mul_le_mul_of_nonneg_left hL (by positivity)
  have hp2 : (2 : ℝ) ^ 200 ≥ 2000 := by norm_num
  have hpr : (2 : ℝ) / (p + 1) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have w713911 : 2 / ((p : ℝ) + 1) * ht (w420111 W) ≤ 1 / 1000 * ht (w420111 W) :=
    mul_le_mul_of_nonneg_right hpr hh
  have w582792 : (1 : ℝ) / p ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have w016644 : 1 / (p : ℝ) * ht (w420111 W) ≤ 1 / 1000 * ht (w420111 W) :=
    mul_le_mul_of_nonneg_right w582792 hh
  have w729210 : 5 ≤ p := by
    have : (5 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have w937357 := w969528 F W p hΔ hp w251034 hpd w619423
  have hL2 : log p ^ 2 ≤ log p ^ 3 := pow_le_pow_right₀ w831488 (by norm_num)
  by_cases hc : W.c₄ = 0 ∨ W.c₆ = 0
  · exact Or.inl (w914616 W p hΔ w164283 hc)
  push Not at hc
  obtain ⟨w148024, w833170⟩ := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := w703352 F W p hΔ (by omega)
  obtain ⟨r, hr⟩ := w859689 F W p e he
  set G := r.range with w281082
  have hG : ∀ σ, ∃ g ∈ G, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v) :=
    fun σ => ⟨r σ, ⟨σ, rfl⟩, hr σ⟩
  have hG' : ∀ g ∈ G, ∃ σ, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v) := by
    rintro g ⟨σ, rfl⟩
    exact ⟨σ, hr σ⟩
  obtain ⟨w345993, w919057, w430752⟩ := w911481 F W p hΔ w148024 w833170 hp w729210
  have theta : (ht (w420111 W) ≤ log p ^ 21 ∨ w954865 W p (if p % 3 = 2 then 2 else 10)) →
      (p % 3 = 1 → ht (w420111 W) ≤ log p ^ 3 ∨
        w299201 W p 3 ≤ 59 * (ht (w420111 W) / 5000 + log p ^ 3)) →
      ht (w420111 W) ≤ log p ^ 21 ∨
        w647290 (w420111 W / 1728) ≤ 47 / 48 * ht (w420111 W) + log p ^ 4 := by
    have hp3 : p % 3 ≠ 2 → p % 3 = 1 := by
      intro h2
      have h0 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    rintro (h1 | h1) h3
    · exact Or.inl h1
    · by_cases w311477 : p % 3 = 2
      · simp only [w311477, ↓reduceIte] at h1
        have := w919057 h1
        right; linarith
      · simp only [w311477, ↓reduceIte] at h1
        rcases h3 (hp3 w311477) with h4 | h4
        · exact Or.inl (h4.trans w643367)
        · have := w430752 h1
          right; linarith
  by_cases w157548 : p ∣ Nat.card G
  · rcases w039027 p G w157548 with ⟨v, w961853, w573381⟩ | w862524
    · obtain ⟨w132871, hTs⟩ := w348542 W p e he G hG v w961853 w573381
      have hE : ∀ k, k = 2 ∨ k = 3 → ht (w420111 W) ≤ log p ^ 3 ∨
          w299201 W p k ≤ ((({e v} : Finset (w316265 W)).card : ℕ) : ℝ) *
            (ht (w420111 W) / 5000 + log p ^ 3) := fun k hk =>
        w414622 w703352 w636541 hIn W p k {e v} hΔ w148024 w833170 hp w251034 hk (by simp [w132871])
          (fun τ _ _ => ⟨e v, by simp, hTs τ⟩)
      rcases hE 2 (Or.inl rfl) with h2 | h2
      · exact Or.inl (h2.trans w643367)
      rcases hE 3 (Or.inr rfl) with h3 | h3
      · exact Or.inl (h3.trans w643367)
      simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h2 h3
      right; linarith
    · exfalso
      apply w619423
      refine ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hG' _ (w862524 g)
      exact ⟨σ, fun v => by simpa using hσ v⟩
  · rcases w732115 p G w729210 w157548 with ⟨J, hJt, w485398, w513829⟩ | ⟨hidx, -⟩
    · by_cases w217862 : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := w217862
        obtain ⟨T, w132871, w857782, w337249, w828013⟩ := w445471 W p w729210 e he G hG J hJt w485398 w513829 a ha
        refine theta (hTS F W p T hΔ hp w251034 (by omega) w132871 w857782 w337249) fun _ => ?_
        rcases w414622 w703352 w636541 hIn W p 3 {T 0} hΔ w148024 w833170 hp w251034 (Or.inr rfl)
          (by simp [w132871]) (fun τ h3 _ => ⟨T 0, by simp, w828013 τ h3⟩) with h4 | h4
        · exact Or.inl h4
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h4
          right; linarith
      · push Not at w217862
        rcases w790653 F W p hΔ hp w251034 (by omega) (w638073 W p e he G hG J hJt w513829 w217862)
          with h1 | h1
        · exact Or.inl h1
        · have e1 : (23 / 24 + 1 / (p : ℝ)) * ht (w420111 W) =
              23 / 24 * ht (w420111 W) + 1 / p * ht (w420111 W) := by ring
          right; linarith
    · exfalso
      have w264636 : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      obtain ⟨K, w539050, w217829, hKs⟩ := w362839 w703352 W p hΔ (by omega) e he r hr w264636
      have w796932 : 20 ≤ p := by
        have : (20 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      have w859421 := hSc F W p K hΔ hp w796932 w539050 hKs
      have hK : 12 * finrank F K * finrank ℚ F ≤ 12 * 60 * finrank ℚ F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w217829)
      omega

end w387988
