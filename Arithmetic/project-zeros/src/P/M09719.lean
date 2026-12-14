module

public import P.M70871
public import P.M77328
public import P.M83483
public import P.M89965
public import P.M68406

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w083733

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w745640 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := w933315 (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := w933315 ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := w933315 (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := w933315 u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

open Classical in
theorem w167505 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.w323743 ω S n q) (hq' : w.w323743 ω S n q') (w985840 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (w619423 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hTS : (T : ℝ) = S)
    {Z : w131897 → (α : σ) → w778835 w.D (q α)} {X' : w131897 → (α : σ) → w778835 w.D (q' α)} {I I' : Finset v642603}
    (hd : Disjoint I I') (w437781 : w369767 (v908891 Z X')) (w750698 : w704569 Z (w886509 I)) (w094024 : w704569 (w886509 I) Z)
    (hXI : w704569 X' (w886509 I')) (hIX : w704569 (w886509 I') X') {y₀ : w.W.M.F} {f₀ : Nat.Primes → ℝ}
    (w496738 : ∀ P ∈ ω.S, ∀ E : σ × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w098394 P n (v918804 S) E (w620349 w fun α o => w251105 (w.v072991 1) (Z o α) (w136914 (w.v072991 1) (X' o α))) →
        dist (w.v040221 P y₀) (w.v886128.v896483 P n (a P) E) ≤ f₀ P)
    (y : w.W.M.F) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w098394 P n (4 * v918804 S) E (w620349 w fun γ o => v265048.w184158 Z X' γ o) ∧
      (dist (w.v040221 P y) ((((w.v040221 P y₀ ⊞₂ θ • w851296 (w.A.res P) X') ⊞₂ T • w851296 (w.A.res P) Z) ⊞₂
          T • w457746 (w.A.res P) I) ⊞₂ θ • w457746 (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.v040221 P y) (w.v886128.v896483 P n (w528687 a θ P) E) ≤ f₀ P + S⁻¹ ^ 2) := by
  classical
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.w231743 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.v728609
  have w179842 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card (σ × (L ≃ₐ[ℚ] L))) : (0 : ℝ) ≤ _); linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    linarith
  have w240723 : 0 ≤ w883580.v918804 S := by unfold w883580.v918804; positivity
  have w074126 : w883580.v918804 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold w883580.v918804
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have w371840 : S * w883580.v918804 S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * w883580.v918804 S = S⁻¹ ^ 19 := by unfold w883580.v918804; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have w159835 : w883580.v918804 S ≤ S * w883580.v918804 S := le_mul_of_one_le_left w240723 (by linarith)
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have w157548 : ∀ x y : ℝ, 0 ≤ x → x * S ^ 20 ≤ y → x / y ≤ w883580.v918804 S := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · rw [← hx0, zero_div]; exact w240723
    have hy : 0 < y := lt_of_lt_of_le (by positivity) hxy
    rw [div_le_iff₀ hy]
    unfold w883580.v918804
    rw [inv_pow]
    calc x = (S ^ 20)⁻¹ * (x * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * y := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hSp : P ∈ w.w467740 := hω hP
  have w134757 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  have w336062 : w369767 Z := (w250976.1 w437781).1
  have w815779 : w369767 X' := (w250976.1 w437781).2.1
  have w402867 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) w264161).trans (w985840 α)
  have w306116 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact w619423 α P hP
  have w906432 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ w883580.v918804 S := fun α =>
    w157548 _ _ (by positivity) (w306116 α)
  have w416486 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ w883580.v918804 S := fun α =>
    w157548 _ _ (by positivity) ((w306116 α).trans (w402867 α))
  have w069565 : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * w883580.v918804 S := fun α => by
    rw [mul_div_assoc]
    exact mul_le_mul hD (w157548 _ _ (Nat.cast_nonneg _) (w985840 α)) (by positivity) hS0.le
  have w060946 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
    rw [Nat.cast_pow]; exact (hq α).2 P hP
  have w635415 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact (hq' α).2 P hP
  obtain ⟨Θ, w223361, _, _, _, _, _, _, dec, w952105, F, F', Q, Q', hinj, w376249, w554030, w813456, hU, w483802, w983376⟩ :=
    w077250 w437781 (m := (P : ℕ) ^ n) (fun α => w883580.v265048.w070487 w088852 (w060946 α))
      (fun α => w883580.v265048.w070487 w088852 (w635415 α))
  have w076856 := w260297.w537398 w hSp w554030 w813456 hU (t := 4 * w883580.v918804 S)
    (fun α => (w483802 α).trans ((w416486 α).trans (by linarith)))
    (fun α => (w983376 α).trans ((w906432 α).trans (by linarith)))
  refine ⟨_, w076856, fun w926297 => ?_⟩
  obtain ⟨hA, -, w463900⟩ := id ha
  have w835137 : ∀ i, w849085 n (a P i) := (hA P hP).1
  have w666066 : ∀ i j μ, (a P i j μ : ℝ) ≤ S := (hA P hP).2
  have w998374 : (n : ℝ) * Real.log P ≤ S := w463900 P hP
  have w158248 : ∀ α, ∀ P' ∈ ω.S, (P' : ℕ) ^ n ≤ q α := fun α P' hP' =>
    w883580.v265048.w070487 w088852 (by rw [Nat.cast_pow]; exact (hq α).2 P' hP')
  have w827726 : ∀ α, ∀ P' ∈ ω.S, (Fintype.card w.D : ℝ) * (P' : ℝ) ^ n * S ^ 20 ≤ q α := fun α P' hP' =>
    (w619423 α P' hP').trans (w402867 α)
  obtain ⟨-, -, htP⟩ := w431347 (by linarith) hω ha w158248 w827726
    (X := fun α o => w251105 (w.v072991 1) (Z o α) (w883580.Field.w136914 (w.v072991 1) (X' o α))) (v265048.w617326 (w.v072991 1) w437781)
  obtain ⟨-, -, -, E'', w005286⟩ := htP P hP
  obtain ⟨w905690, w487369⟩ := w260297.w889874 w hSp w554030 w813456 w437781 hU w483802 w983376
  have w011886 : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
  have w528198 : ∀ t h : ℝ, 0 ≤ w001460 t h := fun t h => Real.sqrt_nonneg _
  have h1 : dist (w.v040221 P y₀) (w.v886128.v896483 P n (a P) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2 + w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2)) ≤
      f₀ P + S⁻¹ ^ 4 := by
    have w813094 : ∀ i : σ × (L ≃ₐ[ℚ] L), v780494 (fun o => E'' i o ≠ w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2 + w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2) ≤
        w883580.v918804 S + (w883580.v918804 S + w883580.v918804 S + S * w883580.v918804 S) := fun i =>
      (w883580.v265048.w552676 (E'' i)
        (fun o => w.w293067 P n (i.2 • w883580.Field.w136914 (w.v072991 1)
          (w251105 (w.v072991 1) (Z o i.1) (w883580.Field.w136914 (w.v072991 1) (X' o i.1)))))
        (fun o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2 + w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2)).trans
          (add_le_add (w005286.2 i) ((w487369 i.1 i.2).trans (by linarith [w416486 i.1, w906432 i.1, w069565 i.1])))
    have w965006 := w.v886128.w016761 P w835137 w666066 w005286.1 w905690 (by positivity) (by linarith) w813094
    have w964068 : dist (w.v886128.v896483 P n (a P) E'')
        (w.v886128.v896483 P n (a P) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2 + w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2)) ≤ S⁻¹ ^ 4 := by
      refine w965006.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w179842 (by linarith))
        (w528198 _ _)).trans ?_)
      exact w327340.w438051 w088852 (by positivity) (by linarith) w011886 w998374
    calc dist (w.v040221 P y₀) (w.v886128.v896483 P n (a P) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2 + w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2))
        ≤ dist (w.v040221 P y₀) (w.v886128.v896483 P n (a P) E'') + dist (w.v886128.v896483 P n (a P) E'')
            (w.v886128.v896483 P n (a P) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2 + w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2)) :=
          dist_triangle _ _ _
      _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (w496738 P hP E'' w005286) w964068
  have w729437 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hct : (Fintype.card σ : ℝ) * w883580.v918804 S ≤ S⁻¹ ^ 19 := by
    calc (Fintype.card σ : ℝ) * w883580.v918804 S ≤ S * w883580.v918804 S := mul_le_mul_of_nonneg_right hcard w240723
      _ = S⁻¹ ^ 19 := by unfold w883580.v918804; field_simp
  have w789946 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => w416486 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have w169844 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => w906432 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have w523757 := v265048.w096924 w336062 hS0.le (fun α => (hq α).1) hcard
  have w674471 := v265048.w096924 w815779 hS0.le (fun α => (hq' α).1) hcard
  have w846386 : 0 ≤ Real.log (Fintype.card ((α : σ) → w778835 w.D (q α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have w625571 : 0 ≤ Real.log (Fintype.card ((α : σ) → w778835 w.D (q' α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have w630752 := (w.w448164 hSp n).1
  have hη := (w260297.w029789 (w.core P).W' (w.v072991 1) (w260297.w687699 w P hSp n) w630752
    w336062 hinj (w250976.1 hU).1 w483802 (w789946.trans w729437)).trans
      (w883580.v265048.w802669 w088852 (Finset.sum_nonneg fun α _ => by positivity) w789946 w846386 w523757.2)
  have w018422 := (w260297.w029789 (w.core P).W' (w.v072991 1) (w260297.w687699 w P hSp n) w630752
    w815779 w376249 (w250976.1 hU).2.1 w983376 (w169844.trans w729437)).trans
      (w883580.v265048.w802669 w088852 (Finset.sum_nonneg fun α _ => by positivity) w169844 w625571 w674471.2)
  have w855068 : w369767 (v908891 (v908891 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2) Q)
      (v908891 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2) Q')) := by
    let w316332 : w778835 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.w448164 hSp n)
    let Φ : (σ → w778835 w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) w316332).trans (Equiv.curry _ _ _).symm
    convert w063112.w523873 hU
      ((Φ.prodCongr (Equiv.refl _)).prodCongr (Φ.prodCongr (Equiv.refl _))) using 1 <;> (funext o; rfl)
  have w438916 : ∀ i j μ, a P i j μ ≤ T := fun i j μ => by
    rw [← NNReal.coe_le_coe, hTS]; exact w666066 i j μ
  have h3 := w.v886128.w379350 P w134757 (θ := θ) w835137 (fun i μ => w438916 i 0 μ) w438916 hd w336062.1 w815779.1 w750698 w094024
    hXI hIX w855068 hη w018422
    (f := fun i z => w.w293067 P n (i.2 • w883580.Field.w136914 (w.v072991 1) (z i.1)))
    (f' := fun i z => w.w293067 P n (i.2 • w883580.Field.w136914 (w.v072991 1) (z i.1))) (τ' := w883580.v918804 S) w240723 (by linarith)
    (fun i => (w260297.w353728 w hSp w554030 (Q := Q) i.1 i.2).trans ((w483802 i.1).trans (w416486 i.1)))
    (fun i => (w260297.w353728 w hSp w813456 (Q := Q') i.1 i.2).trans ((w983376 i.1).trans (w906432 i.1)))
  have h4 : 4 * S * Fintype.card (σ × (L ≃ₐ[ℚ] L)) * w001460 (2 * w883580.v918804 S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w179842 (by linarith)) (w528198 _ _)).trans ?_
    exact w265178 w088852 (by positivity) (by linarith) w011886 w998374
  have hsplit : w.v886128.v896483 P n (w528687 a θ P) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2) =
      w.v886128.v896483 P n (fun i j μ => min (a P i j μ) θ) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2) ⊞₂
        w.v886128.v896483 P n (fun i j μ => a P i j μ - θ) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2) := by
    have w216564 := ((w453342 ha hσ θ).1 P hP).1
    rw [← w883580.w178017.w186621 w.v886128 P n (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)).symm w216564 w076856.1]
    rw [w883580.w178017.w333059 w.v886128 P w134757 (fun k => w216564 _) ?_]
    · rfl
    · convert w063112.w523873 w076856.1
        (Equiv.arrowCongr (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)) (Equiv.refl (ZMod ((P : ℕ) ^ n)))) using 1 <;>
        (funext o; rfl)
  rw [hsplit]
  have h2 := w745640 (w.v040221 P y₀)
    (w.v886128.v896483 P n (a P) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2 + w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2))
    (θ • w851296 (w.A.res P) X') (T • w851296 (w.A.res P) Z) (T • w457746 (w.A.res P) I) (θ • w457746 (w.A.res P) I')
  have hfin := w883580.v265048.w595755 (f := f₀ P) w088852 θ.2 hθ
  have w895817 := dist_triangle4 (w.v040221 P y)
    ((((w.v040221 P y₀ ⊞₂ θ • w851296 (w.A.res P) X') ⊞₂ T • w851296 (w.A.res P) Z) ⊞₂ T • w457746 (w.A.res P) I) ⊞₂
      θ • w457746 (w.A.res P) I')
    ((((w.v886128.v896483 P n (a P) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2 + w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2) ⊞₂
      θ • w851296 (w.A.res P) X') ⊞₂ T • w851296 (w.A.res P) Z) ⊞₂ T • w457746 (w.A.res P) I) ⊞₂ θ • w457746 (w.A.res P) I')
    (w.v886128.v896483 P n (fun i j μ => min (a P i j μ) θ) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F o i.1) i.2) ⊞₂
      w.v886128.v896483 P n (fun i j μ => a P i j μ - θ) (fun i o => w099053 (w.v072991 1) (w260297.w687699 w P hSp n) (F' o i.1) i.2))
  rw [hTS] at h3
  have h5 := w895817.trans (add_le_add (add_le_add w926297 h2) h3)
  have w911673 := h5.trans (add_le_add (add_le_add le_rfl h1)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  exact w911673.trans hfin

end w920300.v493898.w083733
