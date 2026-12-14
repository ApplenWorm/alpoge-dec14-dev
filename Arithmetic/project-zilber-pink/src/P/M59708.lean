import P.M39453
import P.M66790

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w386578.H
export w581521.w643685 (w134706 v413262 w577144 v441415 w943200 w243048 w015360 w433464 w007594 w194740 w809348 v514832 w328365 w457180 w852311 w600750 w449764 w889322 w056619 w212028 w867876 w873392)
open MvPolynomial Matrix W W.w438850 w632733.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}

theorem w100591 [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : w988684 (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, w134706 B (w μ)) (ν : κ →₀ ℕ) : w134706 (Fintype.card (w988684 (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : w988684 _ d => w899633 M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := w643685.P.v957874 (B' := Fintype.card (w988684 (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, w481437]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem w750059 [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : w943200 Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (w988684 (Option τ) d) = N) (v : w988684 _ d → ℂ) (w573381 : w287700 Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : w988684 _ d → ℂ, w287700 Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      w134706 (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.w715738
  choose! l w702372 l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ w065886 Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := w643685.P.w579332 S _ (fun y (μ : w988684 _ d) => eval (v424999 (M ·) (l y • z y)) (w097175 μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [w097175, eval_monomial, one_mul, Finsupp.prod_pow]
      refine w643685.P.mono (w643685.P.v227210 _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => w643685.P.pow ?_ _) ?_
      · simpa [v424999] using w643685.P.v957874 Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, w690937])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (w416948 _ v).symm.trans (w573381 _ (zc y y.2))
  rw [w481437] at h0
  obtain ⟨w, ⟨w247127, w187560⟩, w579066⟩ := v918387 sp h0
  rw [← w481437] at w579066
  refine ⟨w, w938328.1 ((w400578 (w516044 _ (w221052 w))).2 (s2 d hQ _ (w516044 _ (w221052 w)) fun y hy => ?_)), w579066, fun ν => ?_⟩
  · have := (w416948 _ w).trans (w247127 ⟨y, hy⟩)
    rw [w448045, w615984 (w221052 w)] at this
    rw [w115095]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (w702372 y hy))
  · have := w100591 M D hM w w187560 ν
    rwa [hN] at this
theorem w768951 : w852311 := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (w988684 (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ w151875 _ d).trans (d2 _ (by simp))
  have w485701 := d2 1 (by omega)
  have w531433 := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have w644158 : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have w109557 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have w247127 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have w187560 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have w991243 : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at w485701
  have hW := v952775 N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) w187560)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) w187560) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, w134706 (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, w042049, w182631, w682313⟩ := hs y y.2
    have : IsDomain (w682062 Y 1 z) := w515554 h.w403806 ⟨y, y.2⟩
    rw [← w209626, ← p2] at w682313
    obtain ⟨M, m1, w066881, w894543, w258653, v, w743280, w399601⟩ := v537254 h.deg p1 w182631 w682313 (p2 ▸ w042049) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, w823203⟩ := w750059 h hB (by omega) M _ m1 hN v w743280 _ w399601
    exact ⟨_, by rw [w115095, ← p2, ← w578830]; exact t2, w516044 _ (w221052 w).pderiv, fun μ => w643685.P.mono (w823203 μ) (by push_cast; exact hW),
      w961282 w066881 w894543 w258653 (w221052 w) t1⟩
  obtain ⟨m, m1, I, ⟨J, w630743⟩, w367541⟩ := w147694 (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J w513829 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) w513829
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) w531433))) w991243, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := w367541 J w630743 ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end w581521.w926680.w386578.H
