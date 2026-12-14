module

public import P.M09698
public import P.M30320
public import P.M29802
public import P.M47619
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w482768

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w273863 {T h : ℝ} (hT : 1 ≤ T) (hh : Real.sqrt h ≤ T) :
    (T ^ 3)⁻¹ + Real.sqrt (2 * (T ^ 3)⁻¹ + 2 * (T ^ 3)⁻¹ * Real.sqrt h) ≤ 3 / T := by
  have w404670 : 0 < T := by linarith
  set t : ℝ := (T ^ 3)⁻¹ with ht
  have w846707 : 0 ≤ t := by positivity
  have htT : t * T = (T ^ 2)⁻¹ := by
    rw [ht, show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ w404670.ne', mul_one]
  have h1 : t * Real.sqrt h ≤ t * T := mul_le_mul_of_nonneg_left hh w846707
  have h2 : t * 1 ≤ t * T := mul_le_mul_of_nonneg_left hT w846707
  have h4 : (2 / T) ^ 2 = 4 * (t * T) := by rw [htT]; ring
  have hsq : 2 * t + 2 * t * Real.sqrt h ≤ (2 / T) ^ 2 := by rw [h4]; nlinarith
  have hs : Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 2 / T :=
    calc Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ Real.sqrt ((2 / T) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 / T := Real.sqrt_sq (by positivity)
  have w669565 : t ≤ 1 / T := by
    rw [ht, one_div]
    have h3 : T ≤ T ^ 3 :=
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT) w404670.le
        _ = T ^ 3 := by ring
    exact inv_anti₀ w404670 h3
  calc t + Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 1 / T + 2 / T := add_le_add w669565 hs
    _ = 3 / T := by ring

theorem w218451 (sc : w816080) (hT : (100 : ℝ) ≤ sc.T) : 6 / sc.T ≤ w648824.v670591 sc 4 := by
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  show 6 / sc.T ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 4))
  rw [show ((1 / 3 : ℝ) ^ 4) = 1 / 81 by norm_num]
  have w715732 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have w754179 : (10 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← w715732]
    exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h80 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (80 / 81 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hsplit : sc.T ^ (80 / 81 : ℝ) = sc.T * sc.T ^ (-(1 / 81 : ℝ)) := by
    rw [show (80 / 81 : ℝ) = 1 + -(1 / 81) by norm_num, Real.rpow_add w404670, Real.rpow_one]
  rw [div_le_iff₀ w404670, mul_comm, ← hsplit]
  linarith

theorem w856903 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {T : ℝ}
    (hQ : ∀ i, Real.log (Q i) ≤ T) {B : w131897 → w231710 (κ := κ) Q} (hB : Loc B) :
    H B ≤ (κ * (m + 1) : ℝ) * T := by
  classical
  refine (w883580.w340130 hB).trans ?_
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
  calc ∑ α : w536022 κ m, Real.log (Q α.2) ≤ ∑ _α : w536022 κ m, T := Finset.sum_le_sum fun α _ => hQ α.2
    _ = (κ * (m + 1) : ℝ) * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

theorem w493673 {w : w883580.w178017} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : w536022 κ m, w889322 w (ZMod (Q α.2))) (B : w131897 → w231710 (κ := κ) Q)
    (X : w131897 → w799124 𝓔 N) (h : w369767 (v908891 B X)) :
    (w518276 (N := N) 𝓔 J).Y X =
      w831599 X ((w889322.v361912 J).Y (fun o => w345773 1 (B o) (X o)) ⊞₂ w851296 w.A.tow058570 B) := by
  refine (w889322.w636330 (v477383.w062687 (1 : ℝ≥0) Prod.fst (v477383.v663963 (fun p : w231710 (κ := κ) Q × w799124 𝓔 N =>
    w345773 1 p.1 p.2) w889345 (w889322.v361912 J))) B X h).trans ?_
  show w831599 X ((v477383.v663963 (fun p : w231710 (κ := κ) Q × w799124 𝓔 N => w345773 1 p.1 p.2) w889345
    (w889322.v361912 J)).Y (v908891 B X) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (v908891 B X o).1)) = _
  rw [one_smul]
  rfl

theorem w082712 {w : w883580.w178017} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)}
    {Q Q₂ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q₂ i)]
    (P : w889322 w (w231710 (κ := κ) Q)) (P₂ : w889322 w (w231710 (κ := κ) Q₂)) {B : w131897 → w231710 (κ := κ) Q} {X : w131897 → w799124 𝓔 N}
    {V : w131897 → w231710 (κ := κ) Q₂} (hBX : w369767 (v908891 B X)) (w406998 : w369767 V) (hV : Indep V (v908891 B X)) {t : ℝ}
    (hd : ∀ D : w131897 → w231710 (κ := κ) Q₂, w369767 (fun o => (B o, X o, D o)) →
      dist (P.Y (fun o => w345773 1 (B o) (X o)) ⊞₂ w851296 w.A.tow058570 D)
        (P₂.Y (fun o => w345773 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          w851296 w.A.tow058570 D) ≤ t)
    (hip : w530770 (P.Y (fun o => w345773 1 (B o) (X o))) (w851296 w.A.tow058570 B) ≤ t) :
    dist (w831599 X (P.Y (fun o => w345773 1 (B o) (X o)) ⊞₂ w851296 w.A.tow058570 B))
      (w831599 X (P₂.Y (fun o => w345773 1 (V o) (X o)) ⊞₂ w851296 w.A.tow058570 V)) ≤
      t + Real.sqrt (2 * t + 2 * t * Real.sqrt (H B)) := by
  classical
  have hX : w369767 X := w063112.w949131 hBX
  have w693917 : Indep V X := hV.mono (w063112.w656511 V) (w063112.w240671 B X)
  have w871240 : w369767 (v908891 V X) := w250976.2 ⟨w406998, hX, w693917⟩
  obtain ⟨ι, hι⟩ : ∃ ι : w231710 (κ := κ) Q → w231710 (κ := κ) Q₂,
      ι = fun (b : w231710 (κ := κ) Q) (α : w536022 κ m) => (((b α).val : ℕ) : ZMod (Q₂ α.2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : w131897 → w231710 (κ := κ) Q₂, D = fun o => V o - ι (B o) := ⟨_, rfl⟩
  have w149565 : (fun o => D o + ι (B o)) = V := by
    funext o
    rw [hD]
    exact sub_add_cancel _ _
  have hU : w369767 fun o => (B o, X o, D o) := by
    let e : w231710 (κ := κ) Q₂ × (w231710 (κ := κ) Q × w799124 𝓔 N) ≃ w231710 (κ := κ) Q × w799124 𝓔 N × w231710 (κ := κ) Q₂ :=
      { toFun := fun p => (p.2.1, p.2.2, p.1 - ι p.2.1)
        invFun := fun p => (p.2.2 + ι p.1, (p.1, p.2.1))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := w369767.comp (w250976.2 ⟨w406998, hBX, hV⟩) (w080701.w546029 e)
    rw [hD]
    exact h
  have hres : (fun o => w345773 (𝓔 := 𝓔) (N := N) 1
      (fun α : w536022 κ m => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) = fun o => w345773 1 (V o) (X o) := by
    funext o
    congr 1
    funext α
    rw [hD, hι]
    simp
  have hd' := hd D hU
  rw [hres] at hd'
  have hs := v476208.w037057 w.A hU ι
    (a := (v477383.v663963 (fun p : w231710 (κ := κ) Q × w799124 𝓔 N => w345773 1 p.1 p.2) w889345 P).Y (v908891 B X))
    (a₂ := (v477383.v663963 (fun p : w231710 (κ := κ) Q₂ × w799124 𝓔 N => w345773 1 p.1 p.2) w889345 P₂).Y (v908891 V X))
    ((v477383.v663963 _ w889345 P).mean _ hBX) ((v477383.v663963 _ w889345 P).fix _ hBX)
    ((v477383.v663963 _ w889345 P₂).mean _ w871240)
    (by rw [w149565]; exact (v477383.v663963 _ w889345 P₂).fix _ w871240) hd' hip
  rw [w149565] at hs
  exact hs.2.1

theorem w210588 (hH : w416668) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, w223642 * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J' : ∀ α : w536022 κ m, w.w514595 sc (Q' α.2) (w437361 g i₀ kl w202795 α),
      v477383.w623087 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)
        (w518276 (N := N) 𝓔 fun α => (J' α).tow223076.tow889322) (w648824.v670591 sc 4) := by
  classical
  obtain ⟨C₁, c₁, w641820⟩ := w661659.w950929 hH 3
  obtain ⟨C₂, c₂, w285982⟩ := w661659.w181075 hH 3
  refine ⟨max C₁ C₂, max (max c₁ c₂) 3, ?_⟩
  intro C c hC hc w sc g w556666 ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 Q _ hQ w869645 J Q' _ hQ' w895695 J' X
    hX
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC₂ : C₂ ≤ C := le_trans (le_max_right _ _) hC
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w327218 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have w134156 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.w241964
  have w599502 : (κ : ℝ) * (m + 1) ≤ sc.T := by
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.w340158).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.w823281
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have w014067 : ∀ {Q₀ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q₀ i)],
      (∀ i, Real.log (Q₀ i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) → ∀ B₀ : w131897 → w231710 (κ := κ) Q₀, Loc B₀ →
      Real.sqrt (H B₀) ≤ sc.T := by
    intro Q₀ _ w686030 B₀ hB₀
    have h := w856903 Q₀ (fun i => (w686030 i).trans w327218) hB₀
    have h2 : H B₀ ≤ sc.T ^ 2 := h.trans (by nlinarith)
    calc Real.sqrt (H B₀) ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt h2
      _ = sc.T := Real.sqrt_sq (by linarith)
  obtain ⟨Q₂, hQ₂, K, hK⟩ := w285982 C c hC₂ hc₂ w sc g w556666 ε Θ r κ m N ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416
    (fun i => max (Q i) (Q' i)) (fun i => by
      show Real.log ((max (Q i) (Q' i) : ℕ) : ℝ) ≤ _
      rcases le_total (Q i) (Q' i) with h | h
      · rw [max_eq_right h]; exact w895695 i
      · rw [max_eq_left h]; exact w869645 i)
  obtain ⟨B, w955620, hBX⟩ := w264918 (w231710 (κ := κ) Q) hX.1
  have w698812 : w369767 (v908891 B X) := w250976.2 ⟨w955620, hX, hBX⟩
  obtain ⟨B', w213914, w901678⟩ := w264918 (w231710 (κ := κ) Q') w698812.1
  have w067524 : w369767 (v908891 B' (v908891 B X)) := w250976.2 ⟨w213914, w698812, w901678⟩
  obtain ⟨V, w406998, w021286⟩ := w264918 (w231710 (κ := κ) Q₂) w067524.1
  have hB'X : Indep B' X := w901678.mono (w063112.w656511 B') (w063112.w240671 B X)
  have w355788 : w369767 (v908891 B' X) := w250976.2 ⟨w213914, hX, hB'X⟩
  have w254887 : Indep V (v908891 B X) :=
    w021286.mono (w063112.w656511 V) (w063112.w240671 B' (v908891 B X))
  have w772989 : Indep V (v908891 B' X) := w021286.mono (w063112.w656511 V) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2⟩)
  have hs₁ := w082712 (w889322.v361912 fun α => (J α).tow223076.tow889322) (w889322.v361912 K) w698812 w406998 w254887
    (hK Q hQ (fun i => le_max_left _ _) J B X)
    (w641820 C c hC₁ hc₁ w sc g w556666 ε Θ r κ m N ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 Q hQ w869645 J B X w698812)
  have hs₂ := w082712 (w889322.v361912 fun α => (J' α).tow223076.tow889322) (w889322.v361912 K) w355788 w406998 w772989
    (hK Q' hQ' (fun i => le_max_right _ _) J' B' X)
    (w641820 C c hC₁ hc₁ w sc g w556666 ε Θ r κ m N ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 Q' hQ' w895695 J' B' X w355788)
  rw [w493673 𝓔 _ B X w698812, w493673 𝓔 _ B' X w355788]
  refine (dist_triangle_right _ _ (w831599 X ((w889322.v361912 K).Y (fun o => w345773 1 (V o) (X o)) ⊞₂
    w851296 w.A.tow058570 V))).trans ?_
  calc _ ≤ 3 / sc.T + 3 / sc.T :=
        add_le_add (hs₁.trans (w273863 w857782 (w014067 w869645 B w955620.1))) (hs₂.trans (w273863 w857782 (w014067 w895695 B' w213914.1)))
    _ = 6 / sc.T := by ring
    _ ≤ w648824.v670591 sc 4 := w218451 sc sc.w487912

end w920300.Filter.w482768
