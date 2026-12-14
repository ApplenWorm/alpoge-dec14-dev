import P.M11366
import P.M21689
import P.M95235
import P.M77658
import P.M72914
import P.M97662
import P.M21696

noncomputable section
namespace w439130.w660845.w517469
open NumberField Polynomial w357961 IsDedekindDomain
open D (w672347)
open v896959 (w168457)
open w906888 (w697787 w370835 w509073 w602543 w936728 w648586 w904142)

theorem w695848 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : 30 * a * N ^ 2 * 1 ≤ w117922 a N := by
  unfold w117922
  rw [mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow two_ne_zero a))
    (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem w109942 {F : Type} [Field F] [NumberField F] (t : F) {j : ℕ} (hj : j ≤ Module.finrank ℚ F) :
    w351061.ht t ≤ w351061.ht (t + j) + w697787 F := by
  have h₁ := w361477.w080101 (t + j) (-(j : F))
  have h₂ : w351061.ht (-(j : F)) = w351061.ht (j : F) := by unfold w351061.ht; rw [Height.logHeight₁_neg]
  have h₃ : Real.log j ≤ Real.log (Module.finrank ℚ F) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj)
  rw [add_neg_cancel_right, h₂] at h₁
  unfold w697787
  linarith [w361477.w229109 (F := F) j, w904142 F]

theorem w196672 (hE : w703221) {a N l Q : ℕ} {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hC : ∀ J, T ≤ J → w509073 F (Fin 5) (Fin 2) 2 1 (w117922 a N) Q J)
    (ha : 1 ≤ a) (hN : 2 ≤ N) {w452882 : (𝓞 F)[X][X]} {x y w u1 w780697 m0 M : 𝓞 F}
    {B Λ h μ : ℝ} (hB : 100 ≤ B) (w453616 : 1 ≤ Λ) (n₃ : 8 * B ^ 2 * Λ ≤ h) (n₄ : Q * (2 * Λ) ≤ h) (w400296 : T ≤ h)
    (w482950 : (w169090 a N : ℝ) + 1 ≤ B ^ 2) (w421561 : B ≤ (w117922 a N : ℝ)) (w522160 : 20 * μ ≤ B) (w373281 : (a : ℝ) ≤ μ)
    (w986635 : w168457 x ≤ h + Λ) (w419095 : w168457 y ≤ a * (h + 3 * Λ))
    (w169351 : 2 * N * w168457 w ≤ h + Λ) (w421852 : w168457 u1 ≤ h + Λ) (w942989 : w168457 w780697 ≤ h + Λ)
    (w049010 : h - 1 ≤ w370835 x)
    (hρ : ∀ q, (w687699 a N w452882 m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧ (∀ m, w168457 ((w687699 a N w452882 m0 q).coeff m) ≤ 2 * Λ) ∧
      MvPolynomial.eval ![x, y, w, u1, w780697] (w687699 a N w452882 m0 q) = 0)
    (hx0 : x ≠ 0) (w646646 : M ≠ 0) (sM : w168457 M ≤ h + B * (h + Λ))
    (hp : ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w080701.w702044 p)), IsUnit (σ M) → N < p →
      w767388 a N l p (w452882.map (mapRingHom σ)) (σ m0) fun i => σ (![x, y, w, u1, w780697] i)) : False := by
  obtain ⟨k₁, -, -, -, -, w020633, w465851, -⟩ := w186925 ha hN le_rfl
  have k₄ := w695848 ha hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have w800540 : 8 * Λ ≤ h := by
    have : Λ ≤ B ^ 2 * Λ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have h0 : 0 < h := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have w491374 : h ≤ μ * h := le_mul_of_one_le_left h0.le hμ1
  have w513829 : 0 < 10 * μ * h := by positivity
  have w366418 : h ≤ 10 * μ * h := by linarith
  have w592248 := w747688 w453616 n₃ (Nat.cast_nonneg (w169090 a N)) w482950 le_rfl hμ1 (w522160.trans w421561)
    ((one_mul _).trans_le w049010)
  rw [one_mul] at w592248
  set τ := (h + 3 * Λ) / (10 * μ * h) with hτ
  have w551961 : 0 ≤ τ := by positivity
  have w845335 : τ * (10 * μ * h) = h + 3 * Λ := div_mul_cancel₀ _ w513829.ne'
  have w423415 : τ * μ ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right ?_ h0
    have : τ * μ * h = (h + 3 * Λ) / 10 := by rw [← w845335]; ring
    linarith
  have hsize : ∀ (c v : ℝ), c ≤ μ → v ≤ c * (h + 3 * Λ) → v ≤ τ * c * (10 * μ * h) ∧ τ * c ≤ 1 / 4 :=
    fun c v hc hvc => ⟨by rw [mul_right_comm, w845335, mul_comm]; exact hvc,
      (mul_le_mul_of_nonneg_left hc w551961).trans w423415⟩
  have hMk : w168457 M ≤ (w117922 a N : ℝ) * (10 * μ * h) := by
    have b₁ : B * (h + Λ) ≤ B * (2 * h) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b₂ : h ≤ B * h := le_mul_of_one_le_left h0.le (by linarith)
    have b₃ : B * (10 * h) ≤ (w117922 a N : ℝ) * (10 * μ * h) :=
      mul_le_mul w421561 (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨p, hpp, σ, w729626, hkp, w307406⟩ := hC (10 * μ * h) (w400296.trans w366418) ![x, y, w, u1, w780697] (w687699 a N w452882 m0) (fun _ => 0)
    (fun _ => w169090 a N + 1) (fun i => τ * wt a N i) (fun _ => w169090 a N * τ) M
    (fun i => by
      fin_cases i
      · exact hsize 1 (w168457 x) hμ1 (by linarith)
      · exact hsize a (w168457 y) w373281 w419095
      · refine hsize (1 / (2 * N)) (w168457 w) (le_trans (by rw [div_le_one (by linarith)]; linarith) hμ1) ?_
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith
      · exact hsize 1 (w168457 u1) hμ1 (by linarith)
      · exact hsize 1 (w168457 w780697) hμ1 (by linarith))
    (fun q => ⟨⟨(hρ q).1.trans (w020633.trans k₄), fun m => le_trans (mul_le_mul_of_nonneg_left
      ((hρ q).2.1 m) hQ) (n₄.trans w366418)⟩, (hρ q).2.2⟩)
    (fun _ _ => ⟨k₁, hx0, by positivity,
      by rw [Nat.cast_add_one]; exact w592248⟩) w646646 ((w936728 M).trans hMk)
  obtain ⟨P, h₁, h₂, h₃, w713276⟩ := hE a N l p hkp _ _ _ (hp p σ w729626 (lt_of_le_of_lt (w465851.trans k₄) hkp))
  simp only [w080230 a N _ _ σ w452882 m0] at h₃
  exact w713276 (w307406 P (w648586 h₁ (mul_comm τ (w169090 a N : ℝ) ▸ D.w792403 w551961 h₂) h₃))

theorem w029065 (hM : v827334) (hE : w703221) : v406768 := by
  intro a N l Q F _ _ G S s t T hJ₀ hC hD hirr hst w573381
  obtain ⟨Y, hY⟩ : ∃ Y, Y = v605318 G + Real.log (l + 1) + w697787 F + w043293 S := ⟨_, rfl⟩
  rw [← hY]
  by_contra hlt
  rw [not_le] at hlt
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨-, hB0, w536209, w109975, w259668, hBN, w482950, -, w522160⟩ := w028157 ha hN le_rfl
  have w421561 : v929462 a N 1 ≤ (w117922 a N : ℝ) := by unfold v929462; exact_mod_cast w695848 ha hN
  simp only [Nat.cast_one, mul_one] at w536209 w259668
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have w373281 : (a : ℝ) ≤ ((max a 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left a 1
  have y₁ : 0 ≤ v605318 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have y₂ : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have y₃ := w602543 (F := F)
  have y₄ : 0 ≤ w043293 S :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨w452882, j, s', w800729, w793388, w782875, w700477, w167635, hj, hφ⟩ := hM a N l F G s t hD hirr hst
  obtain ⟨x, w, u1, w780697, m0, hx, hx0, hw0, hm0, w358853, w986635, w169351, w421852, w942989, w942729, w049010⟩ :=
    w659856 (2 * N) F S (t + j) Y (by omega) hφ
      (fun v w651042 => (Valuation.map_add _ _ _).trans (max_le (w573381 v w651042) (by
        simpa using v.valuation_le_one (K := F) (j : 𝓞 F)))) (by linarith)
  have hsub := w109942 t hj
  have w432456 := fun Λ h₁ h₂ => w287862 w183463 w628744 ha hN w800729 (Λ := Λ) h₁ h₂ w793388.ne (t := t + j)
  have w472461 := fun Λ L h₁ => w253325 a N F w452882 s' (t + j) x w u1 w780697 m0 Λ L ha hN w800729 h₁ w167635 hx w358853
  have w926297 := fun z Λ L => w723531 a N 0 F w452882 m0 z Λ L w800729 w793388 w782875
  generalize w351061.ht (t + j) = h at w986635 w169351 w421852 w942989 w049010 hsub w432456
  generalize ((max a 1 : ℕ) : ℝ) = μ at w522160 w373281
  generalize v929462 a N 1 = B at hlt hB0 w536209 w109975 w259668 hBN w482950 w421561 w522160 w700477 w926297 w472461 w432456
  have hB : 100 ≤ B := by linarith
  have w722820 : 1 ≤ Y := by linarith
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hh : B ^ 17 * (Q + 1) * Y + T ≤ h := by
    have a₂ : Y ≤ B ^ 17 * (Q + 1) * Y :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
    have a₃ : 100 * (B ^ 17 * (Q + 1) * Y) ≤ B ^ 18 * (Q + 1) * Y := by
      rw [show B ^ 18 * (Q + 1) * Y = B * (B ^ 17 * (Q + 1) * Y) by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  obtain ⟨n₁, n₂, n₃, n₄, w337845, w294147⟩ := w867024 hB w722820 hQ (show B ^ 17 * (Q + 1) * Y ≤ h by linarith)
  have w400296 : T ≤ h := le_trans (le_add_of_nonneg_left (by positivity)) hh
  have w605702 : 10 * ((2 * N : ℕ) : ℝ) * Y ≤ B ^ 3 * Y :=
    (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ three_ne_zero hB0 w536209) (by linarith)).trans n₁
  have hbd' : w488775 w452882 (B ^ 3 * Y) := fun i j =>
    (w700477 i j).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have w476991 : Y ≤ B ^ 3 * Y := (le_mul_of_one_le_left (by linarith) (by linarith)).trans n₁
  generalize B ^ 3 * Y = Λ at n₁ n₂ n₃ n₄ w337845 w294147 w605702 hbd' w476991
  have w453616 : 1 ≤ Λ := by linarith
  have hdisc : (w225675 (up w452882) (derivative (up w452882))).eval (t + j) ≠ 0 := fun h' => by
    have b₁ := w432456 Λ hbd' (by linarith) h'
    have b₂ := mul_le_mul_of_nonneg_right w109975 (show 0 ≤ 1 + B ^ 4 * (1 + 2 * Λ) by positivity)
    linarith
  push_cast at w169351
  have w634274 : w168457 x ≤ h + Λ := by linarith
  have w258857 : 2 * N * w168457 w ≤ h + Λ := by push_cast at w605702; linarith
  obtain ⟨y, w419095, hρ⟩ := w472461 Λ (h + Λ) hbd' w634274 w258857 (by linarith)
  have hquot : (x : F) / (w : F) ^ (2 * N) = t + j := by
    rw [hx, mul_div_cancel_right₀ _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 hw0))]
  obtain ⟨M, w646646, sM, hp⟩ := w926297 ![x, y, w, u1, w780697] Λ (h + Λ) hbd' (by simp; linarith) (by linarith) w634274 w258857 hx0 hw0 hm0
    (by change eval ((x : F) / (w : F) ^ (2 * N)) _ ≠ 0; rw [hquot]; exact hdisc) fun q => (hρ q).2.2
  have hya : 2 * Λ ≤ a * (2 * Λ) := le_mul_of_one_le_left (by linarith) ha'
  exact w196672 hE hC ha hN hB w453616 n₃ n₄ w400296 w482950 w421561 w522160 w373281 w634274 (by linarith) w258857
    (by linarith) (by linarith) w049010
    (fun q => ⟨(hρ q).1, fun m => ((hρ q).2.1 m).trans (by linarith), (hρ q).2.2⟩) hx0 w646646 (by linarith) hp

end w439130.w660845.w517469
