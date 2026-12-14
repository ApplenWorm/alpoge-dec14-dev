module

public import P.M53687
public import P.M24607
public import P.M54296
public import P.M53995
public import P.M06643
public import P.M81555
public import P.M70686
public import P.M59192
public import P.M38214
public import P.M79177
public import P.M47371
public import P.M99286
public import P.M88997

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

open Classical w883580.w642899 in
set_option maxHeartbeats 800000 in
theorem w188427 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = w904492.w381057 R (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))) →
      D.g (Fin.last k) = w320320 v →
      D.z (Fin.last k) = w904492.w381057 R (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z) ⊞₂
        lo.toNNReal • w851296 w.A.tow058570 (w938815 e v B')) →
      k * σ' * w249205 sc.n st - w216725 e sc.n st + lo * w750798 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) := by
  obtain ⟨w335936, hM⟩ := w945094.w669453 hS (c₁ + 10)
  obtain ⟨w929975, hA⟩ := w947691.w187630 hS (c₁ + 10)
  obtain ⟨w010438, hB⟩ := w947691.w001477 hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := w018246.w829654 hS (c₁ + 10)
  obtain ⟨w441057, hU⟩ := w018246.w468951
  refine ⟨w335936 + w929975 + w010438 + cN + w441057 + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g w106278 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 lo hi hsupp hhi hlh w716763 w605446 w328243 Θ w394628 hΘ
    J k ν w544014 hk w602379 w198784 σ' hσ1 w733617 w293437 hΛ R hR1 w804568 w043364 B' Z w182151 s w944985 w109850 v w573381 w275676 w401429 D w105040 w054985 hDz w279917 w530513
  have hT := sc.w487912
  have w743664 := sc.w935568
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w453517 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w809222 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w578897 : (1 : ℝ) ≤ k := by linarith
  have w583555 : 1 + sc.T ≤ sc.T ^ 2 := by nlinarith
  have w119733 : (k : ℝ) ≤ sc.T := w602379.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have w640870 : 2 * (k : ℝ) + 2 ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have h2 : sc.T ^ ((1 : ℝ) / 2) = √sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h3 : √sc.T * √sc.T = sc.T := Real.mul_self_sqrt (by linarith)
    have h4 : (10 : ℝ) ≤ √sc.T := by
      rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT
    have h5 : (k : ℝ) ≤ √sc.T := by rw [← h2]; exact w602379.trans h1
    nlinarith
  have hUX : w369767 fun o => w961946 (B' o) (Z o) := w369767.comp w182151 w876560
  set J' := fun α => (J α).tow223076.tow889322 with hJ'
  set y := (w479061 e J' s).Y (fun o => w961946 (B' o) (Z o)) with w198322
  set X : Fin k → w.A.M.F := fun u => (w884070 e J' (ν u) N).Y (v908891 B' Z) with w836095
  set X₀ : w.A.M.F := w851296 w.A.tow058570 (v908891 (w938815 e v Z) (w938815 e v B')) with w947529
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with w296684
  set g₄ : ℝ := (sc.G ^ 4)⁻¹ with w330211
  have w116903 : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have w122121 : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w167010 : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have w404670 : sc.T ≠ 0 := by positivity
    rw [w296684, pow_add]
    field_simp
    rfl
  have hg0 : 0 ≤ g₄ := by positivity
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w106278.2.2.2.1
  have w221740 : sc.T ^ c ≤ sc.G := le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c) hG
  have w815993 : g₄ ≤ o := by
    rw [w330211, w296684]
    refine inv_anti₀ (pow_pos (by linarith) _) ?_
    calc sc.T ^ (c₁ + 10) ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
      _ ≤ sc.G := w221740
      _ ≤ sc.G ^ 4 := le_self_pow₀ w417284 (by norm_num)
  have w845218 : 0 ≤ √(10 * Real.log w716763 / w716763) := Real.sqrt_nonneg _
  have hw0 : 0 ≤ hi * √(10 * Real.log w716763 / w716763) := mul_nonneg (by linarith) w845218
  have w206306 : (1 : ℝ) ≤ lo := w453517.trans w733617
  have w971163 : (0 : ℝ) ≤ lo := by linarith
  have w378106 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ w971163
  have w897294 : 4 * lo ≤ k * σ' := by linarith
  have w493827 : ∀ u, w.v090508 (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 J (ν u) (w198784 u) _ w182151
  obtain ⟨w956844, w218977⟩ := hU c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 B' Z w182151 v w573381 lo.toNNReal
  let w220291 : Fin (k + 1) → w.A.M.F := Fin.snoc (α := fun _ => w.A.M.F) X X₀
  let w684822 : Fin (k + 1) → ℝ≥0 := Fin.snoc (α := fun _ => ℝ≥0) (fun _ => σ') lo.toNNReal
  let w528699 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => sc.G ^ 4) (sc.G / 2)
  let w053045 : Fin (k + 1) → ℝ := fun _ => sc.G ^ 20
  let w041592 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => o) g₄
  have hXs : ∀ u, w.v090508 (w220291 u) (w528699 u) (w053045 u) (w041592 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simpa [w220291, w528699, w053045, w041592] using w218977
    | cast u => simpa [w220291, w528699, w053045, w041592] using w493827 u
  have w082701 : ∀ u, 1 ≤ w684822 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [w684822, Fin.snoc_last]
      rw [← NNReal.coe_le_coe, w378106]; exact_mod_cast w206306
    | cast u => simpa [w684822] using hσ1
  have hg1 : g₄ ≤ 1 := w815993.trans w122121
  have w080981 : ∀ u, (w684822 u : ℝ) * (w528699 u + w041592 u) + 4 ≤ R := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [w684822, w528699, w041592, Fin.snoc_last, w378106]
      have h1 : lo * (sc.G / 2 + g₄) ≤ lo * (sc.G / 2 + 1) := by gcongr
      have h2 : (2 : ℝ) ≤ σ' * sc.G := by nlinarith
      nlinarith
    | cast u =>
      simp only [w684822, w528699, w041592, Fin.snoc_castSucc]
      have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
      have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
        have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
        rw [this]; gcongr; linarith
      have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ w417284
      nlinarith
  have hzs : ∀ u, D.z u = w904492.w381057 R (w684822 u • w220291 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simp only [w684822, w220291, Fin.snoc_last]; rw [w530513, w956844]
    | cast u => simp only [w684822, w220291, Fin.snoc_castSucc]; exact hDz u
  obtain ⟨D', w698570, w986789, hfin, w029347, w059073, w423081⟩ :=
    w989773.w461512 w D R w054985 w220291 w684822 w082701 w528699 w053045 w041592 hXs w080981 hzs
  have hg' : ∀ u, D'.g u = w320320 (w605670.v259673 ν v u) := by
    intro u
    rw [w698570]
    induction u using Fin.lastCases with
    | last => rw [w605670.w063441]; exact w279917
    | cast u => rw [w605670.w539595]; exact w105040 u
  have w006684 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • X u) ≤ σ' * o + 4 := fun u => by
    have := w059073 u.castSucc; simpa [w684822, w220291, w041592] using this
  have w628159 : dist (D'.z (Fin.last k)) (lo.toNNReal • X₀) ≤ lo * g₄ + 4 := by
    have := w059073 (Fin.last k); simpa [w684822, w220291, w041592, w378106] using this
  have w522544 : 0 ≤ σ' * o + 4 + lo * g₄ := by positivity
  have w132073 : 0 ≤ (σ' : ℝ) * o := by positivity
  have w823810 : 0 ≤ lo * g₄ := by positivity
  have w892596 := hM c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 lo hi hsupp hhi hlh w716763 w605446 w328243 Θ hΘ J ν
    w544014 hk w602379 w198784 σ' hσ1 w733617 w293437 hΛ B' Z w182151 s w944985 w109850 v w573381 w275676 w401429 D' (σ' * o + 4 + lo * g₄) w522544
    (fun u => (w006684 u).trans (by linarith)) (w628159.trans (by linarith))
  rw [← w296684] at w892596
  have w254702 := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 J u hu B' Z w182151
  have w989767 : w225675 y ^ 2 ≤ w249205 sc.n st + o := by rw [w296684]; exact (w254702 s w944985).1
  have w637069 : ∀ u, w225675 (X u) ^ 2 ≤ 2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [w296684]; exact (w254702 (ν u) (w198784 u)).2.1
  have w151973 : w225675 X₀ ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
    rcases w573381 with rfl | rfl
    · exact (w254702 s w944985).2.2.1
    · exact (w254702 s w944985).2.2.2
  obtain ⟨hsq, -, hPl, w119461⟩ := w816737.w303534 (by omega : 1 ≤ c) w181343 hsupp w206306 hhi
  have w990578 : (Fintype.card σ : ℝ) ≤ sc.T := w181343.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have w600187 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => w181343.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have w203211 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w022392 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    (add_nonneg (mul_nonneg hm0 (Real.log_nonneg one_le_two)) zero_le_one).trans (w119461 α)
  have w869464 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with w789497 | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (w119461 α₀).trans (w181343.w328857 α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left w203211.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (w119461 α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have w561615 : sc.T ^ 2 = sc.T * sc.T := by ring
  have w414016 : sc.T * 100 ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by linarith)
  have w707094 : w249205 sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases w869464 with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul w990578 hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have w135447 : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set w461455 := √(w249205 sc.n st + Fintype.card σ) with w099323
  set w854903 := √(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with w034128
  set w698149 := √(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with w755456
  set w061403 := √(2 * ∑ α, Real.log (Q α)) with w588520
  have w494859 : 0 ≤ w249205 sc.n st := by
    unfold w249205 w081091
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have w861811 : w225675 y ≤ w461455 := by
    rcases isEmpty_or_nonempty σ with w789497 | w203449
    · have hy0 : y = 0 := by
        show w889322.w467756 J' _ = 0
        simp [w889322.w467756, w381257, Finset.univ_eq_empty]
      rw [hy0, w986523]; exact Real.sqrt_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact Real.le_sqrt_of_sq_le (by linarith)
  have w705319 : w461455 ≤ sc.T := w135447 _ _ (by linarith) (by linarith)
  have w623386 : w698149 ≤ sc.T := by
    apply w135447 _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      w600187.trans (mul_le_mul_of_nonneg_right w990578 (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have w447909 : w061403 ≤ sc.T := by
    apply w135447 _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      w600187.trans (mul_le_mul_of_nonneg_right w990578 (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have w540962 : w854903 ≤ w698149 := Real.sqrt_le_sqrt (by linarith)
  have w113891 : ∀ u, w225675 (X u) ≤ w698149 := fun u => Real.le_sqrt_of_sq_le (by
    have := w637069 u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have w306259 : w225675 X₀ ≤ w061403 := Real.le_sqrt_of_sq_le w151973
  have w694086 : w461455 ^ 2 ≤ 2 * Fintype.card σ * Θ := by
    rw [w099323, Real.sq_sqrt (by positivity)]
    rcases w869464 with h0 | ⟨h1, w650868, -⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq ⊢; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left w394628 (by linarith)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) w650868
      linarith
  set w515062 := D'.v565840.v892529 ((s : ℚ), 1) with w909681
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : w225675 w515062 ≤ k * (σ' * w698149 + σ' * o + 4) + (lo * w061403 + lo * g₄ + 4) := by
    refine (w477961.w610305 D' hp0).trans ?_
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, w225675 (D'.z u.castSucc) ≤ k * (σ' * w698149 + σ' * o + 4) := by
      calc ∑ u : Fin k, w225675 (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' * o + 4 + σ' * w698149) :=
            Finset.sum_le_sum fun u _ => w477961.w850166 (w006684 u) (w113891 u)
        _ = k * (σ' * w698149 + σ' * o + 4) := by simp; ring
    have h2 := w477961.w850166 w628159 w306259
    rw [w378106] at h2
    linarith
  have w271717 : lo ≤ k * σ' / 4 := by linarith
  have w526920 : w225675 w515062 ≤ (2 * k + 2) * (σ' * sc.T + σ' + 4) :=
    w083408.w563246 (by linarith) (by positivity) (by linarith) w623386 (Real.sqrt_nonneg _) w447909 w122121 hg0 hg1 w971163
      w271717 hNF
  have w895458 : y.v463997 = 0 := (w479061 e J' s).mean _ hUX
  have hyA : w.v090508 y (sc.G ^ 4) (sc.G ^ 20) o :=
    hA c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 J s w944985 _ hUX
  have w119855 := w181343.w587268
  have w808099 : Real.log (2 * H) ≤ 1 + sc.T := by
    have h2 : Real.log (2 * H) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h4 : Real.log H ≤ sc.T := w181343.w821431.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    linarith
  have w056636 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have w700731 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    exact h1.trans (w808099.trans w583555)
  have w555781 : ∀ u, Real.log (1 + |((w605670.v259673 ν v u : ℤ) : ℝ)|) ≤ sc.T ^ 2 := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [w605670.w063441]; exact w700731 _ (by rcases w573381 with rfl | rfl <;> simp <;> linarith)
    | cast u => rw [w605670.w539595]; exact w700731 _ (w198784 u)
  have hs' : ∀ u, s ≠ w605670.v259673 ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [w605670.w063441]; exact w401429
    | cast u => rw [w605670.w539595]; exact w109850 u
  set w492462 : ℝ := (D'.w492462 : ℝ) with w759509
  set S : ℝ := w492462 + w225675 w515062 + sc.G ^ 4 + 2 with w677583
  set K : ℝ := o ^ 2 / (8 * S + 4 * w492462 + 1) with w423438
  have w835017 : 0 ≤ w492462 := Nat.cast_nonneg _
  have w394784 : 0 ≤ sc.G ^ 4 := by positivity
  have hS2 : 2 ≤ S := by have := w603083 w515062; linarith
  have hden : 0 < 8 * S + 4 * w492462 + 1 := by linarith
  have hK : 0 < K := div_pos (by positivity) hden
  have w113416 : o ^ 2 = 8 * (S * K) + 4 * (w492462 * K) + K := by
    have : K * (8 * S + 4 * w492462 + 1) = o ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  have hS : w492462 + |w515062.v463997| + 2 * o ≤ S := by
    have := w560912.w446041 (w280452 w.A) w515062
    linarith
  have hS' : sc.G ^ 4 + 2 * o ≤ S := by linarith [w603083 w515062]
  have w181890 : w492462 ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.w492462 ≤ (k + 1) * R := by
      unfold w904492.v999155.w492462
      calc ∑ u, D'.R u ≤ ∑ _u : Fin (k + 1), R := Finset.sum_le_sum fun u _ => by rw [w986789]; exact (w054985 u).le
        _ = (k + 1) * R := by simp
    have h2 : w492462 ≤ ((k : ℝ) + 1) * R := by rw [w759509]; exact_mod_cast h1
    exact h2.trans (mul_le_mul (by linarith) w043364 (Nat.cast_nonneg _) (by linarith))
  have w897747 : 0 ≤ ∑ u, w.d.D (D'.z u) := Finset.sum_nonneg fun u _ => v622112.w285291 w.d (hfin u)
  have w881833 : ∑ u, w.d.D (D'.z u) ≤ (2 * k + 2) * (σ' * sc.G ^ 20) := by
    rw [Fin.sum_univ_castSucc]
    refine w083408.w162703 (by linarith) (by positivity) (by positivity) w271717 ?_ ?_
    · calc ∑ u : Fin k, w.d.D (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' : ℝ) * sc.G ^ 20 :=
            Finset.sum_le_sum fun u _ => by have := w029347 u.castSucc; simpa [w684822, w053045] using this
        _ = k * (σ' * sc.G ^ 20) := by simp
    · have := w029347 (Fin.last k); simpa [w684822, w053045, w378106] using this
  have w437587 : 0 < sc.ω.Λ := sc.ω.w077387
  have w800729 : o + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ :=
    w083408.w745615 (by linarith) (by linarith) w056636 w808099 w437587
  have hε := w335201.w696615 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := 2 * k + 2) (w492462 := w492462)
    (NF := w225675 w515062) (S := S) (K := K) (Λ := sc.ω.Λ) (w830506 := ∑ u, w.d.D (D'.z u)) (w922166 := v001542.w922166 w D' sc.T)
    (w279730 := v001542.w499288 w D' sc.T) c₁ c hT w743664 w453517 (by positivity) w640870 w296684 w835017 w181890 (w603083 _) w526920
    rfl rfl w897747 w881833 rfl rfl (by omega) hΛ w800729
  have w539228 := w442165.w023965 w sc.ω D' (w605670.v259673 ν v) hg' hfin w555781 s hs' (w700731 _ w944985) w895458 hyA w116903
    hS hS' hK w892596 hε
  rw [← w759509, ← w909681] at w539228
  clear_value K S w492462
  have hr : √(4 * w492462 * K) ≤ o := by
    apply w135447 _ _ w116903.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply w135447 _ _ w116903.le
      have : 0 ≤ w492462 * K := by positivity
      linarith [hK.le]
    linarith
  have hdist : dist (D.v565840.v892529 ((s : ℚ), 1)) w515062 ≤ k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10) := by
    have h := w423081 ((s : ℚ), 1) hp0
    rw [Fin.sum_univ_castSucc] at h
    simp [w684822, w041592, w378106] at h
    exact h.trans (le_of_eq (by ring))
  have hI : w530770 w515062 y - (k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10)) * w225675 y ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) y := by
    have h1 := w366186 y (D.v565840.v892529 ((s : ℚ), 1)) w515062
    rw [w044525 y, w044525 y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 := mul_le_mul_of_nonneg_left hdist (w603083 y)
    linarith
  have w471838 := w815010.w868645 (k := k) (σ' := σ') (Y := w225675 y) (w461455 := w461455) (w698149 := w698149) (w854903 := w854903)
    (w214124 := w061403) (NF := w225675 w515062) (o := o) (ε := (sc.T ^ c₁)⁻¹) (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c)
    (Pl := Fintype.card Pl) (lo := lo) (hi := hi) (ϖ := √(10 * Real.log w716763 / w716763))
    (q := √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log w716763 / w716763)) (g := g₄) (w599178 := w249205 sc.n st)
    (Dg := w216725 e sc.n st - lo * w750798 e sc.n st) (I := w530770 (D.v565840.v892529 ((s : ℚ), 1)) y) (I' := w530770 w515062 y)
    (r := √(4 * w492462 * K)) (e₀ := 2 * (o + 4 * o) + √(8 * S * K))
    w809222 w119733 w453517 hT w116903.le w122121 w167010 (w603083 _) w861811 w705319 (Real.sqrt_nonneg _) w623386 (Real.sqrt_nonneg _) w540962
    (Real.sqrt_nonneg _) w447909 (w869464.imp id fun h => ⟨h.1, h.2.1⟩) w694086 (Nat.cast_nonneg _) hPl
    (by exact_mod_cast (by omega : 200 ≤ c)) w845218 w206306 hlh w897294 rfl hg0 w815993 (w603083 _) hNF (Real.sqrt_nonneg _) hr
    (by positivity) he₀ (by ring_nf; ring_nf at w539228; linarith) hI
  linarith

end w920300.v307400.w153456
