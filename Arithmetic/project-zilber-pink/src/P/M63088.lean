module
public import P.M41321
public import P.M91243
public import P.M02033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w275817
theorem w029431 {B u : ℝ} (hB : 2 ≤ B) (hu : 1 ≤ u) {a b e : ℕ} (ha : a < e) (hb : b < e) :
    u * B ^ a + B ^ b ≤ u * B ^ e := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ a ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : B ^ b ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have he : B ^ e = B ^ (e - 1) * B := by rw [← pow_succ]; congr 1; omega
  have h0 : 0 ≤ B ^ (e - 1) := by positivity
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u), mul_nonneg (sub_nonneg.2 hu) h0,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ u) h0) (by linarith : (0 : ℝ) ≤ B - 2)]

theorem v764192 {Y β T Γ q : ℝ} {n e cF k m : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T) (w782111 : 0 ≤ Γ)
    (hΓ : Γ ≤ (β * T) ^ 4) (hk : 4 * k + 30 * cF < e) (hm : 4 * m < e) (hq : Y ^ n * (β * T) ^ e ≤ q) :
    Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k + Γ ^ m ≤ q := by
  have hB : 2 ≤ β * T := by nlinarith
  have hB0 : 0 ≤ β * T := by linarith
  have hu : 1 ≤ Y ^ n := one_le_pow₀ hY
  have w814361 : 0 ≤ β * T ^ 30 := mul_nonneg (by linarith) (by positivity)
  have w813904 : β * T ^ 30 ≤ (β * T) ^ 30 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
  have hF : (β * T ^ 30) ^ cF ≤ (β * T) ^ (30 * cF) := by
    rw [pow_mul]; exact pow_le_pow_left₀ w814361 w813904 cF
  have w781497 : ∀ i : ℕ, Γ ^ i ≤ (β * T) ^ (4 * i) := fun i => by
    rw [pow_mul]; exact pow_le_pow_left₀ w782111 hΓ i
  have h1 : Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k ≤ Y ^ n * (β * T) ^ (30 * cF + 4 * k) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by linarith)) (w781497 k) (pow_nonneg w782111 _)
      (mul_nonneg (by linarith) (pow_nonneg hB0 _))
  have h3 := w029431 hB hu (a := 30 * cF + 4 * k) (b := 4 * m) (e := e) (by omega) hm
  linarith [w781497 m]
theorem w771094 {w : w178017 L} {c₂ cF : ℕ} {sc₂ : w816080} {g : w566519} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c₂ cF sc₂ (w477810 g T) T σ p κ) (hβ : 1 ≤ g.β)
    (w349732 : K.Γ = w263051 (w147085 p) (w685664 g T)) :
    2 ≤ w147085 p ∧ 1 < w685664 g T ∧ 100 ≤ T ∧ (w263051 (w147085 p) (w685664 g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ w263051 (w147085 p) (w685664 g T) := by
  have hT : 100 ≤ T := K.w509209
  have hB : 100 ≤ g.β * T := by nlinarith
  have hle : (K.Γ : ℝ) ≤ (g.β * T) ^ 4 := K.w335662
  have w112245 : (g.β * T) ^ 3 ≤ (K.Γ : ℝ) := K.w950682
  rw [w349732] at hle w112245
  have w789047 : g.β * T ≤ (g.β * T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : 1 < w685664 g T := by unfold w685664; linarith
  have w688451 : (2 : ℝ) ≤ (w263051 (w147085 p) (w685664 g T) : ℝ) := by linarith
  have w129781 : 2 ≤ w263051 (w147085 p) (w685664 g T) := by exact_mod_cast w688451
  obtain ⟨k, hk⟩ := K.w329261
  rw [w349732] at hk
  have hP2 : 2 ≤ w147085 p := by
    by_contra h
    have h1 := Nat.pow_le_pow_left (show w147085 p ≤ 1 by omega) k
    rw [one_pow, ← hk] at h1
    omega
  exact ⟨hP2, hx, hT, hle, by omega⟩
theorem w669033 {κ : Type} {Ps : Finset (v921748 L)} (g : w566519) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    w115894 (Ps := Ps) g T n q (w663863 p j α) = w459440 (w147085 p.1) (w685664 g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [w663863, if_neg h0, w115894, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

theorem w041671 {κ : Type} {Ps : Finset (v921748 L)} (g : w566519) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) : w115894 (Ps := Ps) g T n q (w663863 p 0 α) = q α := by
  simp only [w663863, ↓reduceIte, w115894, Sum.elim_inl]

theorem w288917 {κ : Type} {Ps : Finset (v921748 L)} (g : w566519) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n : ℕ)
    (iA w563421 : κ → ℕ) (S : κ → v088177 g) (p : Ps) (α : κ) {j : ℕ} (h2 : j ≤ 2 * n + 1) (τ' : L ≃ₐ[ℚ] L) :
    w652656 (Ps := Ps) g σ n iA w563421 S (w663863 p j α, τ') =
      (w078492 g σ n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p.1)) (S α) j τ').w321324 := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [w663863, ↓reduceIte, w652656]
    rw [w820735]
  · simp only [w663863, if_neg (show j ≠ 0 by omega), w652656, if_neg hσ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

def w839506 (g : w566519) (T : ℝ) (A : v088177 g) : v088177 (w477810 g T) where
  φ := A.φ
  f := fun i => if i < g.K then A.f i else 0
  w438614 := A.w438614
  φ_one := fun i h => A.φ_one i (by split_ifs at h <;> omega)

theorem w245378 (g : w566519) (T : ℝ) (A : v088177 g) : (w839506 g T A).w321324 = A.w321324 := by
  funext m μ
  have hK : (w477810 g T).K = g.K + ⌈Real.log T / g.η⌉₊ := rfl
  show ∑ i ∈ Finset.range (w477810 g T).K,
      (if m < (if i < g.K then A.f i else 0) then A.φ i * (g.w158275 i).indicator 1 μ else 0) =
    ∑ i ∈ Finset.range g.K, (if m < A.f i then A.φ i * (g.w158275 i).indicator 1 μ else 0)
  rw [hK, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range ⌈Real.log T / g.η⌉₊,
      (if m < (if g.K + x < g.K then A.f (g.K + x) else 0) then A.φ (g.K + x) * (g.w158275 (g.K + x)).indicator 1 μ
        else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

theorem w009504 (g : w566519) (T : ℝ) {A B : v088177 g} {lo hi : ℝ} (h : w014325 A B lo hi) :
    w014325 (w839506 g T A) (w839506 g T B) lo hi := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  by_cases hi : i < g.K
  · simp only [w839506, if_pos hi]
    exact ⟨h1, h2, h3, h4⟩
  · simp only [w839506, if_neg hi]
    exact ⟨h1, le_rfl, by omega, fun h => absurd rfl h⟩

theorem w203423 {κ : Type} {Ps : Finset (v921748 L)} (g : w566519) (T : ℝ) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1)
    (n : ℕ) (iA w563421 : κ → ℕ) (S : κ → v088177 g) (p : Ps) (α : κ) {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) (τ : L ≃ₐ[ℚ] L) (lo hi : ℝ)
    (hoff : ∀ τ', τ' ≠ τ → w078492 g σ n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p.1)) (S α) j₂ τ' =
      w078492 g σ n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p.1)) (S α) j₁ τ')
    (w399197 : w014325 (w078492 g σ n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p.1)) (S α) j₁ τ)
      (w078492 g σ n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p.1)) (S α) j₂ τ) lo hi) :
    w440013 (g := w477810 g T) (w652656 (Ps := Ps) g σ n iA w563421 S) (w663863 p j₁ α) (w663863 p j₂ α) τ
      lo hi := by
  refine ⟨fun τ' => w839506 g T (w078492 g σ n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p.1)) (S α) j₁ τ'),
    fun τ' => w839506 g T (w078492 g σ n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p.1)) (S α) j₂ τ'),
    fun τ' => ?_, fun τ' => ?_, fun τ' h => ?_, fun i => rfl, w009504 g T w399197⟩
  · rw [w288917 g hσ n iA w563421 S p α h₁, w245378]
  · rw [w288917 g hσ n iA w563421 S p α h₂, w245378]
  · simp only [hoff τ' h]

theorem w031352 {P : ℕ} {x Y β T : ℝ} {n c cF qα j : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (w263051 P x : ℝ) ≤ (β * T) ^ 4) (w417284 : 1 ≤ w263051 P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hj : j ≤ 2 * n + 1) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF * (w263051 P x : ℝ) ^ 4 ≤ (w459440 P x n qα j : ℝ) := by
  have w736210 : (0 : ℝ) ≤ w263051 P x := Nat.cast_nonneg _
  have w914767 : (0 : ℝ) < w263051 P x := by exact_mod_cast w417284
  have w621878 : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hnum := v764192 (cF := cF) (e := c * (n + 1)) (k := 4 + j) (m := n + 3 + j) hY hβ hT w736210 hG (by omega) (by omega) hq
  have hb := (w041712 P x n qα j).2
  have hs : (w202426 P x n : ℝ) = (w263051 P x : ℝ) ^ (n + 3) := by rw [w202426, Nat.cast_pow]
  rw [hs] at hb
  have e1 : Y ^ n * (β * T ^ 30) ^ cF * (w263051 P x : ℝ) ^ 4 * (w263051 P x : ℝ) ^ j =
      Y ^ n * (β * T ^ 30) ^ cF * (w263051 P x : ℝ) ^ (4 + j) := by ring
  have e2 : (w263051 P x : ℝ) ^ (n + 3) * (w263051 P x : ℝ) ^ j = (w263051 P x : ℝ) ^ (n + 3 + j) := by ring
  rw [e2] at hb
  refine le_of_mul_le_mul_right ?_ (pow_pos w914767 j)
  rw [e1]
  linarith

theorem w211951 {P : ℕ} {x Y β T : ℝ} {n c cF qα : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (w263051 P x : ℝ) ≤ (β * T) ^ 4) (w417284 : 1 ≤ w263051 P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF < ((qα / (w202426 P x n * w263051 P x ^ n) : ℕ) : ℝ) ∧
      w202426 P x n * w263051 P x ^ (2 * n + 1) ≤ qα := by
  have w736210 : (0 : ℝ) ≤ w263051 P x := Nat.cast_nonneg _
  have w914767 : (0 : ℝ) < w263051 P x := by exact_mod_cast w417284
  have w621878 : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hD : ((w202426 P x n * w263051 P x ^ n : ℕ) : ℝ) = (w263051 P x : ℝ) ^ (2 * n + 3) := by
    rw [w202426]; push_cast; ring
  have w348293 : 0 < w202426 P x n * w263051 P x ^ n := by
    unfold w202426; positivity
  have hlt := Nat.lt_mul_div_succ qα w348293
  have hlt' : (qα : ℝ) < ((w202426 P x n * w263051 P x ^ n : ℕ) : ℝ) *
      (((qα / (w202426 P x n * w263051 P x ^ n) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [hD] at hlt'
  have hnum := v764192 (cF := cF) (e := c * (n + 1)) (k := 2 * n + 3) (m := 2 * n + 3) hY hβ hT w736210 hG (by omega) (by omega) hq
  have w646646 : 0 ≤ Y ^ n * (β * T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  have w268925 : 0 < (w263051 P x : ℝ) ^ (2 * n + 3) := pow_pos w914767 _
  refine ⟨lt_of_mul_lt_mul_right (a := (w263051 P x : ℝ) ^ (2 * n + 3)) ?_ w268925.le, ?_⟩
  · nlinarith
  · have w206054 := v764192 (cF := cF) (e := c * (n + 1)) (k := 0) (m := 3 * n + 4) hY hβ hT w736210 hG (by omega) (by omega) hq
    have hr : ((w202426 P x n * w263051 P x ^ (2 * n + 1) : ℕ) : ℝ) ≤ (qα : ℝ) := by
      rw [w202426]; push_cast
      have w694113 : (w263051 P x : ℝ) ^ (n + 3) * (w263051 P x : ℝ) ^ (2 * n + 1) =
          (w263051 P x : ℝ) ^ (3 * n + 4) := by ring
      rw [w694113]; simp only [pow_zero, mul_one] at w206054; linarith
    exact_mod_cast hr

end w275817

theorem w658316 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : Fin (2 * sc.n + 1)), (U.ctx p hp).v886155 (w115894 (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j))) := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hC U p hp α j
  have hj := j.isLt
  have w195375 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.w487912] : (1 : ℝ) ≤ sc.T)).trans hC.w654594.1.2.2.2.1
  obtain ⟨hP2, hx, hT, w912953, w417284⟩ := w275817.w771094 (U.ctx p hp) w195375 (U.w565914 p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.w581903]
  have hN : w115894 (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j)) =
      w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) (j.1 + 1) := rfl
  obtain ⟨w713276, -, w463900⟩ := (U.w033691 p hp).2 (Sum.inr (⟨p, hp⟩, α, j))
  obtain ⟨-, w143865, w597482, w404670, -⟩ := (U.ctx p hp).w953151
  obtain ⟨⟨-, hn2, -, w594193, w944431⟩, -⟩ := U.inner
  refine ⟨w713276, ?_, ?_, w463900⟩
  · rw [U.w565914 p hp, hN]
    unfold w459440 w202426
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [w143865, w597482, w404670, hn2, w594193, w944431, U.w565914 p hp, hN, Real.rpow_natCast]
    exact w275817.w031352 hY w195375 hT w912953 w417284 sc.w098468 hc (by omega) (hC.side α)

theorem w668561 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : ℕ), j ≤ 2 * sc.n →
        w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ j α) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hC U p hp α j hj
  have hA : w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ (j + 1) α) =
      w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) (j + 1) :=
    w275817.w669033 g sc.T sc.n q ⟨p, hp⟩ α (by omega) (by omega)
  rw [U.w565914 p hp, hA]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [w275817.w041671]
    have h := (w041712 (w147085 p) (w685664 g sc.T) sc.n (q α) (0 + 1)).1
    simpa using h
  · have hB : w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ j α) =
        w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) j :=
      w275817.w669033 g sc.T sc.n q ⟨p, hp⟩ α h1 (by omega)
    rw [hB]
    exact w093492 _ _ _ _ _

theorem w888503 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ α : κ,
        let s₀ := w202426 (w147085 p) (w685664 g sc.T) sc.n
        let ω := w697616 (w147085 p) (w685664 g sc.T) sc.n
        let w396723 := w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ sc.n α)
        let Nf := w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ (2 * sc.n + 1) α)
        w147085 p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ w396723 ∧ s₀ ∣ Nf ∧ (U.ctx p hp).w677233 w396723 ∧ (U.ctx p hp).w677233 Nf ∧
          (U.ctx p hp).w677233 (w396723 / s₀) ∧ w396723 / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ w396723 := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hC U p hp α
  dsimp only
  have hn1 := sc.w098468
  have w195375 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.w487912] : (1 : ℝ) ≤ sc.T)).trans hC.w654594.1.2.2.2.1
  obtain ⟨hP2, hx, hT, w912953, w417284⟩ := w275817.w771094 (U.ctx p hp) w195375 (U.w565914 p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.w581903]
  have w291740 : w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ sc.n α) =
      w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) sc.n :=
    w275817.w669033 g sc.T sc.n q ⟨p, hp⟩ α hn1 (by omega)
  have w945698 : w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ (2 * sc.n + 1) α) =
      w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) (2 * sc.n + 1) :=
    w275817.w669033 g sc.T sc.n q ⟨p, hp⟩ α (by omega) le_rfl
  have hSp := (U.w033691 p hp).2 (w663863 ⟨p, hp⟩ sc.n α)
  have w430589 := (U.w033691 p hp).2 (w663863 ⟨p, hp⟩ (2 * sc.n + 1) α)
  rw [w291740] at hSp
  rw [w945698] at w430589
  rw [w291740, w945698, U.w565914 p hp]
  obtain ⟨w143579, -, w385885⟩ := w431064 (w147085 p) (w685664 g sc.T) sc.n (q α) sc.n
  have w418463 := (w431064 (w147085 p) (w685664 g sc.T) sc.n (q α) (2 * sc.n + 1)).1
  have w914767 : 0 < w263051 (w147085 p) (w685664 g sc.T) := by omega
  have w426608 : 0 < w202426 (w147085 p) (w685664 g sc.T) sc.n := by unfold w202426; exact pow_pos w914767 _
  have w157548 : w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) sc.n / w202426 (w147085 p) (w685664 g sc.T) sc.n =
      q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ sc.n) := by
    unfold w459440; exact Nat.mul_div_cancel_left _ w426608
  obtain ⟨w619423, w750152⟩ := w275817.w211951 hY w195375 hT w912953 w417284 hn1 hc (hC.side α)
  have w646646 : 0 ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  obtain ⟨-, w143865, w597482, w404670, -⟩ := (U.ctx p hp).w953151
  obtain ⟨⟨-, hn2, -, w594193, w944431⟩, -⟩ := U.inner
  refine ⟨(w933451 hP2 hx).2.2.trans w385885, (w431064 (w147085 p) (w685664 g sc.T) sc.n 0 0).2.1, w143579, w418463,
    hSp, w430589, ?_, ?_, ?_⟩
  · rw [w157548]
    have ha0 := lt_of_le_of_lt w646646 w619423
    refine ⟨Nat.cast_ne_zero.mp ha0.ne', ?_, ?_⟩
    · rw [w143865, w597482, w404670, hn2, w594193, w944431, Real.rpow_natCast]
      exact w619423.le
    · have hle : ((q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ sc.n) : ℕ) : ℝ) ≤
          (w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) sc.n : ℝ) := by
        exact_mod_cast (by unfold w459440; exact Nat.le_mul_of_pos_left _ w426608)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hle) (Nat.cast_nonneg _)) hSp.2.2
  · rw [w157548]
    have hb1 : 0 < q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ (2 * sc.n + 1)) :=
      Nat.div_pos w750152 (Nat.mul_pos w426608 (pow_pos w914767 _))
    have hab : q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ sc.n) /
        w263051 (w147085 p) (w685664 g sc.T) ^ (sc.n + 1) =
        q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ (2 * sc.n + 1)) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have hlt := Nat.lt_mul_div_succ
      (q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ sc.n))
      (pow_pos w914767 (sc.n + 1))
    rw [hab] at hlt
    calc q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ sc.n) *
          w263051 (w147085 p) (w685664 g sc.T)
        ≤ w263051 (w147085 p) (w685664 g sc.T) ^ (sc.n + 1) *
          (q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ (2 * sc.n + 1)) + 1) *
          w263051 (w147085 p) (w685664 g sc.T) := Nat.mul_le_mul_right _ hlt.le
      _ = w263051 (w147085 p) (w685664 g sc.T) ^ (sc.n + 2) *
          (q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ (2 * sc.n + 1)) + 1) := by
        ring
      _ ≤ w263051 (w147085 p) (w685664 g sc.T) ^ (sc.n + 3) *
          (2 * (q α / (w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ (2 * sc.n + 1)))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right w914767 (by omega)) (by omega)
      _ = 2 * w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) (2 * sc.n + 1) := by
        simp only [w459440, w202426]; ring
  · calc w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) (2 * sc.n + 1) * w263051 (w147085 p) (w685664 g sc.T)
        ≤ w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) (2 * sc.n) := w093492 _ _ _ _ _
      _ ≤ w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) sc.n := by
        unfold w459440
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w914767 (by omega)))
          (Nat.mul_pos w426608 (pow_pos w914767 _)))

theorem w635910 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      σ ≠ 1 → ∀ α : κ,
        (∀ j < sc.n, w440013 (g := w477810 g sc.T) (w652656 g σ sc.n iA w563421 S)
          (w663863 ⟨p, hp⟩ j α) (w663863 ⟨p, hp⟩ (j + 1) α) σ g.β (w484201 g (w740515 g (iA α) (w147085 p)))) ∧
        w440013 (g := w477810 g sc.T) (w652656 g σ sc.n iA w563421 S)
          (w663863 ⟨p, hp⟩ sc.n α) (w663863 ⟨p, hp⟩ (sc.n + 1) α) 1 (w484201 g (iA α)) (w484201 g (w563421 α)) ∧
        ∀ r < sc.n, w440013 (g := w477810 g sc.T) (w652656 g σ sc.n iA w563421 S)
          (w663863 ⟨p, hp⟩ (sc.n + 1 + r) α) (w663863 ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (w484201 g (w740515 g (iA α) (w147085 p))) (w484201 g (iA α)) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hC U p hp hσ α
  have hS := hC.depth α
  have hS0 := hC.below α
  refine ⟨fun j hj => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := w049669 g hσ sc.n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p)) (S α) hj
    exact w275817.w203423 g sc.T hσ sc.n iA w563421 S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2
  · obtain ⟨h1, h2⟩ := w084784 g hσ sc.n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p)) (S α) hS
    exact w275817.w203423 g sc.T hσ sc.n iA w563421 S ⟨p, hp⟩ α (by omega) (by omega) 1 _ _ h1 h2
  · obtain ⟨h1, h2⟩ := w380878 g hσ sc.n (iA α) (w563421 α) (w740515 g (iA α) (w147085 p)) (S α) hS0 hr
    exact w275817.w203423 g sc.T hσ sc.n iA w563421 S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2

end w883580.Field.v690086.w993584

