module

public import P.M15920
public import P.M26611
public import P.M22297
public import P.M80671
public import P.M48712
public import P.M69489
public import P.M11702
public import P.M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w534623 (μ : Type) [Fintype μ] [DecidableEq μ] : (w818103 μ).det = 1 := by
  let e : Option μ ≃ μ ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit μ
  rw [← Matrix.det_reindex_self e]
  have h : Matrix.reindex e e (w818103 μ) = Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply, e, w818103, Matrix.one_apply, Matrix.fromBlocks,
        Matrix.of_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem w472079 (hH : v690086.w416668 L) (w118788 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : w263970 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
        (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
        (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.w431501 f f' →
        ((E.v333875 f + E.v333875 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, w668408 E.w E.sc m (q i)) →
        (∀ i, E.v886155 m (E.v333875 f + E.v333875 f') (q i)) → E.w295295 X →
        w530770 (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q X)) (E.S.v040221 (E.w158919 (fun _ => E.v500975 f') q X)) ≤
          (E.Z ^ k)⁻¹) :
    ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : w263970 L) (a c : Option μ → w354910 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (W : ∀ i, w131897 → w778835 E.w.D (q' i)), G = 1 ∨ G = w818103 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.w431501 f f' →
      ((E.v333875 f + E.v333875 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.w323743 m (a i) (q i)) → (∀ i, E.w323743 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.v500975 f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.v500975 f' τ j μ') →
      (∀ i, E.v886155 m (E.v333875 f + E.v333875 f') (q i)) → (∀ i, E.v886155 m (E.v333875 f + E.v333875 f') (q' i)) →
      E.w295295 X → E.w295295 W →
      (∀ i, v780494 (fun ω => E.v163401 (E.v333875 f + E.v333875 f') (W i) ω ≠
        E.w943211 G (E.v333875 f + E.v333875 f') X i ω) ≤ E.sc.τ / 16) →
      w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 c q' W)) ≤ (E.Z ^ k)⁻¹  := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := v319936 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := w670303 (L := L) κ (k + κ + 2)
  obtain ⟨k₃, c₃, h₃⟩ := w388227 (L := L) k₁
  obtain ⟨c₄, h₄⟩ := w118788 κ (k + 1)
  obtain ⟨w319233, h₅⟩ := w962152 hH (max (max k₁ k₂) k₃)
  obtain ⟨c₆, h₆⟩ := w696611 (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233 + c₆, ?_⟩
  intro E hE μ _ _ m f f' a c G q q' _ _ X W hG hcard hm1 w677183 hmn hf hf' w146135 w446516 hFa hFc hac hcc w641307 w909742 hX hW
    hres
  have w034648 : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + w319233 + c₆ → E.v364617 c' := fun c' h => hE.mono h
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have hinv : ∀ i j : ℕ, i ≤ j → (E.Z ^ j)⁻¹ ≤ (E.Z ^ i)⁻¹ := fun i j h =>
    inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w081952 h)
  have w578897 : k₁ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_left _ _) (le_max_left _ _)
  have w053627 : k₂ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_right _ _) (le_max_left _ _)
  have w809222 : k₃ ≤ max (max k₁ k₂) k₃ := le_max_right _ _
  have w339369 : ∀ g : w263970 L, (∀ τ j, g τ j ≤ m) → ∀ q₀ : ℕ, w668408 E.w E.sc m q₀ → E.w323743 m (E.v500975 g) q₀ :=
    fun g hg q₀ hq => ⟨hm1, hmn, w677183, w481474.w680212 E hg, hq⟩
  have w544161 : ∀ g : w263970 L, (∀ τ j, g τ j ≤ m) → E.v333875 g ≤ E.v333875 f + E.v333875 f' →
      E.w328791 m (E.v333875 f + E.v333875 f') (E.Z ^ max (max k₁ k₂) k₃)⁻¹ (E.v500975 g) := by
    intro g hg hgt
    obtain ⟨F, w733971, w839783⟩ := v480167 E m g hg
    have w602823 : (E.v333875 g : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by exact_mod_cast hgt : (E.v333875 g : ℝ) ≤ ((E.v333875 f + E.v333875 f' : ℕ) : ℝ)) w446516
    have hR := h₅ E (w034648 w319233 (by omega)) m (E.v333875 g) (F (E.v333875 g)) hm1 w677183 hmn w602823 ⟨F, w733971, rfl⟩
    rw [w987675 E w839783] at hR
    exact w328791.mono le_rfl hgt le_rfl hR
  have w897961 := w544161 f hf (Nat.le_add_right _ _)
  have w590255 := w544161 f' hf' (Nat.le_add_left _ _)
  have w533920 : ∀ i, E.w328791 m (E.v333875 f + E.v333875 f') (E.Z ^ k₁)⁻¹ (a i) := fun i =>
    h₃ E (w034648 c₃ (by omega)) m _ (a i) (E.v500975 f) hm1 w677183 hmn (hFa i).2.2.2.1 (w481474.w680212 E hf) w446516 (hac i)
      (w328791.mono le_rfl le_rfl (hinv _ _ w809222) w897961)
  have w797648 : ∀ i, E.w328791 m (E.v333875 f + E.v333875 f') (E.Z ^ k₁)⁻¹ (c i) := fun i =>
    h₃ E (w034648 c₃ (by omega)) m _ (c i) (E.v500975 f') hm1 w677183 hmn (hFc i).2.2.2.1 (w481474.w680212 E hf') w446516
      (hcc i) (w328791.mono le_rfl le_rfl (hinv _ _ w809222) w590255)
  have w282115 := w328791.mono le_rfl le_rfl (hinv _ _ w578897) w897961
  have w161505 := w328791.mono le_rfl le_rfl (hinv _ _ w578897) w590255
  have w367142 : ∀ i j, G i j = 0 ∨ G i j = 1 := by
    rcases hG with rfl | rfl <;> intro i j
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · unfold w818103; split_ifs <;> simp
  have w413371 : G.det = 1 := by
    rcases hG with rfl | rfl
    · exact Matrix.det_one
    · exact w534623 μ
  have w995548 : ∀ i j, (1 : Matrix (Option μ) (Option μ) ℤ) i j = 0 ∨ (1 : Matrix (Option μ) (Option μ) ℤ) i j = 1 :=
    fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have w855972 : ∀ i, v780494 (fun ω => E.v163401 (E.v333875 f + E.v333875 f') (W i) ω ≠
      E.w943211 1 (E.v333875 f + E.v333875 f') W i ω) ≤ E.sc.τ / 16 := by
    intro i
    have h1 : ∀ ω, E.w943211 1 (E.v333875 f + E.v333875 f') W i ω = E.v163401 (E.v333875 f + E.v333875 f') (W i) ω := by
      intro ω
      simp [w943211, Matrix.one_apply]
    simp only [h1, ne_eq, not_true_eq_false]
    simp only [v780494, Set.setOf_false, measureReal_empty]
    exact div_nonneg E.sc.w282656.le (by norm_num)
  have s1 := h₁ E (w034648 c₁ (by omega)) m (E.v333875 f + E.v333875 f') a c (E.v500975 f) G q q' q' X W W hcard w446516 w367142
    w413371 hFa (fun i => w339369 f hf (q i) (hFa i).2.2.2.2) hFc hFc hac w533920 w282115 w797648 w641307 w909742 w909742 hX hW hW hres hres
  have s2 := h₂ E (w034648 c₂ (by omega)) m (E.v333875 f + E.v333875 f') (E.v500975 f) G q q' X W hG hcard w446516
    (fun i => w339369 f hf (q i) (hFa i).2.2.2.2) (fun i => w339369 f hf (q' i) (hFc i).2.2.2.2)
    (w328791.mono le_rfl le_rfl (hinv _ _ w053627) w897961) w641307 w909742 hX hW hres
  have w727210 := h₆ E (w034648 c₆ (by omega)) m c q' W hcard hFc
    (fun i => (w834876.mp (show w369767 (fun o i => W i o) from hW)).1 i)
  have w929843 : w225675 (E.S.v040221 (E.w158919 c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [w379801.w704844.w659298 (S := E.S)]
    exact w727210
  have e2 : E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (k + 1) + (κ + 1) by omega, pow_add E.Z (k + 1) (κ + 1), mul_inv, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ w019127.ne'), mul_one]
  have hmid : w225675 (E.S.v040221 (E.w158919 c q' W)) *
      dist (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q X)) (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q' W)) ≤
        (E.Z ^ (k + 1))⁻¹ := by
    rw [← e2]
    exact mul_le_mul w929843 (by rw [dist_comm]; exact s2) dist_nonneg (by positivity)
  have s2' := w357961.w903466.w000746 (E.S.v040221 (E.w158919 c q' W)) (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q X))
    (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q' W))
  have w624511 := h₁ E (w034648 c₁ (by omega)) m (E.v333875 f + E.v333875 f') c (fun _ => E.v500975 f) (E.v500975 f') 1 q' q' q' W W W
    hcard w446516 w995548 Matrix.det_one hFc (fun i => w339369 f' hf' (q' i) (hFc i).2.2.2.2)
    (fun i => w339369 f hf (q' i) (hFc i).2.2.2.2) (fun i => w339369 f hf (q' i) (hFc i).2.2.2.2) hcc w797648 w161505
    (fun _ => w282115) w909742 w909742 w909742 hW hW hW w855972 w855972
  have w886459 := h₄ E (w034648 c₄ (by omega)) m f f' q' W hcard hm1 w677183 hmn hf hf' w146135 w446516 (fun i => (hFc i).2.2.2.2)
    w909742 hW
  have c1 := w044525 (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q X)) (E.S.v040221 (E.w158919 c q' W))
  have c2 := w044525 (E.S.v040221 (E.w158919 (fun _ => E.v500975 f') q' W)) (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q' W))
  have hε : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have w222497 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one w019127]
      linarith [E.w472339]
    calc 4 * (E.Z ^ (k + 1))⁻¹ = (4 * E.Z⁻¹) * (E.Z ^ k)⁻¹ := by rw [pow_succ, mul_inv]; ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right w222497 (by positivity)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith

end w920300.w541013.w983074

end
