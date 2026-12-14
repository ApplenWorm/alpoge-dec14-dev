module

public import P.M15920
public import P.M23350
public import P.M80671
public import P.M14346
public import P.M69489
public import P.M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w281110 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) : w530770 x y = w530770 y x := by
  simp only [w530770, dist_comm]
  ring

private theorem w335864 (E : w541013 L) {m n s : ℕ} {G : ℕ → w263970 L} (hG : E.v524605 m n G)
    (hs : s ≤ n) : E.v887503 m s (G s) := by
  obtain ⟨h0, w424931, hle⟩ := hG
  exact ⟨G, ⟨h0, fun i hi => w424931 i (lt_of_lt_of_le hi hs), fun i hi => hle i (le_trans hi hs)⟩, rfl⟩

private theorem w856568 {Z : ℝ} (w512847 : 2 ≤ Z) (κ k : ℕ) :
    2 * (Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹) ≤ (Z ^ k)⁻¹ := by
  have w019127 : (0 : ℝ) < Z := by linarith
  have hκ : Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹ = (Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add Z (κ + 1) (k + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ w019127.ne'), one_mul]
  rw [hκ, pow_succ, mul_inv]
  have h1 : 0 < (Z ^ k)⁻¹ := by positivity
  have h2 : 2 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one w019127]
    exact w512847
  nlinarith

theorem w815037 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ)
      (q q' : ι → ℕ) [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → w192698 E m r₁ r₂ F F' → w262670 E m r₁ r₂ t q → w262670 E m r₁ r₂ t q' →
      E.w295295 X →
      ∃ X' : ∀ z, w131897 → w778835 E.w.D (q' z), E.w295295 X' ∧ E.w039934 F F' t q X ≤ E.w039934 F F' t q' X' + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, w253493⟩ := w541013.w722392 (L := L) κ (k + κ + 2)
  obtain ⟨c₂, w911481⟩ := w541013.w962152 (L := L) hH k'
  obtain ⟨c₃, hN⟩ := w541013.w696611 (L := L) κ
  obtain ⟨c₄, w817546⟩ := w393536.w400448 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q q' _ _ X hι hS hP hP' hX
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w530396 : E.v364617 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w486294 : E.v364617 c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hm1, w677183, hmn, w449104, hF, hF', -⟩ := hS
  obtain ⟨ht, hq, w004919⟩ := hP
  obtain ⟨-, hq', w467187⟩ := hP'
  obtain ⟨X', hX', w535100⟩ := w817546 E w486294 m (r₁ + r₂) q q' X hq hq' hX
  refine ⟨X', hX', ?_⟩
  have w561876 : ∀ {n s : ℕ} {G : ℕ → w263970 L}, E.v524605 m n G → s ≤ n → n ≤ r₁ + r₂ →
      E.w328791 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.v500975 (G s)) := by
    intro n s G hG hs hn
    have w862527 : (s : ℝ) ≤ E.Z ^ 3 := le_trans (Nat.cast_le.mpr (hs.trans hn)) w449104
    exact w541013.w328791.mono le_rfl (hs.trans hn) le_rfl
      (w911481 E w463963 m s (G s) hm1 w677183 hmn w862527 (w335864 E hG hs))
  have w604799 : ∀ {n s p : ℕ} {G : ℕ → w263970 L}, E.v524605 m n G → s ≤ n → w668408 E.w E.sc m p →
      E.w323743 m (E.v500975 (G s)) p := fun hG hs hA =>
    ⟨hm1, hmn, w677183, w094313.w918175 E (w335864 E hG hs), hA⟩
  have w143579 := w253493 E w371426 m (r₁ + r₂) (fun z => E.v500975 (F (t z).1)) q q' X X' hι
    (fun z => w604799 hF (ht z).1 (w004919 z)) (fun z => w604799 hF (ht z).1 (w467187 z))
    (fun z => w561876 hF (ht z).1 (Nat.le_add_right _ _)) hq hq' hX hX' w535100
  have w600512 := w253493 E w371426 m (r₁ + r₂) (fun z => E.v500975 (F' (t z).2)) q q' X X' hι
    (fun z => w604799 hF' (ht z).2 (w004919 z)) (fun z => w604799 hF' (ht z).2 (w467187 z))
    (fun z => w561876 hF' (ht z).2 (Nat.le_add_left _ _)) hq hq' hX hX' w535100
  have w815779 : ∀ z, w369767 (X z) := fun z => ((w357961.w080701.w834876 (E := X)).1 hX).1 z
  have w256722 : ∀ z, w369767 (X' z) := fun z => ((w357961.w080701.w834876 (E := X')).1 hX').1 z
  have hnA : w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [w920300.w379801.w704844.w659298 (S := E.S)]
    exact hN E w530396 m (fun z => E.v500975 (F (t z).1)) q X hι (fun z => w604799 hF (ht z).1 (w004919 z)) w815779
  have hnB : w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) := by
    rw [w920300.w379801.w704844.w659298 (S := E.S)]
    exact hN E w530396 m (fun z => E.v500975 (F' (t z).2)) q' X' hι (fun z => w604799 hF' (ht z).2 (w467187 z)) w256722
  have h1 := w366186 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X)) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q' X'))
  have h2 := w366186 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q' X')) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q' X'))
  rw [w281110 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q' X')) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)), w281110 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q' X')) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q' X'))] at h2
  have w019127 : (0 : ℝ) ≤ (E.Z ^ (k + κ + 2))⁻¹ := by
    have : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
    positivity
  have e1 : w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) * dist (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X)) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnA w600512 dist_nonneg (le_trans (w603083 _) hnA)
  have e2 : w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q' X')) * dist (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnB w143579 dist_nonneg (le_trans (w603083 _) hnB)
  have w032394 := w856568 (le_trans (by norm_num) E.w472339) κ k
  unfold w541013.w039934
  have w860464 := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  linarith

end w920300.w541013.w983074

end
