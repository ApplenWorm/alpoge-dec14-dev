module

public import P.M95856
public import P.M09036
public import P.M71765
public import P.M56326
public import P.M31280
public import P.M69556
public import P.M51252
public import P.M49258
public import P.M22941

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w458421

open Classical in
def w432992 (τ : L ≃ₐ[ℚ] L) (i F : ℕ) : w556548 L :=
  fun τ' j k => if τ' = τ ∧ j = i ∧ k < F then 1 else 0

theorem w729101 (τ : L ≃ₐ[ℚ] L) (i F k : ℕ) :
    ((w432992 τ i F τ i k : ℝ≥0) : ℝ) = if k < F then 1 else 0 := by
  unfold w432992
  by_cases hk : k < F <;> simp [hk]

theorem w591847 (E : w541013 L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) :
    E.w740982 (w432992 τ i F) = E.v500975 (w637528 τ i F) := by
  funext τ' k μ
  simp only [w740982, v500975, w432992, w637528]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hk : k < F <;> simp [hk]
  · have h' : ¬ (τ' = τ ∧ j = i ∧ k < F) := fun h'' => h ⟨h''.1, h''.2.1⟩
    simp [h, h']

theorem w888790 {ι : Type*} (S : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ x ∈ S, g x ≤ n)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, g x ≠ 0 → g y ≠ 0 → x = y) : ∑ x ∈ S, g x ≤ n := by
  by_cases h : ∃ x ∈ S, g x ≠ 0
  · obtain ⟨x, hx, hgx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
      by_contra hgy
      exact hyx (h1 y hy x hx hgy hgx)]
    exact hg x hx
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem v504292 (r : ℝ) (F : ℕ) :
    ∑ i ∈ Finset.range F, (r - i) = r * F - (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem w028904 (E : w541013 L) {m r q : ℕ} (h : E.w450967 m r q) : E.v886155 m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have w053036 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have w787792 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast w053036
  refine ⟨?_, ?_, h3⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · calc E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w787792 (by norm_num)) hY
        _ ≤ q := h1
    · have h0 : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) 2)
      exact h0.trans (Nat.cast_nonneg q)
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ r * E.Υ ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w053036 (by norm_num))
      _ ≤ q := h2

end w458421

open w458421 w010136

theorem w955700 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (n r q : ℕ) [NeZero q] (f : w263970 L) (t : ℝ) (X : w131897 → w778835 E.w.D q),
      1 ≤ n → n ≤ r → (r : ℝ) ≤ E.Z → (∀ τ j, f τ j ≤ n) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.w646443 → y.2 < E.w646443 → f x.1 x.2 ≠ 0 → f y.1 y.2 ≠ 0 →
        E.w889942 x = E.w889942 y → x = y) →
      (∀ τ j, j < E.w646443 → f τ j ≠ 0 → (r : ℝ) * E.w368455 j ≤ t) → t ≤ E.g.β * E.Z →
      E.w323743 n (E.v500975 f) q → E.w450967 n r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      ∑ τ, ∑ j ∈ Finset.range E.w646443,
          E.w348346 * E.w368455 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.v500975 f) q X) (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r X))) := by
  intro k
  obtain ⟨k', c1, hc1⟩ := w161648 hH (k + 3)
  obtain ⟨c2, w009678⟩ := w219536 hH k'
  obtain ⟨w915672, hc3⟩ := w385952 hH (k + 1)
  obtain ⟨w905775, w148024⟩ := w225862 (L := L)
  refine ⟨max (max c1 c2) (max w915672 w905775), ?_⟩
  intro E hE n r q _ f t X hn hnr w449104 w044520 w313712 w800715 ht w604799 w910240 w077494 hX
  classical
  have w400209 : E.v364617 c1 := hE.mono (by omega)
  have w238992 : E.v364617 c2 := hE.mono (by omega)
  have w303042 : E.v364617 w915672 := hE.mono (by omega)
  have w370334 : E.v364617 w905775 := hE.mono (by omega)
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.w751549
  have w073504 : 0 ≤ E.g.β * E.Z := mul_nonneg hβ.le w019127.le
  have w500124 : r ≤ E.sc.n := by
    have := E.w941426
    exact_mod_cast w449104.trans this
  have w249481 : (n : ℝ) ≤ E.Z := (Nat.cast_le.mpr hnr).trans w449104
  have w410042 : n ≤ E.sc.n := hnr.trans w500124
  have hr1 : 1 ≤ r := hn.trans hnr
  have w774565 : (r : ℝ) ≤ E.Z ^ 3 := w449104.trans (le_self_pow₀ (by linarith) (by norm_num))
  have w239096 := w028904 E w910240
  have hmax : (max t 0).toNNReal = t.toNNReal := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
  obtain ⟨hvol, hdist⟩ := w148024 E w370334 n r q (max t 0) X hn w449104 (le_max_right _ _) (max_le ht w073504) w910240 hX
  rw [hmax] at hvol hdist
  obtain ⟨f', hf'⟩ : ∃ f' : w263970 L, f' = fun τ j => if j < E.w646443 then f τ j else 0 := ⟨_, rfl⟩
  have w394419 : E.v500975 f' = E.v500975 f := by
    funext τ k μ
    simp only [v500975, hf']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
  have w851618 : ∀ τ j, f' τ j ≤ n := by
    intro τ j
    rw [hf']
    simp only
    split_ifs
    exacts [w044520 τ j, Nat.zero_le _]
  have w413340 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → x.2 < E.w646443 ∧ f x.1 x.2 ≠ 0 := by
    intro x hx
    rw [hf'] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · exact absurd rfl hx
  have w220635 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 →
      E.w889942 x = E.w889942 y → x = y := by
    intro x y hx hy hxy
    obtain ⟨hx1, hx2⟩ := w413340 x hx
    obtain ⟨hy1, hy2⟩ := w413340 y hy
    exact w313712 x y hx1 hy1 hx2 hy2 hxy
  have w730263 : ∀ V, E.w454603 f' V ≤ r := by
    intro V
    unfold w454603
    refine (w888790 _ _ n (fun x _ => w851618 _ _) fun x hx y hy hfx hfy => ?_).trans hnr
    exact w220635 x y hfx hfy (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have w168814 : E.w323743 n (E.v500975 f') q := by
    rw [w394419]
    exact w604799
  have hsum := hc3 E w303042 n r q f' X (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r X))) hn w774565 w851618 w220635
    w730263 w168814 w239096 hX hvol hdist
  rw [w394419] at hsum
  have he : ∀ τ, ∑ j ∈ Finset.range E.w646443,
      E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ j (f' τ j))) q X) (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r X))) =
      ∑ j ∈ Finset.range E.w646443,
      E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ j (f τ j))) q X) (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r X))) := by
    intro τ
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf']
    simp only [if_pos (Finset.mem_range.mp hj)]
  simp only [he] at hsum
  have w347990 : ∀ τ, ∀ j ∈ Finset.range E.w646443,
      E.w348346 * E.w368455 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ (k + 3))⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ j (f τ j))) q X)
          (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r X))) := by
    intro τ j hj
    have w706711 := Finset.mem_range.mp hj
    have w354342 : 1 ≤ Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) E.g.w890138.le)
    have w262360 : 0 ≤ E.w368455 j := mul_nonneg hβ.le (Real.exp_pos _).le
    have w119639 : E.g.β / E.sc.T ≤ E.w368455 j := by
      have h1 : E.g.β / E.sc.T ≤ E.g.β := div_le_self hβ.le (by linarith [E.sc.w487912])
      have h2 : E.g.β * 1 ≤ E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
        mul_le_mul_of_nonneg_left w354342 hβ.le
      unfold w368455
      linarith
    have w646646 : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    have w245137 : t ≤ max t 0 := le_max_left _ _
    have w749884 : max t 0 ≤ E.g.β * E.Z := max_le ht w073504
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => if i < r then max t 0 else 0 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i =>
        if f τ j = 0 then 0 else if i < r then ((r : ℝ) - i) * E.w368455 j else 0 := ⟨_, rfl⟩
    have hanti : Antitone σ := by
      intro a b hab
      rw [hσ]
      simp only
      split_ifs <;> first | exact le_rfl | exact w646646 | omega
    have w040943 : ∀ i, σ i ≤ E.g.β * E.Z := by
      intro i
      rw [hσ]
      simp only
      split_ifs
      exacts [w749884, w073504]
    have w732630 : ∀ i, r ≤ i → σ i = 0 := by
      intro i hi
      rw [hσ]
      simp only
      rw [if_neg (by omega)]
    have hα0 : ∀ i, r ≤ i → α i = 0 := by
      intro i hi
      rw [hα]
      simp only
      split_ifs <;> first | rfl | omega
    have w807648 : ∀ i, α i ≤ σ i := by
      intro i
      rw [hα, hσ]
      simp only
      by_cases h0 : f τ j = 0
      · simp only [h0, ↓reduceIte]
        split_ifs
        exacts [w646646, le_rfl]
      · by_cases hi : i < r
        · simp only [h0, hi, ↓reduceIte]
          have hl := w800715 τ j w706711 h0
          have h3 : ((r : ℝ) - i) * E.w368455 j ≤ r * E.w368455 j :=
            mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) w262360
          linarith
        · simp [h0, hi]
    have w015207 : ∀ i, α i - α (i + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ α i - α (i + 1) ∧ α i - α (i + 1) ≤ E.w368455 j) := by
      intro i
      rw [hα]
      simp only
      by_cases h0 : f τ j = 0
      · left
        simp [h0]
      · by_cases hi1 : i + 1 < r
        · have hi : i < r := by omega
          simp only [h0, hi, hi1, ↓reduceIte]
          right
          have h4 : ((r : ℝ) - i) * E.w368455 j - ((r : ℝ) - ((i + 1 : ℕ) : ℝ)) * E.w368455 j =
              E.w368455 j := by
            push_cast
            ring
          rw [h4]
          exact ⟨w119639, le_rfl⟩
        · by_cases hi : i < r
          · have hri : (r : ℝ) - i = 1 := by
              have h5 : r = i + 1 := by omega
              rw [h5]
              push_cast
              ring
            simp only [h0, hi, hi1, ↓reduceIte]
            right
            rw [hri, one_mul, sub_zero]
            exact ⟨w119639, le_rfl⟩
          · have w750101 : ¬ i + 1 < r := by omega
            simp only [h0, hi, w750101, ↓reduceIte]
            left
            ring
    have w825371 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, w637528 τ j (f τ j) x.1 x.2 ≠ 0 → x = (τ, j) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [w637528]
      rw [if_neg]
      intro h
      exact hc (Prod.ext h.1 h.2)
    have w042653 : E.w323743 n (E.w740982 (w432992 τ j (f τ j))) q := by
      rw [w591847]
      obtain ⟨h1, h2, h3, h4, h5⟩ := w604799
      exact ⟨h1, h2, h3, w011289 E h4 τ j, h5⟩
    have w117432 : E.w328791 n r (E.Z ^ k')⁻¹ (E.w740982 (w432992 τ j (f τ j))) := by
      refine w009678 E w238992 n r (w432992 τ j (f τ j)) (w637528 τ j (f τ j)) hn w249481 w410042 w774565 ?_ ?_ ?_ ?_
      · intro τ' j'
        simp only [w637528]
        split_ifs
        exacts [w044520 τ j, Nat.zero_le _]
      · rw [w591847]
        exact w011289 E w604799.2.2.2.1 τ j
      · intro τ' j' μ
        exact (congrFun (congrFun (congrFun (w591847 E τ j (f τ j)) τ') j') μ).le
      · intro V
        unfold w454603
        refine w888790 _ _ r (fun x _ => ?_) fun x _ y _ hx hy => (w825371 x hx).trans (w825371 y hy).symm
        simp only [w637528]
        split_ifs
        exacts [(w044520 τ j).trans hnr, Nat.zero_le _]
    have key := hc1 E w400209 n r r q σ α τ j (w432992 τ j (f τ j)) X hn hnr le_rfl w449104 w500124 w706711 hanti
      w040943 w732630 hα0 w807648 w015207 w042653 w117432 w239096 w077494 hX
    rw [w591847, hσ, w456307 E hr1 t X] at key
    have w107972 : ∑ i ∈ Finset.range r, α i * ((w432992 τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
        E.w368455 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) := by
      by_cases h0 : f τ j = 0
      · rw [hα]
        simp [h0]
      · have hfr : f τ j ≤ r := (w044520 τ j).trans hnr
        rw [← Finset.sum_range_add_sum_Ico _ hfr]
        have h1 : ∑ i ∈ Finset.range (f τ j), α i * ((w432992 τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
            ∑ i ∈ Finset.range (f τ j), ((r : ℝ) - i) * E.w368455 j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          rw [hα, w729101]
          simp [h0, hi', show i < r by omega]
        have h2 : ∑ i ∈ Finset.Ico (f τ j) r, α i * ((w432992 τ j (f τ j) τ j i : ℝ≥0) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := (Finset.mem_Ico.mp hi).1
          rw [w729101]
          simp [show ¬ i < f τ j by omega]
        rw [h1, h2, add_zero, ← Finset.sum_mul, v504292]
        ring
    rw [w107972] at key
    linarith
  have w465089 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (hj : j ∈ Finset.range E.w646443) => w347990 τ j hj
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    nsmul_eq_mul] at w465089
  have hcard := w154215 E
  have hw : 0 ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg w019127.le _))
  have hw1 : 0 ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg w019127.le _))
  have e1 : (E.Z ^ (k + 3))⁻¹ * E.Z ^ 2 = (E.Z ^ (k + 1))⁻¹ := by
    field_simp
    ring
  have e2 : (E.Z ^ (k + 1))⁻¹ * E.Z = (E.Z ^ k)⁻¹ := by
    field_simp
    ring
  have w037412 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.w646443 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.w646443 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.w646443) * (E.g.β * (E.Z ^ (k + 3))⁻¹) := by ring
      _ ≤ E.Z ^ 2 * (E.g.β * (E.Z ^ (k + 3))⁻¹) := mul_le_mul_of_nonneg_right hcard hw
      _ = E.g.β * ((E.Z ^ (k + 3))⁻¹ * E.Z ^ 2) := by ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [e1]
  have w138878 : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.Z by linarith) hw1]
  linarith

end w920300.w541013

end

