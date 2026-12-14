module
public import P.M95528

@[expose] public section

noncomputable section
namespace w883580.w579144

open scoped BigOperators

variable {e al w353116 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace w892404

theorem w123806 (h : v724991 e al w353116 ω n i₀) : max (a' e al w353116 ω n 0 - w456816 e) 0 = w295574 e al w353116 ω n 0 := by
  have hq := w974351 h 0
  have hw := h.w882158 0
  have he := h.w174030
  have hg := le_max_right (w868153 al w353116) 0
  have w404670 : T e al w353116 ω 0 = min ((1 - max (w868153 al w353116) 0) / 2) (ω 0 + 1 - w456816 e) := by
    rw [← w418971]
    rfl
  unfold w295574 p v918804 w034423 w825613.w321511 w825613.w742702
  rw [if_pos rfl, w404670]
  unfold a' w456816
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ω 0 + 1 + q e al w353116 ω n 0 - (1 / 2 + e))]
  rcases le_or_gt (ω 0 + max (w868153 al w353116) 0 / 2 - e) 0 with hc | hc
  · rw [min_eq_right (by linarith : ω 0 + 1 - (1 / 2 + e) ≤ (1 - max (w868153 al w353116) 0) / 2),
      max_eq_right (by linarith : (ω 0 + max (w868153 al w353116) 0 + ω 0) / 2 - e ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : (1 - max (w868153 al w353116) 0) / 2 ≤ ω 0 + 1 - (1 / 2 + e)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (ω 0 + max (w868153 al w353116) 0 + ω 0) / 2 - e)]
    ring

theorem w662145 (h : v724991 e al w353116 ω n i₀) (i : ℕ) (hb : w397505 e ω i < w034423 e al w353116 ω i) :
    0 < w868153 al w353116 ∧ T e al w353116 ω i = 1 - al + w353116 := by
  have hY : 0 ≤ w397505 e ω i := le_max_right _ _
  have hX : 0 < (w825613.w742702 (w868153 al w353116) ω i + ω i) / 2 - e := by
    have h1 : 0 < w034423 e al w353116 ω i := hY.trans_lt hb
    unfold w034423 w825613.w321511 at h1
    rcases lt_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (lt_irrefl 0)
  have hP : 2 * e < w825613.w742702 (w868153 al w353116) ω i + ω i := by linarith
  have he := h.w126749
  have hg : 0 < w868153 al w353116 := by
    by_contra hc
    push_neg at hc
    have hmono : Monotone ω := monotone_nat_of_le_succ fun j => by
      have := h.w538826 j
      rw [max_eq_right hc] at this
      linarith
    have hz : ∀ j, ω j = 0 := fun j =>
      le_antisymm ((hmono (Nat.le_add_right j i₀)).trans (h.w052129 _ (Nat.le_add_left i₀ j)).le)
        (h.w882158 j)
    have hp : w825613.w742702 (w868153 al w353116) ω i = 0 := by
      unfold w825613.w742702
      split_ifs
      · rw [hz 0, max_eq_right hc]
        ring
      · exact hz _
    rw [hp, hz i] at hP
    linarith
  have w254445 : w853626 al w353116 = 1 - al + w353116 := by
    rw [w418971, max_eq_left hg.le]
    unfold w868153
    ring
  refine ⟨hg, ?_⟩
  have h0 : e - w868153 al w353116 / 2 ≤ ω 0 := by
    cases i with
    | zero =>
      unfold w825613.w742702 at hP
      rw [if_pos rfl, max_eq_left hg.le] at hP
      linarith
    | succ j =>
      unfold w825613.w742702 at hP
      rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
      have := h.w010805 (Nat.zero_le j)
      have := h.w010805 (Nat.zero_le (j + 1))
      linarith
  have w404670 : T e al w353116 ω 0 = 1 - al + w353116 := by
    have h1 : w853626 al w353116 ≤ ω 0 + 1 - w456816 e := by
      rw [w254445]
      unfold w868153 at h0
      unfold w456816
      linarith
    simp only [T]
    rw [min_eq_left h1, w254445]
  have step : ∀ l, l + 1 ≤ i → 2 * e ≤ ω l + ω (l + 1) := by
    intro l hl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    unfold w825613.w742702 at hP
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
    have := h.w010805 (show l ≤ j by omega)
    have := h.w010805 (show l + 1 ≤ j + 1 by omega)
    linarith
  have w264725 : ∀ l, l ≤ i → T e al w353116 ω l = 1 - al + w353116 := by
    intro l
    induction l with
    | zero => exact fun _ => w404670
    | succ l ih =>
      intro hl
      have hs := step l hl
      have hc := ih (by omega)
      have h1 : T e al w353116 ω l ≤ T e al w353116 ω l + ω l + ω (l + 1) - 2 * e := by linarith
      have h2 : (0 : ℝ) ≤ 1 - al + w353116 := by
        have := h.w658188
        have := h.w851020
        linarith
      rw [w031653 h l, min_eq_left h1, hc, max_eq_right h2]
  exact w264725 i le_rfl

theorem v472062 (i : ℕ) :
    d e al w353116 ω n i = v918804 e al w353116 ω i + 2 * w927159 e al w353116 ω i + (w034423 e al w353116 ω i - w397505 e ω i) := by
  unfold d w295574 w848998 p
  ring

theorem w046430 {T κ τ Δ al w353116 g : ℝ} (hτ : τ = T - κ)
    (hκ : (al - w353116 < T ∧ κ = T) ∨ (T ≤ al - w353116 ∧ κ = min T w353116))
    (w647932 : 0 ≤ Δ) (w913610 : Δ ≤ g) (hg : g = max (2 * al - 1 - 2 * w353116) 0)
    (hT : T ≤ 1 - al + w353116) (w209604 : 0 < Δ → T = 1 - al + w353116) (hd : τ + 2 * κ + Δ ≤ 1) (w789970 : al ≤ 1) :
    max (2 * min (τ + 2 * κ + Δ) al - (τ + 2 * κ + Δ) - 2 * w353116) 0 = τ + Δ ∧
      (0 < τ → κ = w353116 ∧ τ + 2 * κ + Δ ≤ al) := by
  rcases hκ with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have w551961 : τ = 0 := by
      rw [hτ, hk]
      ring
    have w101753 : g ≤ 0 := by
      rw [hg]
      exact max_le (by linarith) le_rfl
    have w398841 : Δ = 0 := by linarith
    have hm := min_le_right (τ + 2 * κ + Δ) al
    refine ⟨(max_eq_right ?_).trans ?_, fun ht => absurd ht (by rw [w551961]; exact lt_irrefl 0)⟩
    · linarith
    · linarith
  · rcases le_or_gt T w353116 with w337249 | w337249
    · have hk' : κ = T := by rw [hk, min_eq_left w337249]
      have w551961 : τ = 0 := by
        rw [hτ, hk']
        ring
      have w650311 : τ + 2 * κ + Δ ≤ al := by
        rcases w647932.lt_or_eq with hp | hz
        · have := w209604 hp
          linarith
        · rw [w551961, hk', ← hz]
          linarith
      rw [min_eq_left w650311]
      refine ⟨?_, fun ht => absurd ht (by rw [w551961]; exact lt_irrefl 0)⟩
      rcases w647932.lt_or_eq with hp | hz
      · have := w209604 hp
        refine (max_eq_left ?_).trans ?_
        · linarith
        · linarith
      · refine (max_eq_right ?_).trans ?_
        · linarith
        · linarith
    · have hk' : κ = w353116 := by rw [hk, min_eq_right w337249.le]
      have w650311 : τ + 2 * κ + Δ  ≤ al := by
        rcases w647932.lt_or_eq with hp | hz
        · have h1 := w209604 hp
          have h2 : g = 2 * al      - 1 - 2 * w353116 := by
            rw [hg]
            exact max_eq_left (by   linarith)
          rw [hτ, hk']
          linarith
        · rw [hτ, hk', ← hz]
          linarith
      rw [min_eq_left w650311]
      refine ⟨(max_eq_left ?_).trans ?_, fun _ => ⟨hk', w650311⟩⟩
      · rw [hτ, hk']
        linarith
      · rw [hτ, hk']
        ring

theorem w481112 (h : v724991 e al w353116 ω n i₀) (i : ℕ) (hd : d e al w353116 ω n i ≤ 1) :
    max (2 * min (d e al w353116 ω n i) al - d e al w353116 ω n i - 2 * w353116) 0 =
        v918804 e al w353116 ω i + (w034423 e al w353116 ω i - w397505 e ω i) ∧
      (0 < v918804 e al w353116 ω i → w927159 e al w353116 ω i = w353116 ∧ d e al w353116 ω n i ≤ al) := by
  rw [v472062] at hd ⊢
  have hκ : (al - w353116 < T e al w353116 ω i ∧ w927159 e al w353116 ω i = T e al w353116 ω i) ∨
      (T e al w353116 ω i ≤ al - w353116 ∧ w927159 e al w353116 ω i = min (T e al w353116 ω i) w353116) := by
    unfold w927159
    split_ifs with hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨not_lt.mp hc, rfl⟩
  have hT : T e al w353116 ω i ≤ 1 - al + w353116 := by
    have := w935568 h i
    have := le_max_left (w868153 al w353116) 0
    unfold w868153 at *
    linarith
  exact w046430 rfl hκ (sub_nonneg.mpr (w213000 h i).1) (w024791 h i).1 rfl hT
    (fun hp => (w662145 h i (by linarith)).2) hd h.w658188

end w892404

end w883580.w579144
