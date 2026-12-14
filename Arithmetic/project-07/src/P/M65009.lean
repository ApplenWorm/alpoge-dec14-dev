module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w400656
open MvPolynomial

theorem w603883 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.floor_le hy
  have h4 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_sub_lt_iff]
  constructor <;> linarith

theorem w815878 {p q t₀ l : ℝ} (hl : 0 < l) (hp : t₀ ≤ p) (hq : t₀ ≤ q)
    (h : ⌊(p - t₀) / l⌋₊ = ⌊(q - t₀) / l⌋₊) : |p - q| ≤ l := by
  have hlt := w603883 (div_nonneg (sub_nonneg.2 hp) hl.le)
    (div_nonneg (sub_nonneg.2 hq) hl.le) h
  have e : p - q = l * ((p - t₀) / l - (q - t₀) / l) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos hl]
  calc l * |(p - t₀) / l - (q - t₀) / l| ≤ l * 1 := by gcongr
    _ = l := mul_one l

theorem w280391 (a w954241 : ℝ)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ w954241 * (1 + l * (w + w))) : 0 ≤ w954241 := by
  have h := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
  simpa using h

theorem w189893 (a a' b b' w954241 : ℝ) (ha : a' ≠ a)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ w954241 * (1 + l * (w + w)))
    (S : Finset (ℤ × ℤ)) (l w : ℝ) (hw : 0 ≤ w)
    (hS : ∀ z ∈ S, ∀ z' ∈ S,
      |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤ w ∧
        |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ l) :
    (S.card : ℝ) ≤ w954241 * (1 + max 1 ((l + w) / |a' - a|) * (w + w)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have w784561 := w280391 a w954241 hR
    have hM : 0 ≤ max 1 ((l + w) / |a' - a|) := le_trans zero_le_one (le_max_left _ _)
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg w784561 (add_nonneg zero_le_one (mul_nonneg hM (by linarith)))
  refine hR (b + ((z₀.1 : ℝ) - a * z₀.2 - b)) z₀.2 w _ S hw (le_max_left _ _) ?_
  intro z hz
  obtain ⟨h1, h2⟩ := hS z hz z₀ hz₀
  constructor
  · have e : (z.1 : ℝ) - a * z.2 - (b + ((z₀.1 : ℝ) - a * z₀.2 - b)) =
        ((z.1 : ℝ) - a * z.2 - b) - ((z₀.1 : ℝ) - a * z₀.2 - b) := by ring
    rw [e]
    exact h1
  · refine le_max_of_le_right ?_
    have hpos : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr ha)
    rw [le_div_iff₀ hpos, ← abs_mul]
    have e : ((z.2 : ℝ) - z₀.2) * (a' - a) =
        (((z.1 : ℝ) - a * z.2 - b) - ((z₀.1 : ℝ) - a * z₀.2 - b)) -
          (((z.1 : ℝ) - a' * z.2 - b') - ((z₀.1 : ℝ) - a' * z₀.2 - b')) := by ring
    rw [e]
    obtain ⟨w984677, h1b⟩ := abs_le.mp h1
    obtain ⟨w536068, h2b⟩ := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith
theorem w659226 (a a' b b' w954241 : ℝ) (ha : a' ≠ a)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ w954241 * (1 + l * (w + w)))
    (T : Finset (ℤ × ℤ)) (t₀ L l w : ℝ) (hl : 0 < l) (hw : 0 ≤ w) (hL : 0 ≤ L)
    (ht : ∀ z ∈ T, t₀ ≤ (z.1 : ℝ) - a' * z.2 - b' ∧ (z.1 : ℝ) - a' * z.2 - b' ≤ t₀ + L)
    (hs : ∀ z ∈ T, ∀ z' ∈ T,
      |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ l →
        |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤ w) :
    (T.card : ℝ) ≤ (L / l + 1) * (w954241 * (1 + max 1 ((l + w) / |a' - a|) * (w + w))) := by
  classical
  set j : ℤ × ℤ → ℕ := fun z => ⌊((z.1 : ℝ) - a' * z.2 - b' - t₀) / l⌋₊
  have w428092 : ∀ z ∈ T, j z ∈ Finset.range (⌊L / l⌋₊ + 1) := by
    intro z hz
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    gcongr
    linarith [(ht z hz).2]
  have w784561 := w280391 a w954241 hR
  have hM : 0 ≤ max 1 ((l + w) / |a' - a|) := le_trans zero_le_one (le_max_left _ _)
  have hB : 0 ≤ w954241 * (1 + max 1 ((l + w) / |a' - a|) * (w + w)) :=
    mul_nonneg w784561 (add_nonneg zero_le_one (mul_nonneg hM (by linarith)))
  have w423081 : ∀ k ∈ Finset.range (⌊L / l⌋₊ + 1),
      (((T.filter (fun z => j z = k)).card : ℕ) : ℝ) ≤
        w954241 * (1 + max 1 ((l + w) / |a' - a|) * (w + w)) := by
    intro k _
    refine w189893 a a' b b' w954241 ha hR _ l w hw ?_
    intro z hz z' hz'
    rw [Finset.mem_filter] at hz hz'
    have w326185 : |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ l :=
      w815878 hl (ht z hz.1).1 (ht z' hz'.1).1 (hz.2.trans hz'.2.symm)
    exact ⟨hs z hz.1 z' hz'.1 w326185, w326185⟩
  have hN : ((⌊L / l⌋₊ + 1 : ℕ) : ℝ) ≤ L / l + 1 := by
    push_cast
    linarith [Nat.floor_le (div_nonneg hL hl.le)]
  rw [Finset.card_eq_sum_card_fiberwise w428092, Nat.cast_sum]
  calc ∑ k ∈ Finset.range (⌊L / l⌋₊ + 1), (((T.filter (fun z => j z = k)).card : ℕ) : ℝ)
      ≤ ∑ _k ∈ Finset.range (⌊L / l⌋₊ + 1), w954241 * (1 + max 1 ((l + w) / |a' - a|) * (w + w)) :=
        Finset.sum_le_sum w423081
    _ = ((⌊L / l⌋₊ + 1 : ℕ) : ℝ) * (w954241 * (1 + max 1 ((l + w) / |a' - a|) * (w + w))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (L / l + 1) * (w954241 * (1 + max 1 ((l + w) / |a' - a|) * (w + w))) :=
        mul_le_mul_of_nonneg_right hN hB

end w400656
end w439130.v648205.w626428
