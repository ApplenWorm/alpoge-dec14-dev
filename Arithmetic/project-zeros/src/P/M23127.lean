module

public import P.M91504
public import P.M36560
public import P.M75811
public import P.M72875

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w257973 {E : w541013 L} {m r : ℕ} {δ δ' : ℝ} {a : w354910 L} (hδ : δ ≤ δ')
    (h : E.w267190 m r δ a) : E.w267190 m r δ' a :=
  fun hs X H w311048 => (h hs X H w311048).trans hδ

private theorem w602048 {E : w541013 L} {m r q : ℕ} (h : E.v886155 m r q) : E.v886155 m r E.top := by
  have hq : q ≤ E.top := by
    rcases h.2.2 with h3 | h3
    · have w053036 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      exact le_trans (Nat.le_mul_of_pos_right q w053036) h3
    · exact h3.le
  exact ⟨h.1.trans (by exact_mod_cast hq), h.2.1.trans hq, Or.inr rfl⟩

private theorem w278965 {Z : ℝ} (w512847 : 1 ≤ Z) {k k' : ℕ} (h : k ≤ k') : (Z ^ k')⁻¹ ≤ (Z ^ k)⁻¹ :=
  inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos w512847) _) (pow_le_pow_right₀ w512847 h)

theorem v169328 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.w267190 m r (E.Z ^ k')⁻¹ a → E.w328791 m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨c₁, h₁⟩ := w714452.w499761 (L := L) (k + 3)
  obtain ⟨k₂, c₂, h₂⟩ := w714452.w858673 (L := L) (k + 3)
  refine ⟨max k₂ (k + 3), max c₁ c₂, ?_⟩
  intro E hE m r a hm w677183 hmn ha hr hT q q' _ _ X X' hq hq' hX hX' hres
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hτ : 0 < E.sc.τ := E.sc.w282656
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hT₂ : E.w267190 m r (E.Z ^ k₂)⁻¹ a :=
    w257973 (w278965 w081952 (le_max_left _ _)) hT
  have hT₃ : E.w267190 m r ε a := w257973 (w278965 w081952 (le_max_right _ _)) hT
  have lift : ∀ (q₀ : ℕ) [NeZero q₀] (X₀ : w131897 → w778835 E.w.D q₀), E.v886155 m r q₀ → w369767 X₀ →
      ∃ Y : w131897 → w778835 E.w.D E.top, w369767 Y ∧ v780494 (fun o => E.v163401 r Y o ≠ E.v163401 r X₀ o) ≤ E.sc.τ / 16 ∧
        dist (E.v153280 a q₀ X₀) (E.v153280 a E.top Y) ≤ ε := by
    intro q₀ _ X₀ hq₀ w640087
    rcases hq₀.2.2 with hqt | hqt
    · exact h₂ E (hE.mono (le_max_right _ _)) m r a hm w677183 hmn ha hr hT₂ q₀ X₀ hq₀ hqt w640087
    · subst hqt
      refine ⟨X₀, w640087, ?_, ?_⟩
      · rw [w181844.w206529 (fun o h => h rfl)]
        positivity
      · exact le_of_eq_of_le (dist_eq_zero.mpr rfl) hε0
  obtain ⟨Y, hY, w939600, w948063⟩ := lift q X hq hX
  obtain ⟨Y', hY', w720258, w765714⟩ := lift q' X' hq' hX'
  have w222448 : v780494 (fun o => E.v163401 r Y o ≠ E.v163401 r Y' o) ≤ E.sc.τ / 4 := by
    have h12 : v780494 (fun o => E.v163401 r Y o ≠ E.v163401 r X' o) ≤ E.sc.τ / 16 + E.sc.τ / 8 :=
      w181844.w268309 w939600 hres (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2)))
    have w578075 : v780494 (fun o => E.v163401 r Y o ≠ E.v163401 r Y' o) ≤ (E.sc.τ / 16 + E.sc.τ / 8) + E.sc.τ / 16 :=
      w181844.w268309 h12 w720258 (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2).symm))
    linarith
  have hmid := h₁ E (hE.mono (le_max_left _ _)) m r a hm w677183 hmn ha hr (w602048 hq) ε hT₃ Y Y' hY hY' w222448
  have w806963 : 5 * ε ≤ (E.Z ^ k)⁻¹ := by
    have w934531 : (5 : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by norm_num) (le_trans E.w472339 (le_self_pow₀ w081952 (by norm_num)))
    have hpos : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos w081952) _
    rw [hε, pow_add, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    calc (E.Z ^ k)⁻¹ * (5 * (E.Z ^ 3)⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  calc dist (E.v153280 a q X) (E.v153280 a q' X')
      ≤ dist (E.v153280 a q X) (E.v153280 a E.top Y) + dist (E.v153280 a E.top Y) (E.v153280 a E.top Y') +
          dist (E.v153280 a E.top Y') (E.v153280 a q' X') := dist_triangle4 _ _ _ _
    _ ≤ ε + (2 * ε + ε) + ε := by
          rw [dist_comm (E.v153280 a E.top Y')]
          gcongr
    _ = 5 * ε := by ring
    _ ≤ (E.Z ^ k)⁻¹ := w806963

end w920300.w541013

end
