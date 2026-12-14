import P.M15213
import P.M67213
import P.M63233

noncomputable section

namespace w439130.v917244

open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w564828.v879065 NumberField Height Module w351061
open Fintype (card)

namespace w306963

theorem v044035 (w239323 : w735649) {G G' : ℕ → ℕ} (hL : Lift G G') (hQ : w332159 G)
    (hT : w428179 G) {g : ℕ} {ι κ μ ν F : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    [Field F] [NumberField F] (D : v999155 ι κ μ ν F) (hcard : card ι + card κ + card μ + card ν ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ v992012 g (D.p j k))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i) ∧ v992012 g (D.f i).1 ∧
      v992012 g (D.f i).2)
    (w795580 : finrank ℚ F ≤ g) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) :
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → v992012 g r → aeval D.y r = 0 →
        v680926 D.y v r = 0) ∧
      ((∃ a b, v a * D.y b ≠ D.y a * v b) ∨ logHeight D.y ≤ G' g) ∧
      (∀ i, aeval D.y (D.f i).2 ≠ 0 → v680926 D.y v (D.f i).1 * aeval D.y (D.f i).2 ≠
          aeval D.y (D.f i).1 * v680926 D.y v (D.f i).2 ∨
        ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G' g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (w564015 w D.y v (b w) (fun j => D.p j (k w j)) D.e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
              w874488.w370835 w) + Real.log |(discr F : ℝ)| + logHeight D.y / (g + 1) + G' g := by
  obtain ⟨w417284, w256002, w974577, w400701, w389718⟩ := w483221 hL g
  set g' := (g + 1) ^ 5 * G g with hg'
  have hι : card ι ≤ g := by omega
  have hg1 : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨D.b₀⟩) hι
  have hgg' : g ≤ g' := (Nat.le_succ g).trans w256002
  have hom := D.v829917 (fun j k => (hp j k).1) fun i => ⟨(hf i).1, (hf i).2.1⟩
  have hpb : ∀ i, v992012 g (D.f i).1 ∧ v992012 g (D.f i).2 := fun i => ⟨(hf i).2.2.1, (hf i).2.2.2⟩
  have hrel : ∀ l, v992012 g' (D.rel l) := fun l => w586498 w256002 (D.w906769 hg1 hp hpb l)
  have w251034 : card D.T ≤ g' := (D.w293364 hcard).trans w974577
  obtain ⟨V, hV1, hV2, hV3⟩ := hT g' D.T F D.x w251034 (w795580.trans hgg') D.v750773
  have w046593 : (G g' : ℝ) ≤ G' g := by exact_mod_cast (Nat.le_succ _).trans w400701
  refine ⟨D.v V, fun r m hr hb h0 => D.w175880 V hV1 hr (w586498 hgg' hb) h0, ?_, ?_, ?_⟩
  · by_cases w713276 : ∃ a, D.v204373 V a ≠ 0
    · obtain ⟨a, ha⟩ := w713276
      left
      refine ⟨a, D.b₀, ?_⟩
      have w961853 : D.v V D.b₀ = 0 := by
        show D.y D.b₀ * D.v204373 V D.b₀ = 0
        rw [D.w263750 hom V hV1 hrel, mul_zero]
      rw [w961853, mul_zero]
      exact mul_ne_zero (mul_ne_zero D.hb₀ ha) D.hb₀
    · right
      push_neg at w713276
      have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast w795580
      have w630299 : ∀ a, logHeight₁ (D.t a) ≤ g * G g' := fun a => by
        by_cases hya : D.y a = 0
        · rw [D.w726164, hya, zero_div, logHeight₁_zero]
          positivity
        · have h := hV2 (D.v455516 a hya)
          rw [← D.w610308 V a hya, w713276 a] at h
          rcases h with h | h
          · exact absurd rfl h
          · rw [D.w877946] at h
            have w774704 : 0 ≤ ht (D.t a) := by
              unfold ht
              exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
            rw [w552735]
            calc (finrank ℚ F : ℝ) * ht (D.t a) ≤ g * ht (D.t a) := mul_le_mul_of_nonneg_right hd' w774704
              _ ≤ g * G g' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      have hsum : ∑ a, logHeight₁ (D.t a) ≤ card ι * (g * G g') := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w630299 a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        exact h
      have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
      have hfin : ((g * g * G g' : ℕ) : ℝ) ≤ G' g := by exact_mod_cast w389718
      push_cast at hfin
      rw [← D.w830381, logHeight_smul_eq_logHeight _ D.hb₀]
      refine (w936684 _).trans (hsum.trans ?_)
      calc (card ι : ℝ) * (g * G g') ≤ g * (g * G g') := mul_le_mul_of_nonneg_right hι' (by positivity)
        _ = g * g * G g' := by ring
        _ ≤ G' g := hfin
  · intro i w264240
    by_cases hi1 : aeval D.y (D.f i).1 = 0
    · right
      rw [hi1, zero_div]
      unfold ht
      rw [logHeight₁_zero, zero_div]
      positivity
    · rcases hV2 ⟨.inr (.inr i), hi1, w264240⟩ with h | h
      · left
        have htan := D.v466447 hom V hV1 hrel ⟨.inr (.inr i), hi1, w264240⟩
        intro heq
        apply h
        rw [htan]
        change (v680926 D.y (D.v V) (D.f i).1 * aeval D.y (D.f i).2 -
          aeval D.y (D.f i).1 * v680926 D.y (D.v V) (D.f i).2) / aeval D.y (D.f i).2 ^ 2 = 0
        rw [heq, sub_self, zero_div]
      · right
        change ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G g' at h
        exact h.trans w046593
  · intro b k hb hk size
    by_cases w713276 : ∃ a, D.v204373 V a ≠ 0
    · obtain ⟨hS, a', b', hle⟩ := D.w030674 w239323 hom (fun j k => (hp j k).1) V hV1 hrel hD w713276 b k hb hk
      refine ⟨hS, ?_⟩
      change ∑ w : InfinitePlace F, (w.mult : ℝ) * D.w892801 V b k w.1 +
        ∑ᶠ w : FinitePlace F, D.w892801 V b k w.1 ≤ _
      have w828013 := hV3 a' b'
      have w028269 : (G g' : ℝ) + 1 ≤ G' g := by exact_mod_cast w400701
      have hH := D.w616846 hom hQ hg1 hp hpb hι w795580
      have hN : (card D.T : ℝ) ≤ ((g : ℝ) + 1) ^ 3 := by exact_mod_cast D.w293364 hcard
      have w152520 : 0 ≤ logHeight D.y := logHeight_nonneg _
      have w048693 : (1 : ℝ) ≤ G g := by exact_mod_cast w417284
      have hA : (1 : ℝ) ≤ (g : ℝ) + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      have w671926 : ((g : ℝ) + 1) ≠ 0 := by positivity
      have hgA : (g : ℝ) ≤ (g : ℝ) + 1 := by linarith
      have w808274 : ((g' : ℕ) : ℝ) = ((g : ℝ) + 1) ^ 5 * G g := by
        rw [hg', Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have w773264 : ∑ l, logHeight₁ (D.x l) ≤ ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        refine hH.trans ?_
        have h1 : (card D.T : ℝ) * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        have h2 : ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) := by gcongr
        linarith [h1, h2, show ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) by ring]
      have he : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        rw [← add_div, div_mul_eq_mul_div, div_eq_iff w671926]
        ring
      have w399561 : 1 / ((g : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hA
      have w036682 : (∑ l, logHeight₁ (D.x l)) / ((g' : ℝ) + 1) ≤ logHeight D.y / ((g : ℝ) + 1) + 1 := by
        rw [div_le_iff₀ (by positivity), w808274]
        have h3 : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) ≤
            (logHeight D.y / ((g : ℝ) + 1) + 1) * (((g : ℝ) + 1) ^ 5 * G g + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      linarith
    · push_neg at w713276
      have w573381 : D.v V = 0 := funext fun a => by
        show D.y D.b₀ * D.v204373 V a = 0
        rw [w713276 a, mul_zero]
      have w240261 : ∀ w : AbsoluteValue F ℝ, size w = 0 := fun w => by
        show Real.log (w564015 w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e) = 0
        rw [w573381]
        simp [w564015, v680926]
      refine ⟨Set.finite_empty.subset fun w hw => (hw (w240261 w.1)).elim, ?_⟩
      simp only [w240261, mul_zero, Finset.sum_const_zero, finsum_zero, zero_add]
      have h1 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
          w874488.w370835 w := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
      have h2 : 0 ≤ Real.log |(discr F : ℝ)| :=
        Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
      have h3 : 0 ≤ logHeight D.y / ((g : ℝ) + 1) := div_nonneg (logHeight_nonneg _) (by positivity)
      have h4 : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith

end w306963

open w306963 in
theorem w831185 : w825287 := by
  intro w239323 G G' hL hQ hT g ι κ μ ν _ _ _ _ p e f n hcard hp hf F _ _ y w795580 hy hD
  obtain ⟨b₀, hb₀⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy
  exact v044035 w239323 hL hQ hT ⟨p, e, f, n, y, b₀, hb₀⟩ hcard hp hf w795580 hD

end w439130.v917244
