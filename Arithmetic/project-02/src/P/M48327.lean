import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712 v405171)

namespace w346647

variable {A : v166225} {n : ℕ}

theorem w590140 {S : v501792 A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → v936915}
    {p p' : ℝ} (h : S.w889322 Z p) (hp : p ≤ p') : S.w889322 Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem v540846 (K : v479324 A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem w262372 {K : v479324 A n} (h : K.w306008) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.w794754 - K.w922789) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.w794754 - K.w922789)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.w189020 (i := 60) (j := 80) (by norm_num), h.w654653 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.w794754 - K.w922789) * 4 = 8 * c * Real.exp (n * K.S.w794754 - K.w922789) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.w794754 - K.w922789) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789) := by ring
    _ ≤ K.π := h.w987722.2

theorem w810261 {K : v479324 A n} (h : K.w306008) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.w922789) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.w794754 := mul_nonneg (Nat.cast_nonneg n) h.w846178.2.1
  have he : Real.exp (-K.w922789) ≤ Real.exp (n * K.S.w794754 - K.w922789) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.w922789)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.w189020 (i := 35) (j := 80) (by norm_num), h.w654653 35]
  rw [le_div_iff₀ (h.w654653 20)]
  calc 2 * c * Real.exp (-K.w922789) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.w794754 - K.w922789) * (K.Q : ℝ) ^ 20 := by
          have := h.w654653 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789) := by ring
    _ ≤ K.π := h.w987722.2

theorem w029588 {K : v479324 A n} (h : K.w306008) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.w987722.1.le (by norm_num)
    (by linarith [h.w189020 (i := 0) (j := 20) (by norm_num)])

end w346647

open w346647 in
theorem w167491 : w146826 := by
  intro hB A n K hK
  have w887369 : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → v936915) (z : 𝒜 → ℝ) (i : ℕ),
      w931289 Z z 0 → (∀ α, K.w922789 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.w889322 Z (i * K.π) ∧ K.S.w889322 Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i w512847 hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := w590140 ((hB Z z K.w922789 w512847).1 K.S hz) (w262372 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨w590140 h4 ?_, h4⟩
    nlinarith [hK.w987722.1]
  refine ⟨w887369, ?_⟩
  intro σ _ _ Z z w512847 hσ
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [v540846]
    push_cast
    gcongr
    exact_mod_cast hσ
  suffices w381272 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), v405171 top bot → (∀ β, K.w922789 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.w922789) ≤ Real.exp (z (top β) - K.v187697 I)) →
      ∃ g : w354531, w932892 (w060389 g Z) (v987712 (w759218 top bot c) Z) (K.π / (K.Q : ℝ) ^ 20) by
    refine ⟨fun _ i hi => (w887369 Z (K.v687841 z) i w512847 (fun _ => le_max_left _ _) ?_ hi).1, fun α γ u hαγ hγ hu => ?_,
      fun top bot c hs hz hc => (w381272 top bot c hs hz hc).imp fun _ hg => hg.trans (w029588 hK)⟩
    · rw [v540846]
      exact Nat.mul_le_mul_right _ (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.w118401]) (by norm_num)))
    · have he : w759218 (fun _ : Unit => α) (fun _ => γ) (fun _ => (Pi.single ∅ u : K.C → ℤ)) = w812860 (w137006 α γ u) := by
        funext v ⟨a, I⟩
        by_cases hI : I = ∅ <;> by_cases hl : a = α <;> simp [w759218, w812860, w137006, hI, hl, eq_comm (a := α)]
      refine he ▸ w381272 _ _ _ ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩ (fun _ => hγ) fun _ I => ?_
      by_cases hI : I = ∅
      · simpa [hI, v479324.v187697] using hu
      · simpa [hI] using (Real.exp_pos _).le
  · intro B _ top bot c hs hz hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have w578199 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have w700477 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.v687841 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.v687841 z l - K.w922789) := by
      intro v w573381 l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := w573381 (bot β₀, ∅)
        have hcb := hc β₀ l.2
        rw [show K.v687841 z (bot β₀, ∅) = z (bot β₀) by simp [v479324.v687841, v479324.v187697, hz β₀]] at hb
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀)) := by gcongr
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + K.w922789) * Real.exp (-K.w922789) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right]
          _ ≤ Real.exp (z (top β₀) - K.v187697 l.2) * Real.exp (-K.w922789) := by gcongr
          _ ≤ Real.exp (K.v687841 z l - K.w922789) := by
              rw [← Real.exp_add, h₀]
              exact Real.exp_le_exp.2 (sub_le_sub_right (le_max_right _ _) _)
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.v687841 z) K.w922789 w512847).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) w578199
      (fun v l hl => hnone v l hl) w700477
    exact ⟨g, hg.trans (w810261 hK hcard)⟩

end w439130.w906888.w682013.v992012
