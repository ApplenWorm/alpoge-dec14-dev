module
public import P.M60616
public import P.M25378
public import P.M18843
public import P.M96835
public import P.M81303
public import P.M36691

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

variable {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽}

theorem w096705 (v : w877358 (M.Sub Unit)) (ib : w621864 M v.T)
    (hib : ∀ S : M.Sub Unit, ib.w199037 S = v.w199037 S) {P : ℕ} (hP : P.Prime) (w552858 : v.T.v001542 P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.tow738040.X) (hx : v.w907786 x = 0) {φ : ℝ} (hxb : v.T.v992012 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : w569116 M) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.v892529 (((v₀ + P * j : ℤ) : 𝔽), 1)) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.v892529 (((v₁ + P * j : ℤ) : 𝔽), 1)) x +
        2 ^ (K - 1) * (4 * (K + 1) * h.v201174) := by
  classical
  have hxL : x.pt.1 ∈ v.T.L Unit := x.pt.2
  have w961853 : v.T.tow738040.w907786 x.pt.1 = 0 := hx
  have w424931 : ∀ (p : 𝔽 × 𝔽) (a : ℝ), (h.v892529 p).step a = (h.step a).v892529 p := fun p a =>
    w023178.w120855 _ a
  have hfin : ∀ p : 𝔽 × 𝔽, (Set.range (h.v892529 p).step).Finite := fun p =>
    (h.fin.image fun B => B.v892529 p).subset (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h.step a, ⟨a, rfl⟩, (w424931 p a).symm⟩)
  have w029106 : v.T.w605439 (v.w199037 ⊥) x.pt.1 = 0 := by
    rw [w877358.w422231]
    exact v556251.w753899 hxL
  have w860469 : v.T.w605439 (v.w199037 ⊤) x.pt.1 = 0 := by
    rw [w877358.w557385]
    have h4 := v556251.w034898 (ι := Unit) hxL
    rw [v556251.w972527] at h4
    rw [h4, w961853]
    simp
  have hint : ∀ p : 𝔽 × 𝔽, MeasureTheory.Integrable fun a => v.T.w605439 (v.w199037 ((h.v892529 p).step a)) x.pt.1 :=
    fun p => by
      have h5 := w925553.w591381 (f := fun S => v.T.w605439 (v.w199037 S) x.pt.1) w029106 (hfin p)
      simpa [w860469] using h5
  have w155652 : ∀ p : 𝔽 × 𝔽, v.b (h.v892529 p) x = ∫ a, v.T.w605439 (v.w199037 ((h.v892529 p).step a)) x.pt.1 := fun p =>
    v.w832949 _ (hfin p) x hx
  have w167635 : ∀ a : ℝ,
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.w605439 (v.w199037 ((h.v892529 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 ≤
        ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.w605439 (v.w199037 ((h.v892529 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 +
          2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).v201174 := by
    intro a
    obtain ⟨G, -, hGf, -, w779249⟩ := w069664 (h.step a) (h.deg a)
    have w911673 := w465843 ib G hP w552858 hK hxL hxb hφ v₀ v₁
    simp only [hGf, hib, w779249] at w911673
    simp only [w424931]
    have e : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * (h.step a).v201174) =
        2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).v201174 := by ring
    linarith
  have hI0 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₀ + P * j : ℤ) : 𝔽), 1))
  have hI1 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₁ + P * j : ℤ) : 𝔽), 1))
  have hD := (w904492.w912438.w089183 h).const_mul ((2 : ℝ) ^ (K - 1) * (4 * (K + 1)))
  have I := MeasureTheory.integral_mono hI0 (hI1.add hD) (fun a => w167635 a)
  simp only [Pi.add_apply] at I
  rw [MeasureTheory.integral_add hI1 hD, MeasureTheory.integral_finset_sum _ (fun j _ => hint _),
    MeasureTheory.integral_finset_sum _ (fun j _ => hint _), MeasureTheory.integral_const_mul] at I
  have e0 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.v892529 (((v₀ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.w605439 (v.w199037 ((h.v892529 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => w155652 _
  have e1 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.v892529 (((v₁ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.w605439 (v.w199037 ((h.v892529 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => w155652 _
  have w375690 : h.v201174 = ∫ a, (h.step a).v201174 := rfl
  have e2 : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * h.v201174) =
      2 ^ (K - 1) * (4 * (K + 1)) * ∫ a, (h.step a).v201174 := by rw [w375690]; ring
  rw [e0, e1]
  linarith

theorem w974496 (v : w877358 (M.Sub Unit)) (ib : w621864 M v.T)
    (hib : ∀ S : M.Sub Unit, ib.w199037 S = v.w199037 S) {P : ℕ} (hP : P.Prime) (w552858 : v.T.v001542 P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.tow738040.X) (hx : v.w907786 x = 0) {φ : ℝ} (hxb : v.T.v992012 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : w569116 M) (v₀ v₁ : ℤ) :
    ∃ j₀ : ℕ, j₀ < 2 ^ (K - 1) ∧ ∃ j₁ : ℕ, j₁ < 2 ^ (K - 1) ∧
      v.b (h.v892529 (((v₀ + P * j₀ : ℤ) : 𝔽), 1)) x ≤
        v.b (h.v892529 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.v201174 := by
  classical
  have hs := w096705 v ib hib hP w552858 hK x hx hxb hφ h v₀ v₁
  have w713276 : (Finset.range (2 ^ (K - 1))).Nonempty := ⟨0, Finset.mem_range.2 (by positivity)⟩
  obtain ⟨j₀, w095346, h₀⟩ := Finset.exists_min_image _
    (fun j : ℕ => v.b (h.v892529 (((v₀ + P * j : ℤ) : 𝔽), 1)) x) w713276
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_max_image _
    (fun j : ℕ => v.b (h.v892529 (((v₁ + P * j : ℤ) : 𝔽), 1)) x) w713276
  refine ⟨j₀, Finset.mem_range.1 w095346, j₁, Finset.mem_range.1 hj₁, ?_⟩
  have w702372 := Finset.card_nsmul_le_sum _ _ _ h₀
  have l1 := Finset.sum_le_card_nsmul _ _ _ h₁
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at w702372 l1
  have w513829 : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_contra hc
  push_neg at hc
  have h7 := mul_lt_mul_of_pos_left hc w513829
  have e : (2 : ℝ) ^ (K - 1) * (v.b (h.v892529 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.v201174) =
      2 ^ (K - 1) * v.b (h.v892529 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 2 ^ (K - 1) * (4 * (K + 1) * h.v201174) :=
    mul_add _ _ _
  linarith

end w883580.Field.w682013
