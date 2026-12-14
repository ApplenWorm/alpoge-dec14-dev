module
public import P.M85497
public import P.M51808
public import P.M38485
import P.M73820

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w124985 (e H : ℕ) : ℕ := w558655 e (w429007 e H + 1) * (e + 2) + 1

theorem w381775 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    w124985 e H ≤ w124985 e' H' := by
  unfold w124985
  gcongr
  exact w555853 he (Nat.add_le_add_right (w213507 he hH) 1)

theorem w332605 : Primrec₂ w124985 := by
  have hq : Primrec fun p : ℕ × ℕ => w429007 p.1 p.2 := w594104
  have hr : Primrec fun p : ℕ × ℕ => w558655 p.1 (w429007 p.1 p.2 + 1) :=
    w718374.comp Primrec.fst (Primrec.nat_add.comp hq (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp hr (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1)

private lemma w339166 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ w372658 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma w324144 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w134639 {F : Type} [Field F] [NumberField F] (g q : ℚ[X]) (x : F)
    (hgx : aeval x g ≠ 0) (w255491 : aeval x q ≠ 0) :
    w372658 (g * q) x ≤ w372658 g x + w166684 (aeval x q) := by
  unfold w372658 w166684
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine w981489
    (P := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x (g * q)) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1)
    (R := fun v => v.valuation F (aeval x q) < 1)
    (((w843610 x).union (w949976 hgx)).subset fun _ w573381 => w573381)
    (w949976 w255491) ?_
  rintro v (w573381 | w573381)
  · exact Or.inl (Or.inl w573381)
  · by_cases hg : v.valuation F (aeval x g) < 1
    · exact Or.inl (Or.inr hg)
    · refine Or.inr (not_le.1 fun hq => ?_)
      rw [map_mul, map_mul] at w573381
      exact (not_lt.2 (one_le_mul (not_lt.1 hg) hq)) w573381

private lemma w271023 {P : ℚ[X]} {e H : ℕ} (h : w367886 P e H) : P.natDegree ≤ e := by
  obtain ⟨m, hm0, -, hd, -⟩ := h
  rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hd

private lemma w687762 {e K : ℕ} (hK : 1 ≤ K) : w367886 1 e K := by
  refine ⟨1, one_pos, hK, by simp, fun i => ?_⟩
  by_cases hi : i = 0
  · exact ⟨1, by simpa using hK, by simp [hi]⟩
  · exact ⟨0, by simp, by simp [coeff_one, hi]⟩

theorem w264701 {f g : ℚ[X]} {e H : ℕ} (w029106 : f ≠ 0) (hgf : g ∣ f) (hf : w367886 f e H)
    (hg : w367886 g e H) {ε : ℝ} (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : -log 2 ≤ B) (h : w958199 F f ε B) : w958199 F g ε (B + w124985 e H) := by
  obtain ⟨q, rfl⟩ := hgf
  have hg0 : g ≠ 0 := left_ne_zero_of_mul w029106
  have w190203 : q ≠ 0 := right_ne_zero_of_mul w029106
  have hq : w367886 q e (w429007 e H + 1) :=
    (w551153 w029106 hg hf rfl).mono le_rfl (Nat.le_succ _)
  set R := w558655 e (w429007 e H + 1) with hR
  have hC : (w124985 e H : ℝ) = R * (e + 2) + 1 := by
    simp [w124985, hR]
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have w795580 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast w271023 hg
  have w463900 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  intro x hgx
  have hT := w339166 g x
  have h0 := w324144 x
  rw [hC]
  by_cases w255491 : aeval x q = 0
  · have hx : ht x ≤ R := w267874 w190203 hq F x w255491
    have h1 : ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ (e + 2) * R := by
      calc ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ |(g.natDegree : ℝ) - 1 - ε| * ht x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ (e + 2) * R := by
          refine mul_le_mul ?_ hx h0 (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ _)]
    nlinarith
  · have hfx : aeval x (g * q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hgx w255491
    have h1 := h x hfx
    have h2 := w134639 g q x hgx          w255491
    have h3 := w414061 F (aeval           x q) w255491
    have h4 := w451622 (isCoprime_one_right (x := q)) hq (w687762 (Nat.le_add_left _ _)) F x
    simp only [map_one, div_one, natDegree_one, Nat.zero_le, max_eq_left] at h4
    have h5 := (abs_le.1 h4).2
    rw [natDegree_mul hg0 w190203, Nat.cast_add] at h1
    nlinarith

end w387988
