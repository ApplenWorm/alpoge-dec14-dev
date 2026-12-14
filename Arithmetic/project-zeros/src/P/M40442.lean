module

public import P.M26956
public import P.M38826
public import P.M52190
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w614766

open w883580 w357961 w357961.w080701 w903466

def w192698 (c : ℕ) (s : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) : Prop :=
  w111917 c s g ∧ (g.β * s.T) ^ c ≤ s.G ∧ q₀.Prime ∧ (q₀ : ℝ) ≤ s.T ∧ l + L ≤ g.K ∧
    Real.exp (L * g.η) ≤ q₀ * (1 - 1 / s.T) ∧ m ≤ s.n ∧ w849085 m a ∧ (∀ j μ, a j μ ≤ 1) ∧ g.w616240 a ∧
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) ∧ (q₀ : ℝ) ^ m * s.T ^ c ≤ q ∧
    Real.log q ≤ s.T / 4

theorem w192698.mono {c c' : ℕ} (h : c' ≤ c) {s : w816080} {g : w566519} {q₀ l L m : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ}
    (hs : w192698 c s g q₀ l L m a q) : w192698 c' s g q₀ l L m a q := by
  obtain ⟨hR, hG, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, hq, w463900⟩ := hs
  have hT : 1 ≤ s.T := by linarith [s.w487912]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hR.2.2.2.1
  refine ⟨w111917.mono h hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hT) h).trans hG, h1, h2, h3,
    h4, h5, w911673, h7, w376869, w004267, le_trans ?_ hq, w463900⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT h) (by positivity)

def w197611 (sc : w816080) (k : ℕ) (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) :
    w816080 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := sc.w746105.trans (by linarith [sc.w487912])
  w487912 := by linarith [sc.w487912]
  w935568 := le_max_left _ _
  w126749 := by have := sc.w487912; positivity
  w174030 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.w487912]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  w282656 := sc.w282656
  w840497 := by
    have hT : 0 < sc.T := by linarith [sc.w487912]
    refine sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  w659948 := by
    have hT : 0 < sc.T := by linarith [sc.w487912]
    have w417284 : 1 ≤ sc.G := by linarith [sc.w487912]
    have he0 := sc.w126749
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by positivity
    have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
      refine max_le (by linarith) ?_
      calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w417284 (by norm_num)
        _ = sc.G := Real.rpow_one _
    have hm0 : 0 ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := le_max_of_le_left (by linarith)
    refine le_trans (pow_le_pow_left₀ (div_nonneg hm0 hpos.le) ?_ 20) sc.w659948
    rw [div_le_div_iff₀ hpos he0]
    nlinarith

theorem w699652 {x G : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ G) : x ≤ G ^ ((1 : ℝ) / 10) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
    Real.rpow_one] at h1

theorem w570484 {G : ℝ} (hG : 0 ≤ G) : (G ^ ((1 : ℝ) / 10)) ^ 10 = G := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG, show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

def w218811 (Q₀ q : ℕ) (z : ZMod Q₀ × ZMod q) : ZMod Q₀ := z.1 + (((z.2.val : ℤ)) : ZMod Q₀)

variable {w : w883580.w178017}

def w474631 {s : w816080} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.w514595 s Q₀ a) (q : ℕ) [NeZero q] :
    w889322 w (ZMod Q₀ × ZMod q) :=
  w889322.w883630
    (w889322.v663963 J₀.tow223076.tow889322 (w218811 Q₀ q) fun Z w512847 =>
      (show w369767 (v908891 (fun o => (Z o).1) fun o => (Z o).2) from w512847).w153800 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₀)) |>.v206528)
    (w889322.v663963 (w889322.w780036 1) Prod.fst fun Z w512847 =>
      (show w369767 (v908891 (fun o => (Z o).1) fun o => (Z o).2) from w512847).v206528)

theorem w144021 {s : w816080} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.w514595 s Q₀ a) (q : ℕ) [NeZero q]
    (B₀ : w131897 → ZMod Q₀) (X : w131897 → ZMod q) :
    (w474631 J₀ q).Y (v908891 B₀ X) = J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀ := by
  simp only [w474631, w889322.w883630, w889322.v663963, w889322.w780036, one_smul]
  rfl

end w920300.w614766
