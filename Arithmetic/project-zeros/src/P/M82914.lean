module
public import P.M18644
public import P.M23717
public import P.M39789
public import P.M05742
public import P.M34526

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def w398806 (U : Set ℝ) (a : w228079 r) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → v617641) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then w497057 S n (v993865 r n (w868153 U)) Z (ℓ v) else w497057 S n a Z (ℓ v)

open Classical in
theorem w120711 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ v383305 p) {lam : ℝ≥0} (w209808 : v364617 p (w868153 U) lam) {a : w228079 r} (ha : w192414 n a)
    (haI : w948984 p a) (w535100 : w118923 p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) (s : OnePoint (ZMod p)) :
    v812354 p (insert v₁ (insert v₂ K)) (w398806 S U a Z v₁ v₂ ℓ) s =
      (K.card : ℝ≥0) • w497057 S n a Z (ℓ s) ⊞₂ w085783 S n (w978905 r n (w868153 U)) Z 0 := by
  set A := w497057 S n a Z (ℓ s) with hA
  set V := w085783 S n (w978905 r n (w868153 U)) Z 0 with hV
  set κ : ℝ≥0 := (K.card : ℝ≥0) with hκ
  have w495827 : (κ : ℝ) = K.card := by simp [hκ]
  have w254702 : ∀ u : v617641, w225675 (w497057 S n a Z u) = w225675 A := by
    intro u
    have h1 := w157749 S ha ha w512847 u
    have h2 := w157749 S ha ha w512847 (ℓ s)
    rw [w206583] at h1 h2
    exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).mp (h1.trans h2.symm)
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hd : dist (v812354 p (insert v₁ (insert v₂ K)) (w398806 S U a Z v₁ v₂ ℓ) s) V ≤ (κ : ℝ) * w225675 A := by
    have hP := w026712.w384912 S hW hn w512847 hUo hUI w209808 h₁₂ h₁ h₂ ℓ hℓ s
    rw [← hV] at hP
    rw [← hP]
    refine (w357961.w080701.w714229.w928192 _ _).trans ?_
    rw [Finset.sum_insert hm₁, Finset.sum_insert h₂]
    have e1 : dist (w398806 S U a Z v₁ v₂ ℓ v₁) (w026712.w360472 S U Z v₁ v₂ ℓ v₁) = 0 := by
      simp [w398806, w026712.w360472]
    have e2 : dist (w398806 S U a Z v₁ v₂ ℓ v₂) (w026712.w360472 S U Z v₁ v₂ ℓ v₂) = 0 := by
      simp [w398806, w026712.w360472]
    have w694113 : ∑ v ∈ K, dist (w398806 S U a Z v₁ v₂ ℓ v) (w026712.w360472 S U Z v₁ v₂ ℓ v) =
        ∑ _v ∈ K, w225675 A := by
      refine Finset.sum_congr rfl fun v w573381 => ?_
      have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ w573381)
      have w291978 : v ≠ v₂ := fun e => h₂ (e ▸ w573381)
      simp only [w398806, w026712.w360472, hv1, w291978, or_self, if_false]
      exact w254702 (ℓ v)
    rw [e1, e2, w694113, Finset.sum_const, nsmul_eq_mul, w495827]
    simp
  have w800715 : (K.card : ℝ) * w225675 A ^ 2 + w530770 V A ≤
      w530770 (v812354 p (insert v₁ (insert v₂ K)) (w398806 S U a Z v₁ v₂ ℓ) s) A :=
    w026712.w671449 S hW hn w512847 hUo hUI w209808 ha haI w535100 haU h₁₂ h₁ h₂ ℓ hℓ s
  set h := v812354 p (insert v₁ (insert v₂ K)) (w398806 S U a Z v₁ v₂ ℓ) s with hh
  have w797454 : (κ : ℝ) * w530770 h A + w530770 h V ≤ w530770 h (κ • A ⊞₂ V) := by
    have h1 := w903466.w828581 h (κ • A) V
    have e : w530770 h (κ • A) = κ * w530770 h A := by
      have h2 := w903466.w335579 1 κ h A
      rwa [one_smul, NNReal.coe_one, one_mul] at h2
    linarith
  have w030833 : w530770 (κ • A) V = κ * w530770 A V := by
    have h2 := w903466.w335579 κ 1 A V
    rwa [one_smul, NNReal.coe_one, mul_one] at h2
  have w846473 : dist h V ^ 2 ≤ ((κ : ℝ) * w225675 A) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [w903466.v758105] at w846473
  have hc := w903466.w044525 V A
  have w336326 : (0 : ℝ) ≤ κ := κ.2
  have hmul := mul_le_mul_of_nonneg_left w800715 w336326
  have hsq : dist h (κ • A ⊞₂ V) ^ 2 ≤ 0 := by
    rw [w903466.v758105, w903466.w909958, w903466.w889675, w030833]
    rw [w495827] at w797454 w846473 hmul ⊢
    nlinarith
  have hle : dist h (κ • A ⊞₂ V) ≤ 0 := by nlinarith [dist_nonneg (x := h) (y := κ • A ⊞₂ V)]
  exact dist_le_zero.mp hle

end w920300.w047857
