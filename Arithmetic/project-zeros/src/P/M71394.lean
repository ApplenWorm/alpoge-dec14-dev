module
public import P.M39853

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w925054
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {r n : ℕ}
variable (S : w911996 D) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} {σ : w228079 r}

theorem w413137 (w512847 : w369767 Z) (hσ : w192414 n σ) {J' : Type} {w580876 : J' → w228079 r} {δ' : ℝ}
    (c : w311222 S n σ Z w580876 δ') {t : ℝ≥0} (w271445 : J') (hj0 : w580876 w271445 = t • σ) (w795788 : w192414 n (t • σ))
    (w949199 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal)
    {g : ℝ} (w453817 : 0 < g) (w733085 : (t : ℝ) = g⁻¹) {A : ℝ} (w671926 : 0 ≤ A)
    (hnA : ∀ v : v617641, w225675 (w497057 S n σ Z v) = A) (w604623 : 0 < δ') (w059560 : δ' ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (w104883 : δ' * (2 * g / p + 2 * g + 2 * A + 1) ≤ δ ^ 2) (u : W.M.F) :
    (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, w530770 u (w085783 S n σ Z v) -
        w225675 u * (√(2 * g * w852782 p n σ / p) + δ) ≤ w530770 (w628217.w220534 _ u) c.η := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set η := c.η with hη
  set w314287 : Finset (OnePoint (ZMod p)) :=
    Finset.univ.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩ with w595136
  set z0 : OnePoint (ZMod p) → W.M.F :=
    fun w => OnePoint.elim w 0 (fun x => t • w497057 S n σ Z (some (x.val : ℤ))) with w333658
  have hinj : Function.Injective (v343061 (K := w702044 p) p) := (v343061 (K := w702044 p) p).injective
  set N' : Finset (OnePoint (w702044 p)) := w314287.map (v343061 (K := w702044 p) p) with hN'
  set z' : OnePoint (w702044 p) → W.M.F := fun w => z0 (Function.invFun (v343061 (K := w702044 p) p) w) with hz'
  have w401818 : ∀ F : OnePoint (w702044 p) → ℝ,
      ∑ w ∈ N', F w = ∑ x : ZMod p, F (v343061 (K := w702044 p) p (x : OnePoint (ZMod p))) := fun F => by
    simp only [hN', w595136, Finset.sum_map, Function.Embedding.coeFn_mk]
  have w844456 : ∀ x : ZMod p, z' (v343061 (K := w702044 p) p (x : OnePoint (ZMod p))) =
      t • w497057 S n σ Z (some (x.val : ℤ)) := fun x => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj]
    rfl
  have w394419 : ∀ x : ZMod p, v617641.v500975 p (some (x.val : ℤ)) = (x : OnePoint (ZMod p)) := fun x => by
    simp only [v617641.v500975, Int.cast_natCast, ZMod.natCast_zmod_val]
  have w156420 : w183652 p n (t • σ) σ = t * A ^ 2 := by
    rw [← w157749 S w795788 hσ w512847 (some 0), w802653 S hσ t w512847, w126598, w206583, hnA]
  have w925635 : ∀ x : ZMod p, (t : ℝ) * A ^ 2 - δ' ≤
      w628217.v748064 (v343061 (K := w702044 p) p (x : OnePoint (ZMod p))) (t • w497057 S n σ Z (some (x.val : ℤ))) η := by
    intro x
    have h1 := c.con w271445 (by rw [hj0]; exact w949199) (some (x.val : ℤ))
      (fun h => absurd h (Option.some_ne_none _))
    rw [hj0, w394419, w802653 S hσ t w512847, w156420] at h1
    exact h1
  have w498103 : (p : ℝ) * ((t : ℝ) * A ^ 2 - δ') - η.v201174 ≤ w628217.w943908 N' z' η := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun x _ => w925635 x
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hD : w628217.w943908 N' z' η = ∑ x : ZMod p, w628217.v748064 (v343061 (K := w702044 p) p (x : OnePoint (ZMod p)))
        (t • w497057 S n σ Z (some (x.val : ℤ))) η - η.v201174 := by
      simp only [w628217.w943908]
      rw [w401818 (fun w => w628217.v748064 w (z' w) η)]
      simp only [w844456]
    rw [hD]
    linarith
  set a : ℝ≥0 := (p : ℝ≥0) * t with ha
  have w350021 : (a : ℝ) = p * g⁻¹ := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast, w733085]
  have ha0 : (0 : ℝ) < a := by rw [w350021]; exact mul_pos hp0 (inv_pos.2 w453817)
  have w535100 : (a : ℝ) * g = p := by rw [w350021]; field_simp
  set h := v090231 p N' z' with hh
  have w904492 := w518792 p N' z'
  have w881783 : ∀ (w : OnePoint (w702044 p)) (w476996 : W.M.F), w628217.v748064 w w476996 h ≤ w225675 w476996 * w225675 h := fun w w476996 => by
    have h1 := w628217.w863831 (ξ := h) (s := w) (z := w476996)
    have h2 := le_abs_self (w530770 w476996 (h.v892529 w))
    have h3 := w248048 w476996 (h.v892529 w)
    rw [w628217.w528274] at h3
    linarith
  have w240097 : w225675 h ≤ a * A := by
    have hD : w628217.w943908 N' z' h ≤ (a : ℝ) * A * w225675 h := by
      simp only [w628217.w943908]
      rw [w401818 (fun w => w628217.v748064 w (z' w) h)]
      have w375690 : 0 ≤ h.v201174 := ENNReal.toReal_nonneg
      have hs : ∑ x : ZMod p, w628217.v748064 (v343061 (K := w702044 p) p (x : OnePoint (ZMod p)))
          (z' (v343061 (K := w702044 p) p (x : OnePoint (ZMod p)))) h ≤ ∑ _x : ZMod p, (t : ℝ) * A * w225675 h :=
        Finset.sum_le_sum fun x _ => by
          rw [w844456]
          have := w881783 (v343061 (K := w702044 p) p (x : OnePoint (ZMod p))) (t • w497057 S n σ Z (some (x.val : ℤ)))
          rwa [w889675, hnA] at this
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      have w824370 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [w824370]
      linarith
    rw [w904492.eq] at hD
    have hx := w603083 h
    have hk : 0 ≤ (a : ℝ) * A := mul_nonneg ha0.le w671926
    by_contra hc
    rw [not_le] at hc
    have hpos : 0 < w225675 h := lt_of_le_of_lt hk hc
    have hlt := mul_lt_mul_of_pos_left hc hpos
    rw [_root_.sq] at hD
    linarith
  have w548040 : w225675 η ≤ A + δ' := by
    have h1 := c.w390840 (some 0)
    set q := v343061 (K := w702044 p) p (v617641.v500975 p (some 0))
    have h2 := dist_triangle (η.v892529 q) (w497057 S n σ Z (some 0)) 0
    have e1 : w225675 (η.v892529 q) = dist (η.v892529 q) 0 := rfl
    have e2 : w225675 (w497057 S n σ Z (some 0)) = dist (w497057 S n σ Z (some 0)) 0 := rfl
    rw [← w628217.w528274 (ξ := η) (s := q)]
    linarith [hnA (some 0)]
  have w598901 := w904492.w822533 (c.w361703.smul a)
  rw [w628217.w443476, w889675] at w598901
  have w469865 : dist h (a • η) ^ 2 ≤
      2 * a * η.v201174 + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) := by
    have e1 : ((a : ℝ) * w225675 η) ^ 2 ≤ ((a : ℝ) * (A + δ')) ^ 2 := by
      have := mul_le_mul_of_nonneg_left w548040 ha0.le
      exact pow_le_pow_left₀ (mul_nonneg ha0.le (w603083 _)) this 2
    have e2 : w225675 h ^ 2 ≤ ((a : ℝ) * A) ^ 2 := pow_le_pow_left₀ (w603083 _) w240097 2
    have w694113 := mul_le_mul_of_nonneg_left w498103 ha0.le
    have w033666 : (a : ℝ) * ((p : ℝ) * ((t : ℝ) * A ^ 2)) = (a : ℝ) ^ 2 * A ^ 2 := by
      have w824370 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [w824370]; ring
    rw [dist_comm]
    linarith
  have hip : (t : ℝ) * ∑ x : ZMod p, w530770 (w497057 S n σ Z (some (x.val : ℤ))) u ≤ w530770 (w628217.w220534 _ u) h := by
    have hfc : (w628217.w220534 (w143928.v254319 (w702044 p) p) u).w106031 := by
      simp [w628217.w106031, w628217.w060490]
    have h1 := w904492.le (w628217.w220534 _ u) hfc
    rw [w628217.w915378, w401818 (fun w => w530770 (z' w) u)] at h1
    simp only [w844456, w126598] at h1
    rw [Finset.mul_sum]
    exact h1
  have hcst : w225675 (w628217.w220534 (w143928.v254319 (w702044 p) p) u) = w225675 u := by
    rw [← w628217.w528274 (ξ := w628217.w220534 (w143928.v254319 (w702044 p) p) u) (s := OnePoint.infty), w628217.w714518]
  have hlip := w366186 (w628217.w220534 (w143928.v254319 (w702044 p) p) u) h (a • η)
  rw [hcst, w659468] at hlip
  have w760735 := (abs_le.1 hlip).2
  set X : ℝ := 2 * g * w852782 p n σ / p with hX
  have w646646 : 0 ≤ √X + δ := add_nonneg (Real.sqrt_nonneg _) hδ.le
  have w540962 : X + δ ^ 2 ≤ (√X + δ) ^ 2 := by
    rcases le_or_gt 0 X with w966046 | w966046
    · have e1 := Real.sq_sqrt w966046
      have e2 := mul_nonneg (Real.sqrt_nonneg X) hδ.le
      linarith
    · rw [Real.sqrt_eq_zero'.2 w966046.le]
      linarith
  have w913887 : (a : ℝ) ^ 2 * X = 2 * a * w852782 p n σ := by
    have e : (a : ℝ) ^ 2 * X = 2 * a * w852782 p n σ * ((a * g) / p) := by rw [hX]; ring
    rw [e, w535100, div_self hp0.ne', mul_one]
  have w257096 : 2 * a * δ' + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) ≤ (a : ℝ) ^ 2 * δ ^ 2 := by
    have f1 := mul_le_mul_of_nonneg_left w104883 (sq_nonneg (a : ℝ))
    have f2 : (a : ℝ) ^ 2 * (δ' * (2 * g / p + 2 * g + 2 * A + 1)) =
        2 * a * δ' * ((a * g) / p) + 2 * δ' * ((a : ℝ) * (a * g)) + (a : ℝ) ^ 2 * (2 * A * δ' + δ') := by ring
    rw [f2, w535100, div_self hp0.ne'] at f1
    have w207706 : δ' ^ 2 ≤ δ' := by rw [_root_.sq]; exact mul_le_of_le_one_right w604623.le w059560
    have w816711 := mul_le_mul_of_nonneg_left w207706 (sq_nonneg (a : ℝ))
    linarith
  have w049608 : dist h (a • η) ≤ a * (√X + δ) := by
    have w375690 := c.w350803
    have w574061 : 2 * (a : ℝ) * η.v201174 ≤ 2 * a * (w852782 p n σ + δ') := by
      have := mul_le_mul_of_nonneg_left w375690 ha0.le
      linarith
    have w727708 : (a : ℝ) ^ 2 * (X + δ ^ 2) ≤ (a : ℝ) ^ 2 * (√X + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left w540962 (sq_nonneg _)
    have hQ : dist h (a • η) ^ 2 ≤ ((a : ℝ) * (√X + δ)) ^ 2 := by linarith
    have hk : 0 ≤ (a : ℝ) * (√X + δ) := mul_nonneg ha0.le w646646
    by_contra hc
    rw [not_le] at hc
    have hlt := mul_self_lt_mul_self hk hc
    rw [_root_.sq, _root_.sq] at hQ
    linarith
  have w328216 : ∑ v ∈ Finset.range p, w530770 u (w085783 S n σ Z v) =
      ∑ x : ZMod p, w530770 (w497057 S n σ Z (some (x.val : ℤ))) u := by
    symm
    refine Finset.sum_nbij' (fun x => x.val) (fun v => (v : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro v _; exact Finset.mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro v w573381; exact ZMod.val_cast_of_lt (Finset.mem_range.1 w573381)
    · intro x _; rw [w044525]; rfl
  rw [w328216]
  have key : (a : ℝ) * ((p : ℝ)⁻¹ * ∑ x : ZMod p, w530770 (w497057 S n σ Z (some (x.val : ℤ))) u -
      w225675 u * (√X + δ)) ≤ a * w530770 (w628217.w220534 _ u) η := by
    have hap : (a : ℝ) * (p : ℝ)⁻¹ = t := by rw [w350021, w733085]; field_simp
    have w247376 := w603083 u
    have hm := mul_le_mul_of_nonneg_left w049608 w247376
    rw [mul_sub, ← mul_assoc, hap]
    linarith
  exact le_of_mul_le_mul_left key ha0

end w920300.w047857.w925054
