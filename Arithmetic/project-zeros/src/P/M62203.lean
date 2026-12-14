module

public import P.M51188
import P.M18328
import P.M78051
import P.M50771

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w561867

open w883580 w357961 w357961.w080701

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : w561867 Pl w776805 σ)

section w891620

variable {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem w120932 {v : ℤ} (w573381 : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    e.v046045 v X π = 0 ∨ e.v046045 v X π = 1 := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ((X (e.up π)).val : ℤ) < q (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h2 : ((X (e.lo π)).val : ℤ) < q (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h3 : v * ((X (e.lo π)).val : ℤ) ≤ q (e.up π) := le_trans (mul_le_mul_of_nonneg_left h2.le w573381) h
  have w143865 : 0 ≤ ((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ) :=
    add_nonneg (by positivity) (mul_nonneg w573381 (by positivity))
  have w579870 := Int.ediv_nonneg w143865 hU.le
  have w469865 : (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ) < 2 :=
    Int.ediv_lt_of_lt_mul hU (by linarith)
  unfold v046045
  omega

theorem w288938 {v : ℤ} (w573381 : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    ((e.w602819 v X π : ℕ) : ℤ) = e.v046045 v X π := by
  rcases e.w120932 w573381 X π h with h' | h' <;> simp [w602819, h']

theorem w470912 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (wi : ℤ) :
    Function.Bijective (e.ex (q := q) a wi) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨w493010.w488937 e ha wi, w493010.w623506 e ha⟩

private theorem w770412 (a : ℕ) (π : Pl) : e.w342685 a q (e.up π) = a * q (e.up π) := by
  simp [w342685, w561867.up]

private theorem w130279 (a : ℕ) (π : Pl) : e.w342685 a q (e.lo π) = q (e.lo π) / a := by
  simp [w342685, w561867.lo]

private theorem w079485 (a : ℕ) (wi : ℤ) (X' : Box (e.w342685 a q)) (π : Pl) :
    e.ex a wi X' (e.up π) = ((e.w779102 a wi X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [ex, w561867.up]

private theorem w018129 (a : ℕ) (wi : ℤ) (X' : Box (e.w342685 a q)) (π : Pl) :
    e.ex a wi X' (e.lo π) = ((e.w146183 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [ex, w561867.lo]

private theorem w505292 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (X' : Box (e.w342685 a q)) (π : Pl) :
    e.w146183 a X' π < q (e.lo π) := by
  have w860464 : (X' (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.w130279 a π)
  unfold w146183
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by have := ha.1; omega)
  have h3 : a * ((X' (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ w860464
  have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
  rw [Nat.mul_add, mul_one] at h3
  omega

private theorem w633252 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] {wi : ℤ} (hw : 0 ≤ wi) (X' : Box (e.w342685 a q))
    (π : Pl) : e.w779102 a wi X' π < q (e.up π) := by
  have hL : (X' (e.up π)).val < a * q (e.up π) := lt_of_lt_of_eq (ZMod.val_lt _) (e.w770412 a π)
  have w364312 : (X' (e.up π)).val / a < q (e.up π) := Nat.div_lt_of_lt_mul hL
  have w972628 : (((X' (e.up π)).val / a : ℕ) : ℤ) < q (e.up π) := by exact_mod_cast w364312
  have h0 : (0 : ℤ) ≤ wi * (e.w146183 a X' π : ℤ) := mul_nonneg hw (by positivity)
  unfold w779102
  have : (0 : ℤ) ≤ ((X' (e.lo π)).val : ℤ) := by positivity
  linarith

private theorem w374605 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (wi : ℤ) (X' : Box (e.w342685 a q))
    (π : Pl) : e.w922134 a wi X' π = -(e.w779102 a wi X' π / q (e.up π)) := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w350689 : (0 : ℤ) < a := by exact_mod_cast ha.1
  have hlo : ((e.ex a wi X' (e.lo π)).val : ℤ) = e.w146183 a X' π := by
    rw [e.w018129, ZMod.val_natCast_of_lt (e.w505292 ha X' π)]
  have w974735 : ((e.ex a wi X' (e.up π)).val : ℤ) = e.w779102 a wi X' π % q (e.up π) := by
    rw [e.w079485, ZMod.val_intCast]
  have hL : ((X' (e.up π)).val : ℤ) =
      a * (((X' (e.up π)).val / a : ℕ) : ℤ) + (((X' (e.up π)).val % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  unfold w922134
  rw [hlo, w974735]
  have hnum : (a : ℤ) * (e.w779102 a wi X' π % q (e.up π) + wi * e.w146183 a X' π) + e.w146183 a X' π -
      ((X' (e.up π)).val : ℤ) = ((a : ℤ) * q (e.up π)) * (-(e.w779102 a wi X' π / q (e.up π))) := by
    rw [Int.emod_def, hL]
    simp only [w779102, w146183]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ (mul_pos w350689 hU).ne']

theorem w651850 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.w342685 a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    0 ≤ e.w922134 a wi X' π ∧ e.w922134 a wi X' π ≤ 2 := by
  rw [e.w374605 ha wi X' π]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hy1 := e.w633252 hw X' π
  have hx : (X' (e.lo π)).val < q (e.lo π) :=
    lt_of_lt_of_le (lt_of_lt_of_eq (ZMod.val_lt _) (e.w130279 a π)) (Nat.div_le_self _ _)
  have w800715 := e.w505292 ha X' π
  have hx' : ((X' (e.lo π)).val : ℤ) < q (e.up π) := by
    have h0 := lt_of_lt_of_le hx hq
    exact_mod_cast h0
  have hwl : wi * (e.w146183 a X' π : ℤ) ≤ q (e.up π) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast w800715.le) hw) hwq
  have hy2 : -(2 * (q (e.up π) : ℤ)) < e.w779102 a wi X' π := by
    unfold w779102
    have : (0 : ℤ) ≤ (((X' (e.up π)).val / a : ℕ) : ℤ) := by positivity
    linarith
  set y := e.w779102 a wi X' π
  have hr0 : 0 ≤ y % (q (e.up π) : ℤ) := Int.emod_nonneg _ hU.ne'
  have hr1 : y % (q (e.up π) : ℤ) < q (e.up π) := Int.emod_lt_of_pos _ hU
  rw [Int.emod_def] at hr0 hr1
  set d := y / (q (e.up π) : ℤ)
  constructor
  · by_contra h
    have h1 : 1 ≤ d := by omega
    nlinarith
  · by_contra h
    have h1 : d ≤ -3 := by omega
    nlinarith

theorem w433040 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.w342685 a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    ((e.w898953 a wi X' π : ℕ) : ℤ) = e.w922134 a wi X' π := by
  have h := e.w651850 ha hw X' π hwq hq
  have : e.w922134 a wi X' π = 0 ∨ e.w922134 a wi X' π = 1 ∨ e.w922134 a wi X' π = 2 := by omega
  rcases this with h' | h' | h' <;> simp [w898953, h']

private theorem w262259 {A B : w131897 → Prop} (h : ∀ o, A o ↔ B o) : v780494 A = v780494 B := by
  rw [show A = B from funext fun o => propext (h o)]

theorem w837222 {v : ℤ} {Hn J : ℝ} (w573381 : 0 ≤ v) (w013285 : (v : ℝ) ≤ Hn) (w513829 : 1 ≤ J) (X : w131897 → Box q)
    (hX : w369767 X) (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    v780494 (fun o => e.v046045 v (X o) π ≠ 0) ≤ 2 / J := by
  have w713276 : e.up π ≠ e.lo π := by simp [w561867.up, w561867.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w865778 : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg w573381
  have hiff : ∀ o, e.v046045 v (X o) π ≠ 0 ↔ q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val := by
    intro o
    have hnum : ((X o (e.up π)).val : ℤ) + v * ((X o (e.lo π)).val : ℤ) =
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) := by push_cast; rw [w865778]
    unfold v046045
    rw [hnum]
    constructor
    · intro w183632
      by_contra hlt
      rw [not_le] at hlt
      exact w183632 (Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hlt))
    · intro w112245 h0
      have h1 := Int.ediv_le_ediv hU (show ((q (e.up π) : ℕ) : ℤ) ≤
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) by exact_mod_cast w112245)
      rw [Int.ediv_self hU.ne', h0] at h1
      omega
  have hcg : (fun o => e.v046045 v (X o) π ≠ 0) =
      (fun o => q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val) :=
    funext fun o => propext (hiff o)
  rw [hcg]
  refine (w902807.w924666 (fun o => X o (e.up π)) (fun o => X o (e.lo π))
    (w902807.w610781 X hX w713276) (fun b => v.toNat * b.val) (G := v.toNat * q (e.lo π))
    (fun b => Nat.mul_le_mul_left _ (ZMod.val_lt b).le)).trans ?_
  have w012822 : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast w865778
  have w632629 : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  rw [div_le_div_iff₀ hU' w632629]
  push_cast
  rw [w012822]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right w013285 (mul_nonneg hlo w632629.le)]

theorem w143499 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (w158765 : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (w119855 : 1 ≤ Hn) (w513829 : 1 ≤ J) (X' : w131897 → Box (e.w342685 a q))
    (hX : w369767 X') (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    v780494 (fun o => e.w922134 a wi (X' o) π ≠ 0) ≤ 2 / J := by
  have w713276 : e.up π ≠ e.lo π := by simp [w561867.up, w561867.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ha0 : 0 < a := ha.1
  have hwn : ((wi.toNat : ℕ) : ℤ) = wi := Int.toNat_of_nonneg hw
  set w' := wi.toNat
  have hP : ∀ o, e.w922134 a wi (X' o) π ≠ 0 →
      (X' o (e.up π)).val < ((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a)) * a := by
    intro o h
    rw [e.w374605 ha wi (X' o) π] at h
    have hy1 := e.w633252 hw (X' o) π
    have hneg : e.w779102 a wi (X' o) π < 0 := by
      by_contra w112245
      rw [not_lt] at w112245
      exact h (by rw [Int.ediv_eq_zero_of_lt w112245 hy1, neg_zero])
    have w800715 : e.w146183 a (X' o) π ≤ a * (X' o (e.lo π)).val + a := by
      unfold w146183
      have := Nat.mod_lt (X' o (e.up π)).val ha0
      omega
    have w130709 : wi * (e.w146183 a (X' o) π : ℤ) ≤ wi * ((a * (X' o (e.lo π)).val + a : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast w800715) hw
    unfold w779102 at hneg
    have w157548 : (X' o (e.up π)).val / a < (X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) := by
      have : ((((X' o (e.up π)).val / a : ℕ) : ℤ)) <
          (((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) : ℕ) : ℤ) := by
        push_cast
        rw [hwn]
        push_cast at w130709 hneg ⊢
        linarith
      exact_mod_cast this
    exact (Nat.div_lt_iff_lt_mul ha0).1 w157548
  have hg : ∀ x : ZMod (e.w342685 a q (e.lo π)),
      (x.val + w' * (a * x.val + a)) * a ≤ (q (e.lo π) + w' * q (e.lo π)) * a := by
    intro x
    have h1 : x.val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.w130279 a π)
    have h2 : a * (x.val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h1
    have h3 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    have h4 : x.val ≤ q (e.lo π) := le_trans h1.le (Nat.div_le_self _ _)
    rw [Nat.mul_add, mul_one] at h2
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add h4 (Nat.mul_le_mul_left _ (by omega))
  refine (w902807.w213224 (fun o => X' o (e.up π)) (fun o => X' o (e.lo π))
    (w902807.w610781 X' hX w713276) _ hg hP).trans ?_
  rw [e.w770412 a π]
  have hwr : ((w' : ℕ) : ℝ) = (wi : ℝ) := by exact_mod_cast hwn
  have w632629 : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haU : (0 : ℝ) < ((a * q (e.up π) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (a : ℝ) * q (e.up π) := mul_pos (by linarith) hU'
    exact_mod_cast h0
  rw [div_le_div_iff₀ haU w632629]
  push_cast
  rw [hwr]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  have h1 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * Hn * ((q (e.lo π) : ℝ) * J) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlo w632629.le)
  have h2 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * (q (e.up π) : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)]

theorem w518750 {v : ℤ} {Hn J : ℝ} (w573381 : 0 ≤ v) (w013285 : (v : ℝ) ≤ Hn) (w513829 : 4 ≤ J) (X : w131897 → Box q)
    (hX : w369767 X) (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.w602819 v (X o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine w321030.w642949 (c := 1) (by norm_num) (fun o => e.w602819 v (X o)) (hX.1.comp (e.w602819 v)) w513829
    fun π => ?_
  rw [w262259 (fun o => show e.w602819 v (X o) π ≠ 0 ↔ e.v046045 v (X o) π ≠ 0 by
    unfold w602819; split_ifs with h <;> simp [h])]
  exact e.w837222 w573381 w013285 hJ1 X hX π (hq π)

theorem w341888 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (w158765 : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (w119855 : 1 ≤ Hn) (w513829 : 4 ≤ J) (X' : w131897 → Box (e.w342685 a q))
    (hX : w369767 X') (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.w898953 a wi (X' o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine w321030.w642949 (c := 2) le_rfl (fun o => e.w898953 a wi (X' o)) (hX.1.comp (e.w898953 a wi)) w513829
    fun π => ?_
  rw [w262259 (fun o => show e.w898953 a wi (X' o) π ≠ 0 ↔ e.w922134 a wi (X' o) π ≠ 0 by
    unfold w898953; split_ifs <;> simp_all)]
  exact e.w143499 ha w158765 hw hwH w119855 hJ1 X' hX π (hq π)

end w891620

section Action

variable {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem w744014 (v : ℤ) (B : Box Q) (D : Box q) (α : σ) (hα : ¬ e.w907039 α) :
    e.w381272 v (w961946 B D) α = w961946 (e.w381272 v B) (e.w381272 v D) α := by
  simp only [e.w034583 v _ α hα, w961946]

theorem w304338 (v : ℤ) (B : Box Q) (D : Box q) (π : Pl)
    (hlo : (B (e.lo π)).val + (D (e.lo π)).val < Q (e.lo π)) :
    e.w381272 v (w961946 B D) (e.up π) =
      e.w381272 v B (e.up π) + (((e.w381272 v D (e.up π)).val : ℕ) : ZMod (Q (e.up π))) +
        ((((q (e.up π) : ℤ) * e.v046045 v D π : ℤ)) : ZMod (Q (e.up π))) := by
  rw [e.w449472, e.w449472, e.w449472]
  simp only [w961946]
  have w797468 : (D (e.lo π)).val < Q (e.lo π) := by omega
  have w107972 : (B (e.lo π) + (((D (e.lo π)).val : ℕ) : ZMod (Q (e.lo π)))).val =
      (B (e.lo π)).val + (D (e.lo π)).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt w797468]
    omega
  rw [w107972]
  set z : ℤ := ((D (e.up π)).val : ℤ) + v * ((D (e.lo π)).val : ℤ) with hz
  have w800729 : D (e.up π) + (((v * ((D (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) = ((z : ℤ) : ZMod (q (e.up π))) := by
    rw [hz]; push_cast; rw [ZMod.natCast_zmod_val]
  have w473831 : e.v046045 v D π = z / (q (e.up π) : ℤ) := rfl
  rw [w800729, w473831]
  have hv' : (((((z : ℤ) : ZMod (q (e.up π))).val : ℕ)) : ZMod (Q (e.up π))) = ((z % (q (e.up π) : ℤ) : ℤ) : ZMod (Q (e.up π))) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  rw [hv']
  have key : ((z % (q (e.up π) : ℤ) + (q (e.up π) : ℤ) * (z / (q (e.up π) : ℤ)) : ℤ) : ZMod (Q (e.up π))) = ((z : ℤ) : ZMod (Q (e.up π))) := by
    rw [Int.emod_def]; ring_nf
  rw [hz] at key
  push_cast at key ⊢
  linear_combination -key

def w655908 (a : ℕ) (X' : Box (e.w342685 a Q)) (D : Box (e.w342685 a q)) (π : Pl) : ℤ :=
  ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)

theorem w124835 {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] [∀ α, NeZero (e.w342685 a q α)] (w468052 : e.w077896 a Q)
    (haq : e.w077896 a q) (wi : ℤ) (X' : Box (e.w342685 a Q)) (D : Box (e.w342685 a q)) (π : Pl)
    (w974735 : (X' (e.up π)).val + (D (e.up π)).val < e.w342685 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.w342685 a Q (e.lo π)) :
    e.ex a wi (w961946 X' D) (e.lo π) =
      e.ex a wi X' (e.lo π) + ((((e.w146183 a D π : ℕ) : ℤ) - a * e.w655908 a X' D π : ℤ) : ZMod (Q (e.lo π))) := by
  rw [w493010.w018129, w493010.w018129, ← Int.cast_natCast (e.w146183 a (w961946 X' D) π),
    w493010.w005239 e X' D π w974735 hlo]
  unfold w655908
  push_cast
  ring

theorem w076742 {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] [∀ α, NeZero (e.w342685 a q α)] (w468052 : e.w077896 a Q)
    (haq : e.w077896 a q) (wi : ℤ) (X' : Box (e.w342685 a Q)) (D : Box (e.w342685 a q)) (π : Pl)
    (w974735 : (X' (e.up π)).val + (D (e.up π)).val < e.w342685 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.w342685 a Q (e.lo π)) :
    e.ex a wi (w961946 X' D) (e.up π) =
      e.ex a wi X' (e.up π) + ((e.w779102 a wi D π + e.w655908 a X' D π * (1 + wi * a) : ℤ) : ZMod (Q (e.up π))) := by
  have ha0 : 0 < a := w468052.1
  have hd := congrArg (Nat.cast : ℕ → ℤ) (w493010.w084318 (X' (e.up π)).val (D (e.up π)).val a ha0)
  push_cast at hd
  rw [w493010.w079485, w493010.w079485]
  have hU : e.w779102 a wi (w961946 X' D) π =
      e.w779102 a wi X' π + (e.w779102 a wi D π + e.w655908 a X' D π * (1 + wi * a)) := by
    simp only [w779102, w493010.w005239 e X' D π w974735 hlo, w493010.w568472 X' D _ w974735,
      w493010.w568472 X' D _ hlo]
    unfold w655908
    push_cast at hd ⊢
    linear_combination hd
  rw [hU]
  push_cast
  ring

theorem w889014 {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] [∀ α, NeZero (e.w342685 a q α)] (wi : ℤ)
    (X' : Box (e.w342685 a Q)) (D : Box (e.w342685 a q)) (i : w776805)
    (h : (X' (e (Sum.inr i))).val + (D (e (Sum.inr i))).val < e.w342685 a Q (e (Sum.inr i))) :
    e.ex a wi (w961946 X' D) (e (Sum.inr i)) =
      e.ex a wi X' (e (Sum.inr i)) + (((D (e (Sum.inr i))).val : ℕ) : ZMod (Q (e (Sum.inr i)))) := by
  have hD : (D (e (Sum.inr i))).val < e.w342685 a Q (e (Sum.inr i)) := by omega
  simp only [ex, Equiv.symm_apply_apply, w961946]
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hD]
  · push_cast; rfl
  · exact h

end Action

theorem w664886 {Q q : ℕ} [NeZero Q] [NeZero q] (B : w131897 → ZMod Q) (D : w131897 → ZMod q)
    (h : w369767 fun o => (B o, D o)) : v780494 (fun o => Q ≤ (B o).val + (D o).val) ≤ (q : ℝ) / Q := by
  exact w902807.w924666 B D h (fun d => d.val) (G := q) (fun d => (ZMod.val_lt d).le)

end w920300.w502244.w561867
