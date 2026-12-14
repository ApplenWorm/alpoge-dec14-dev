module
public import P.M23050
public import P.M24752
public import P.M23836
public import P.M17583
public import P.M61922
public import P.M03106
public import P.M90789
public import P.M58996

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem w116026 (hT : w648824.w841544 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : w.w514595 sc Q a) {B : w131897 → ZMod Q} (hB : w369767 B) :
    dist (J.Y fun o => -B o) (J.Y B) ≤ 100 * sc.e := by
  have hτ : 0 < sc.τ := sc.w282656
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w109975 : w369767 fun o => -B o := w369767.comp hB (w080701.w546029 (Equiv.neg (ZMod Q)))
  have hB0 : v780494 (fun o => B o = 0) = 1 / Q := by
    have h := hB.2 0
    rw [ZMod.card] at h
    exact h
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y fun o => -B o)) (w.A.w420401 P (J.Y B)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names (fun o => -B o) w109975
    have n₂ : sc.ω.w953472 sc.e _ := J.names B hB
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    set m : ℕ := (P : ℕ) ^ sc.n with hm
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      exact_mod_cast this
    have w710219 : (m : ℝ) / Q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w307765, hm]
      push_cast
      have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      linarith only [w773064, J.hat]
    have w042527 : (1 : ℝ) / Q ≤ sc.τ / 10 := le_trans (div_le_div_of_nonneg_right hm1 w307765.le) w710219
    obtain ⟨E, w904687, w455779⟩ := w104564 (m := m) hB
    set c : ZMod m := ((Q : ℤ) : ZMod m) with hc
    have w493624 : w369767 fun o => c - E o := w369767.comp w904687 (w080701.w546029 (Equiv.subLeft c))
    have w515585 : w239044 sc.τ E (w136914 B) := ⟨w904687, by linarith⟩
    have w992126 : w239044 sc.τ (fun o => c - E o) (w136914 fun o => -B o) := by
      refine ⟨w493624, ?_⟩
      have hsum := v724198.w268309 (B := fun o => E o ≠ w398963 m (w136914 B) o) (C := fun o => B o = 0)
        (A := fun o => c - E o ≠ w398963 m (w136914 fun o => -B o) o) ?_
      · rw [hB0] at hsum
        linarith
      · intro o hB' hC hA
        apply hA
        push_neg at hB' hC
        simp only [w398963, w136914] at hB' ⊢
        rw [ZMod.neg_val, if_neg hC, hB', hc]
        have hle : (B o).val ≤ Q := (ZMod.val_lt (B o)).le
        push_cast [hle]
        ring
    have d₁ := h₁ _ w992126
    have d₂ := h₂ E w515585
    have hcone : w.v439092 P sc.n a (fun o => c - E o) = w.v439092 P sc.n a E := by
      simp only [w178017.v439092, dif_pos h7]
      congr 1
      have hneg := w883580.Cone.w175288 (w.sys P h7) J.w321324 w493624
      have w247376 : w369767 fun o => -(c - E o) := w369767.comp w493624 (w080701.w546029 (Equiv.neg (ZMod m)))
      have w245098 := w883580.Cone.w575372 (w.sys P h7) J.w321324 (ϱ := 1) (fun μ _ => J.le_one 0 μ) w247376 w904687
      have hdiff : (fun o => -(c - E o) - E o) = fun _ => -c := funext fun o => by ring
      have w152520 : H (fun o => -(c - E o) - E o) = 0 := by
        rw [hdiff]
        refine le_antisymm ?_ (w763856 _)
        have h1 := w899499 (w357961.w080701.v724198.w307206 ()) (Z' := fun _ : w131897 => -c) (fun _ _ _ => rfl)
        have h2 := w340130 (w357961.w080701.v724198.w307206 ())
        simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h2
        linarith
      rw [w152520, Real.sqrt_zero, mul_zero] at w245098
      rw [← hneg]
      exact dist_le_zero.mp w245098
    calc dist (w.A.w420401 P (J.Y fun o => -B o)) (w.A.w420401 P (J.Y B))
        ≤ dist (w.A.w420401 P (J.Y fun o => -B o)) (w.v439092 P sc.n a fun o => c - E o) +
          dist (w.v439092 P sc.n a fun o => c - E o) (w.A.w420401 P (J.Y B)) := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := by
          refine add_le_add d₁ ?_
          rw [hcone, dist_comm]; exact d₂
      _ = 2 * sc.e := by ring
  have hc : Loc fun _ : w131897 => () := w357961.w080701.v724198.w307206 ()
  have hH : H (fun _ : w131897 => ()) ≤ sc.G := by
    have h1 := w340130 hc
    simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h1
    linarith [sc.w487912, sc.w935568]
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912])
  have hF0 : (w851296 w.A.tow058570 fun _ : w131897 => ()).v463997 = 0 := (w.A.tow058570.w292090 (w437213 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have w922682 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := w443747 w hc hsq he he1 (by rw [w922682]; exact hH)
  rw [w922682] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have w217328 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y fun o => -B o) ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 fun _ : w131897 => ()))
        (w.A.w420401 P (J.Y B) ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 fun _ : w131897 => ())) ≤ 2 * sc.e := by
    refine v052466.w953472.mono sc.ω w892596 le_rfl ?_
    intro P _ hd
    refine le_trans (w933315 _ _ _ _) ?_
    rw [dist_self, add_zero]
    exact hd
  have key := w.w560566 sc (J.approx _ w109975) (J.approx B hB) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) w217328
  rw [w246748, w360789, w360789] at key
  linarith

end w920300.v193216.w523470.w405892
