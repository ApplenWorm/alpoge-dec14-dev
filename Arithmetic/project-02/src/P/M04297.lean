import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712 v405171 w544844)
open w439130.G (w036615 w536022)

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem w005373 (hR : w240415 K dep τ) :
    v405171 (fun β : w036615 dep => v929462 K dep τ (β, false)) fun β => (Sum.inr (β, true) : w529675 K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.w999859 h), fun β β' => ?_⟩
  exact hR.w799081 β β' _

omit [DecidableEq ι] in
private theorem w695656 (hR : w240415 K dep τ) (ω : ι → ℝ≥0) (β : w036615 dep)
    (h : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)) (h' : top K τ (G.w036615.v153197 β) = v153280 K τ (G.w036615.v153197 β)) :
    (fun j => (v604374 K dep τ + w767357 K dep τ ω) (v929462 K dep τ (β, false), j)) =
      fun j => (v604374 K dep τ + w767357 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : w767357 K dep τ ω (v929462 K dep τ (β, false), j) = 0 := (hR.w806920 ω).1 (β, false) j
  change v604374 K dep τ (v929462 K dep τ (β, false), j) + w767357 K dep τ ω (v929462 K dep τ (β, false), j) =
    0 + w456816 K dep τ ω ((β, true), j)
  rw [h₁, hR.w005769 β j]
  simp [w456816, h, h']

theorem w118893 : w549199 := by
  intro w850199 w806775 w889512 w676694 w400779 A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := w850199 K dep τ hK hS
  have L := w806775 K hK R.Z (K.w581994 (w529675 K dep))
  have w908846 := (w889512 K).1 (w529675 K dep)
  have hloc := R.w024166.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.w118401 (Nat.le_self_pow (by norm_num) _))
  have w911673 : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.w118401 (Nat.le_self_pow (by norm_num) _))
  set top : w036615 dep → w529675 K dep := fun β => v929462 K dep τ (β, false)
  set bot : w036615 dep → w529675 K dep := fun β => Sum.inr (β, true)
  have hsep : v405171 top bot := w005373 hR
  have w799798 : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have w278189 : K.w765278 R.Z (K.w581994 _) (v604374 K dep τ + w767357 K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.w485201 60 + K.w485201 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.w595336 (R.w801304 ω) h2
  have w110218 : K.w765278 R.Z (w025540 top bot (fun _ => (0 : A.v129527)) (K.w581994 _)) (v604374 K dep τ + w767357 K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.w485201 60 + K.w485201 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.w381272 top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 w278189
  have w275348 := (w908846.w381272 top bot (fun β => z (G.w036615.v153197 β)) hsep).2.2 w799798 fun _ => 0
  have w325487 : w932892 (w060389 g R.Z) (v987712 (w642389 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := w806775 K hK R.Z (w025540 top bot (fun _ => (0 : A.v129527)) (K.w581994 (w529675 K dep)))
  have w398963 := L₀.carry R.Z (w642389 K dep τ z) _ g _ _ _ 99 1 _ hloc w325487 w275348 w110218
  have w744206 : K.w765278 R.Z (K.w581994 _) (v604374 K dep τ + w767357 K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.w485201 60 + K.w485201 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.w381272 top bot _ _ _ _ _ _ hsep fun β => ?_).1 w398963
    by_cases h : z (G.w036615.v153197 β) = 0
    · exact Or.inl (by simp [h, v479324.val])
    · have h' := not_or.1 (mt (hz _) h)
      exact Or.inr fun l => (congrArg (w499190 · l) (w695656 hR ω β (not_not.1 h'.1) (not_not.1 h'.2))).le
  have w002935 : K.S.w889322 R.Z ((10 : ℕ) * K.π) :=
    ((w676694 K hK).2 R.Z (v115716 K dep τ) R.w024166 hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := w400779 K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ w002935 w744206 w278189 (by norm_num) (by norm_num) w911673
  have one_le := hK.w829988 (i := 60) (by norm_num)
  have w959680 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.w485201 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.w752587 q m ω) (R.w752587 q m ω) ≤ m * (7 * K.w485201 60) := by
    unfold v162585.w752587
    rw [← (A.w504797 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 v887503.o).1]
    refine ((A.v132842 q).w995829 _ _).trans ?_
    rw [w058570.w527087, ← w058570.v050755, w903466.v039638, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left w959680 (Nat.cast_nonneg m)
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have w874352 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.w846178.1])
  have hfin : K.L * (7 * K.w485201 60) ≤ K.w485201 10 * K.J := by
    have e₁ := hK.w059576 (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.w317451 73
    have e₃ := v479324.w306008.w905924 (K := K) 60
    have w513829 := hK.w705503
    calc K.L * (7 * K.w485201 60) = 7 * (K.w485201 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.w485201 73 * K.J := by nlinarith
      _ ≤ K.w485201 10 * K.J := mul_le_mul_of_nonneg_right e₁ w513829.le
  calc Real.log (q : ℕ) * dist (g • R.w752587 q m ω) (R.w752587 q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.w485201 60)) := mul_le_mul_of_nonneg_left hν w463900
    _ = (m * Real.log (q : ℕ)) * (7 * K.w485201 60) := by ring
    _ ≤ K.L * (7 * K.w485201 60) := mul_le_mul_of_nonneg_right w874352 (by linarith)
    _ ≤ K.w485201 10 * K.J := hfin

end w439130.w906888.w682013.v992012
