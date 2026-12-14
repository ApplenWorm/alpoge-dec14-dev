import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem w240415.w005373 (hR : w240415 K dep τ) :
    v405171 (fun β : w036615 dep => v929462 K dep τ (β, false)) fun β => (Sum.inr (β, true) : w529675 K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.w999859 h), fun β β' => ?_⟩
  show w473205 K dep β (v153280 K τ (G.w036615.v153197 β)) ≠ _
  exact hR.w799081 β β' _

theorem w240415.w695656 (hR : w240415 K dep τ) (ω : ι → ℝ≥0) (β : w036615 dep)
    (h : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)) :
    (fun j => (v604374 K dep τ + w767357 K dep τ ω) (v929462 K dep τ (β, false), j)) =
      fun j => (v604374 K dep τ + w767357 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : w767357 K dep τ ω (v929462 K dep τ (β, false), j) = 0 := (hR.w806920 ω).1 (β, false) j
  show v604374 K dep τ (v929462 K dep τ (β, false), j) + w767357 K dep τ ω (v929462 K dep τ (β, false), j) =
    0 + w456816 K dep τ ω ((β, true), j)
  rw [h₁, hR.w005769 β j]
  simp [w456816, h]

theorem w118893 : w549199 := by
  intro _ w850199 w806775 w693471 w400779 w679892
  intro A d n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := w850199 K dep τ hK hS
  have L := w806775 K hK (w529675 K dep)
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.w118401 (Nat.le_self_pow (by norm_num) _))
  have w911673 : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.w118401 (Nat.le_self_pow (by norm_num) _))
  have w278189 : K.w765278 R.Z (v604374 K dep τ + w767357 K dep τ ω) (R.y₀ ⊞₂ R.Θ ω) (K.w485201 60 + K.w485201 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ _ R.w595336 (R.w801304 ω) h2
  have w510753 := L.mv _ _ _ _ _ _ g R.w024166.1 w278189
  have w398963 := L.off _ (v987712 (w642389 K dep τ z) R.Z) _ _ _ 99 _ hoff w510753
  have w744206 : K.w765278 R.Z (v604374 K dep τ + w767357 K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω)) (K.w485201 60 + K.w485201 60 + 1) 99 (1 + 1 + 1) := by
    refine (w679892 K (fun β : w036615 dep => v929462 K dep τ (β, false)) (fun β => (Sum.inr (β, true) : w529675 K dep))
      (fun β => z (G.w036615.v153197 β)) R.Z _ _ _ 99 _ hR.w005373 fun β => ?_).1 w398963
    by_cases h : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => w499190 f l) (hR.w695656 ω β h)
    · exact Or.inl (hz _ h)
  have w002935 := (w693471 K hK R.Z R.Z (v115716 K dep) g R.w024166 (fun α => (hR.size α).2) hR.card.1).2.1
  have hd := (w400779 K hK R.Z _ _ _ _ _ _ 99 100 _ _ w002935 w744206 w278189 (by norm_num) (by norm_num) w911673)
  have one_le := hK.w829988 (i := 60) (by norm_num)
  have w959680 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.w485201 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.w752587 q m ω) (R.w752587 q m ω) ≤ m * (7 * K.w485201 60) := by
    unfold v162585.w752587
    rw [← (A.w504797 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 v887503.o).1]
    refine ((A.pl q).w995829 _ _).trans ?_
    rw [w058570.w527087, ← w058570.v050755, w903466.v039638, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left w959680 (Nat.cast_nonneg m)
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have w874352 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.w846178.1)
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

end w439130.E.w816080
