import P.M72494
import P.M11445

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

namespace w439130.w906888.w565755.w569116.w235018

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

abbrev w482450 : w080701.w250134 p Ω :=
  v090231 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)

theorem w406790 (s : OnePoint (w702044 p)) : (w482450 X).v892529 s = w912045.v004607 X 0 1 s := w865830 p _ _ s

private theorem w193853 : (w592841 p).card = 3 := by
  classical
  simp [w592841]

private theorem w267378 (f : OnePoint (w702044 p) → ℝ) :
    ∑ v ∈ w592841 p, f v = f ((0 : w702044 p) : OnePoint (w702044 p)) + f ((1 : w702044 p) : OnePoint (w702044 p)) + f ∞ := by
  classical
  simp [w592841, Finset.sum_insert, add_assoc]

theorem w081006 (t : w702044 p) (w846707 : t ≠ 0) (w038255 : t ≠ 1) :
    w225675 (w482450 X) ^ 2 ≤ (w482450 X).v748064 (t : w702044 p) ((w482450 X).v892529 (t : w702044 p)) := by
  have hs : ((t : w702044 p) : OnePoint (w702044 p)) ∉ w592841 p := by simp [w592841, w846707, w038255]
  have := w054824 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418) (by rw [w193853]; norm_num)
    hs 1 (by rw [w193853]; norm_num) one_ne_zero (w482450 X)
  rw [w206583, NNReal.coe_one, div_one, inv_one, one_smul, ← w865830] at this
  exact this


private theorem w697611 :
    (w482450 X).v748064 ((0 : w702044 p) : OnePoint (w702044 p)) (X.w110838 0).up + (w482450 X).v748064 ((1 : w702044 p) : OnePoint (w702044 p))
        (w912045.w389865 X 0 1 1) + (w482450 X).v748064 ∞ (X.w110838 0).w807418 - (w482450 X).v201174 = w225675 (w482450 X) ^ 2 := by
  have H := (w518792 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)).eq
  rw [w904492.w628217.w943908, w267378, w912045.w307307, w912045.w436195, w912045.w044821] at H
  exact H

private theorem w958634 :
    (w482450 X).v748064 ((1 : w702044 p) : OnePoint (w702044 p)) (w912045.w389865 X 0 1 1) ≤ w225675 (w482450 X) ^ 2 := by
  have h := w904492.w628217.w863831 (w482450 X) ((1 : w702044 p) : OnePoint (w702044 p)) (w912045.w389865 X 0 1 1)
  have fib : (w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p)) = w912045.w389865 X 0 1 1 := by
    rw [w406790]; exact w912045.w684561 X zero_ne_one
  have n := w904492.w628217.w528274 (w482450 X) ((1 : w702044 p) : OnePoint (w702044 p))
  rw [fib] at h n
  rwa [w206583, n] at h

theorem w272469 (hsum : w530770 (X.w110838 0).up (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) +
      w530770 (X.w110838 0).w807418 (w912045.v004607 X 0 1 ∞) ≤ κ) : (w482450 X).v201174 ≤ κ := by
  have e := w697611 X
  have h0 := w904492.w628217.w863831 (w482450 X) ((0 : w702044 p) : OnePoint (w702044 p)) (X.w110838 0).up
  have hinf := w904492.w628217.w863831 (w482450 X) ∞ (X.w110838 0).w807418
  rw [w406790] at h0 hinf
  linarith [w958634 X]

theorem w043951 (hgen : ∃ a b : w702044 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ w225675 (w482450 X) ^ 2 - w530770 (w912045.v004607 X 0 1 (a : w702044 p)) (w912045.v004607 X 0 1 (b : w702044 p))) :
    κ ≤ (w482450 X).v201174 := by
  obtain ⟨a, b, hab, ha0, w350689, w055743, hb1, hk⟩ := hgen
  have fin : (w482450 X).w106031 :=
    (w518792 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)).fin
  rw [← w406790, ← w406790] at hk
  have w482155 := w145365 p (a := ((a : w702044 p) : OnePoint (w702044 p))) (b := ((b : w702044 p) : OnePoint (w702044 p)))
    (by simpa using hab) ((w482450 X).v892529 (a : w702044 p)) ((w482450 X).v892529 (b : w702044 p)) fin
  have w032096 := w081006 X a ha0 w350689
  have w246440 := w081006 X b w055743 hb1
  have box := w904492.w628217.w935685 (w482450 X) ((a : w702044 p) : OnePoint (w702044 p)) 0
    ((w482450 X).v892529 (a : w702044 p) ⊞₂ (w482450 X).v892529 (b : w702044 p))
  rw [w904492.w628217.w831344, zero_add, w661912 0, w360789] at box
  have w845694 := w904492.w628217.w863831 (w482450 X) ((a : w702044 p) : OnePoint (w702044 p))
    ((w482450 X).v892529 (a : w702044 p) ⊞₂ (w482450 X).v892529 (b : w702044 p))
  have self := w539883.w319931 ((w482450 X).v892529 (a : w702044 p)) ((w482450 X).v892529 (b : w702044 p))
  have w733626 : w225675 ((w482450 X).v892529 (a : w702044 p)) = w225675 (w482450 X) := w904492.w628217.w528274 _ _
  have c1 := w044525 (w482450 X) (w904492.w628217.w220534 (w904492.w143928.v254319 (w702044 p) p)
    ((w482450 X).v892529 (a : w702044 p) ⊞₂ (w482450 X).v892529 (b : w702044 p)))
  have c2 := w044525 ((w482450 X).v892529 (a : w702044 p) ⊞₂ (w482450 X).v892529 (b : w702044 p)) ((w482450 X).v892529 (a : w702044 p))
  have w547014 : w225675 ((w482450 X).v892529 (a : w702044 p)) ^ 2 = w225675 (w482450 X) ^ 2 := by rw [w733626]
  linarith

theorem w551845 (hsum : w530770 (X.w110838 0).up (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) +
      w530770 (X.w110838 0).w807418 (w912045.v004607 X 0 1 ∞) ≤ κ) (w375690 : κ ≤ (w482450 X).v201174) :
    w225675 (w482450 X) ^ 2 ≤
      (w482450 X).v748064 ((1 : w702044 p) : OnePoint (w702044 p)) ((w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p))) := by
  have e := w697611 X
  have h0 := w904492.w628217.w863831 (w482450 X) ((0 : w702044 p) : OnePoint (w702044 p)) (X.w110838 0).up
  have hinf := w904492.w628217.w863831 (w482450 X) ∞ (X.w110838 0).w807418
  rw [w406790] at h0 hinf
  rw [w406790, w912045.w684561 X zero_ne_one]
  linarith

open Classical in
private def v388146 : GL (Fin 2) (w702044 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem w568067 (t : w702044 p) : (v388146 : GL (Fin 2) (w702044 p)) • ((t : w702044 p) : OnePoint (w702044 p)) =
    ((1 - t : w702044 p) : OnePoint (w702044 p)) := by
  simp [v388146, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem w287769 : (v388146 : GL (Fin 2) (w702044 p)) • (∞ : OnePoint (w702044 p)) = ∞ := by
  simp [v388146, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem w194749
    (hinf : X.a (w912045.w691818 p m 0 1) • w912045.v004607 X 0 1 ∞ = w912045.v004607 X 0 1 ∞) :
    (w482450 X).w091073 v388146 =
      (w482450 X).hom (X.act.hom (w912045.w691818 p m 0 1)) (X.act.w553964 (w912045.w691818 p m 0 1) Unit) := by
  refine w904492.w628217.w028829 _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [w904492.w628217.w154097, w287769, w904492.w628217.w884748, w406790]; exact hinf.symm
  | coe t =>
    rw [w904492.w628217.w154097, w568067, w904492.w628217.w884748, w406790, w406790]
    exact (w912045.w882877 X zero_ne_one t).symm

open Classical in
private theorem w952274
    (hinf : X.a (w912045.w691818 p m 0 1) • w912045.v004607 X 0 1 ∞ = w912045.v004607 X 0 1 ∞) :
    (w482450 X).v748064 ((0 : w702044 p) : OnePoint (w702044 p)) ((w482450 X).v892529 ((0 : w702044 p) : OnePoint (w702044 p))) =
      (w482450 X).v748064 ((1 : w702044 p) : OnePoint (w702044 p)) ((w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p))) := by
  have e := w194749 X hinf
  have w085608 : (v388146 (p := p)) • ((0 : w702044 p) : OnePoint (w702044 p)) = ((1 : w702044 p) : OnePoint (w702044 p)) := by
    rw [w568067, sub_zero]
  have ms := (w904492.w628217.w870212 (w482450 X) (w482450 X) ((0 : w702044 p) : OnePoint (w702044 p))
    ((w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p))) (v388146 (p := p))).2.2
  have fib : (w482450 X).v892529 ((1 : w702044 p) : OnePoint (w702044 p)) =
      w322504.w842033 (X.act.hom (w912045.w691818 p m 0 1)) (X.act.w553964 (w912045.w691818 p m 0 1) Unit)
        ((w482450 X).v892529 ((0 : w702044 p) : OnePoint (w702044 p))) := by
    rw [← w904492.w628217.w884748, ← e, w904492.w628217.w154097, w085608]
  rw [w085608, e] at ms
  have key : w904492.w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p))
      (w322504.w842033 (X.act.hom (w912045.w691818 p m 0 1)) (X.act.w553964 (w912045.w691818 p m 0 1) Unit)
        ((w482450 X).v892529 ((0 : w702044 p) : OnePoint (w702044 p))))
      ((w482450 X).hom (X.act.hom (w912045.w691818 p m 0 1)) (X.act.w553964 (w912045.w691818 p m 0 1) Unit)) =
      (w482450 X).v748064 ((0 : w702044 p) : OnePoint (w702044 p)) ((w482450 X).v892529 ((0 : w702044 p) : OnePoint (w702044 p))) :=
    w904492.w628217.w199524 _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem w233278 : v657442 (v663444 1 : w617383 p m) ⊓ v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : w617383 p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem w408441 : v657442 (v663444 1 : w617383 p m) ⊓ v657442 ((p : ZMod (p ^ (m + 1))) • (v663444 0 + v663444 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : w617383 p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem w274744 : v657442 (v663444 1 : w617383 p m) ⊔ v657442 ((p : ZMod (p ^ (m + 1))) • (v663444 0 + v663444 1)) =
    v657442 (v663444 1 : w617383 p m) ⊔ v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • v663444 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • v663444 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • v663444 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (v663444 0 + v663444 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem w767689
    (hinf : w912045.v004607 X 0 1 ∞ = X.ζ (v657442 (v663444 1)) ⊞₂ X.ζ (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0))) :
    X.a (w912045.w691818 p m 0 1) • w912045.v004607 X 0 1 ∞ = w912045.v004607 X 0 1 ∞ := by
  have fg := fun v : w617383 p m => (Or.inl (Submodule.fg_span_singleton v) : w480725 (v657442 v))
  rw [hinf, w033884.w658576, X.w217645 _ (fg _), X.w217645 _ (fg _), w650187, w650187, map_smul,
    w912045.w346525 zero_ne_one, w912045.w051470 zero_ne_one]
  have neg : v657442 (-v663444 1 : w617383 p m) = v657442 (v663444 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (v663444 1 : w617383 p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.w727006.mod _ _ (fg _) (fg _), X.w727006.mod _ _ (fg _) (fg _), w233278, w408441, w274744]

theorem w542394
    (hinf : w912045.v004607 X 0 1 ∞ = X.ζ (v657442 (v663444 1)) ⊞₂ X.ζ (v657442 ((p : ZMod (p ^ (m + 1))) • v663444 0)))
    (hsum : w530770 (X.w110838 0).up (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) +
      w530770 (X.w110838 0).w807418 (w912045.v004607 X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : w702044 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ w225675 (w482450 X) ^ 2 - w530770 (w912045.v004607 X 0 1 (a : w702044 p)) (w912045.v004607 X 0 1 (b : w702044 p))) :
    (w482450 X).w106031 ∧ (w482450 X).v201174 ≤ κ ∧
      ∀ t : w702044 p, w225675 (w482450 X) ^ 2 ≤ (w482450 X).v748064 (t : w702044 p) ((w482450 X).v892529 (t : w702044 p)) := by
  have w375690 := w043951 X hgen
  refine ⟨(w518792 p (w592841 p) (w741632 (X.w110838 0).up (w912045.w389865 X 0 1 1) (X.w110838 0).w807418)).fin,
    w272469 X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [w952274 X (w767689 X hinf)]
    exact w551845 X hsum w375690
  by_cases h1 : t = 1
  · subst h1
    exact w551845 X hsum w375690
  exact w081006 X t h0 h1

end Omega
end w439130.w906888.w565755.w569116.w235018
