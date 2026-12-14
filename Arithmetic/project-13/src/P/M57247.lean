module

public import P.M98834

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w034888

variable (F : Flat) {A B ι : Type}

open Classical in
theorem w232670 [Fintype ι] (E : v879065 B) :
    (v879065.w683382 fun _ : ι => E).Loc (E.w501155 Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.w501155 (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.w501155 (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (v879065.w683382 fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = v879065.v602423 (fun _ => E) i y := (v879065.w404492 _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine v879065.Loc.v309051 (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (w801482 (v879065.w683382 fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, v879065.w147781]) fun ω x y _ h => ?_
  · refine (congrArg _ (w902014 _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((w171781 _ _).symm.trans (congrArg w344779 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (v | v)
      exacts [congrFun h.2 v, h.1 v]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | p
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (i : ι) (a : E.X p.2) => if i = p.1 then some a else none)
          (h' (.inr (some p.2)) rfl) (h' (.inl p.2) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (w154526.1 h).trans (hφ _ _)
    exact ((v879065.w230208 (a := fun _ => E) y).trans (v879065.w774410 E Prod.snd Prod.fst _ (n ω.1 y)).symm).le

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))

theorem w816588 {n : ℕ} (e : Fin (n + 1) → v879065 A) (i : Fin (n + 1)) :
    (v879065.v361912 e).w671985 (((e i).mul (v879065.v361912 fun p => e (i.succAbove p))).v663963 (split i)) := by
  refine (v879065.Loc.w757327 (e := v879065.v361912 e) (e' := ((e i).mul (v879065.v361912 fun p => e (i.succAbove p))).v663963 (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (w618816 1)
    (fun ω z => ?_) fun _ z _ => ?_).w373349 ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((v879065.w974871 (e i) (v879065.v361912 fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (v879065.w856518 ..)).trans ((v879065.w856518 e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : v879065 A) (n : ℕ) (l : ℝ)

open Classical in
abbrev v345744 (i : Fin (n + 1)) : v879065 (Fin (n + 1) → A) := v879065.v361912 fun p => if p = i then v879065.v425603 A else c

abbrev w889337 : v879065 (A × (Fin n → A)) := (v879065.v425603 A).mul (v879065.v361912 fun _ : Fin n => c)

theorem w523112 (i : Fin (n + 1)) : (v345744 c n i).w671985 ((w889337 c n).v663963 (split i)) := by
  classical
  have h := w816588 (fun p => if p = i then v879065.v425603 A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h

theorem w591700 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (v345744 c n i).T ω ≠ 0 := by
  classical
  have h (p : Fin (n + 1)) : ∃ ω x, (if p = i then v879065.v425603 A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact w854155.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : w930260 :=
  w482381 l (fun _ : Unit => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 A) (v345744 c n) fun _ _ => 1

theorem w033771 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h₁ : (v908891 l (v879065.v425603 _) (v345744 c n 0)).T ≠ 0 := w023125 l (w591700 c n hc 0)
  have h₂ := ((w264072 (v879065.w780931 fun _ : Fin (n + 1) => A).2 (v879065.w671985.v419109 _)).trans
    (w496478 (fun _ : Unit => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 A) (v345744 c n) () 0)).v915263 h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((w549878 _ _ _ _ z).symm.trans_ne hz)⟩

abbrev w664484 : v879065 (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((w889337 c n).w501155 Prod.snd Prod.fst fun o : Option (w889337 c n).L => o.elim 0 (w889337 c n).d).v663963
    fun ω => (ω.1, split ω.1 ω.2)

abbrev w498970 : w930260 := v796793 l (v879065.v425603 _) (w664484 c n) fun β α => w344779 (β = α.2)

open Classical in
theorem w254371 [Fintype ι] [Fintype B] (t : v879065 B) (U : v879065 (ι × B)) :
    (v796793 l (v879065.w683382 fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).w671985
      (v796793 l t U fun β α => w344779 (β = α.2)) := by
  rw [← w634353 l (v879065.w683382 fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => w344779 (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (w986831 (v879065.w058669 (fun _ : Unit => t) ()) (v879065.Loc.v419109 U) _).w373349

theorem w012831 : (row c n l).w671985
    ((w498970 c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  have h : (v879065.w683382 fun i : Fin (n + 1) => (w889337 c n).v663963 (split i)).Loc (w664484 c n) :=
    (w232670 (w889337 c n)).v663963 fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)
  exact (w590455 (fun _ => (v879065.w780931 fun _ : Fin (n + 1) => A).1) (w523112 c n) _).trans
    (w930260.w671985.up ((w986831 (v879065.Loc.v419109 _) h _).w373349.trans (w254371 l _ _)) _)

abbrev w242596 : w930260 := (sym c (v879065.v425603 A) n l 0).w426217 (M := Fin (n + 1)) (w513419 c (v879065.v425603 A) n l 0)
  (fun i => i) (w889337 c n).d

theorem w901697 : (w498970 c n l).w671985 (w242596 c n l) := by
  let ψ (z : ∀ v, (w498970 c n l).X v) : ∀ v, (sym c (v879065.v425603 A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine w933345 (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o : Option (w889337 c n).L) : Fin (n + 1) := z (.inr (.inr o))
    let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (w664484 c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, w344779 (β = α.2) * w344779 (top (ψ z) = β) * g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (w308912 ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, w013819, w902014]
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (w656982 fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((w184558 _).trans (congrArg₂ (· * ·) (congrArg w344779 (propext ?_)) (w625279 _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((w008458 ..).trans ((congrArg₂ (· + ·) (w004285 _) (v879065.w774410 ..)).trans ((zero_add _).trans
      ((v879065.w974871 ..).trans ((congrArg _ (v879065.w856518 ..)).trans (Eq.symm ?_)))))).le
    exact (w930260.w587317 ..).trans (w346341 _)

variable {c} in
theorem w352254 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.w570589 ≤ R) :
    (row c n l).w830936 F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (v879065.v425603 A) n l 0).w830936 F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.w806102.trans hR
  have h₁ := ((w012831 c n l).trans ((w901697 c n l).up _)).w015842 F (w033771 c n l hc)
  have h₂ := w610657 F (M := Fin (n + 1)) (sym c (v879065.v425603 A) n l 0) (w526162 n l 0 hc w854155)
    (w513419 c (v879065.v425603 A) n l 0) (fun i => i) (w889337 c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.w920438 v).trans hR)])
  rw [w930260.w221883, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end w357961.v174784.w034888
