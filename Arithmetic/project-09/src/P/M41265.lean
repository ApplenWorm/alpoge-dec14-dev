module

public import P.M00860

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem w930260.w240276 (a : w930260) (c : ℝ) (x) : (a.up c).v764731 x = a.v764731 x + c := (add_assoc _ _ _).symm

theorem w930260.w671985.up {a b : w930260} (h : a.w671985 b) (c : ℝ) : (a.up c).w671985 (b.up c) :=
  Relation.ReflTransGen.lift (w930260.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.w240276 c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.w240276 c x').symm)⟩) _ _ h

theorem w930260.w305562 (G : ℝ) (a : w930260) (wt : ∀ v, a.X v → ℝ) (w579066 : ℝ) (h : ∀ x, (a.w511638 a.y wt w579066).v764731 x = a.v764731 x) :
    (a.w511638 a.y wt w579066).ex F G = a.ex F G :=
  w930260.w380113 F G
    (w930260.w671985.w071958 id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (w930260.w671985.w071958 id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem w930260.w189544 (G : ℝ) (a : w930260) (c : v297605) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.w006697 F h c)).trans
      (ite_eq_right h).symm)

theorem w930260.w142602 {F F' : Flat} (h : w012116 F F') (G : ℝ) (a : w930260) : a.ex F' G = a.v388146.ex F G := by
  rw [w930260.ex, w930260.w260405 h]
  rfl

theorem w930260.w045268 (G : ℝ) {a : w930260} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def v879065.shift (e : v879065 A) (p : v297605) : v879065 A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem v879065.Loc.shift {e e' : v879065 A} (h : e.Loc e') (p : v297605) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, w948785 hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem w008458 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (z) :
    (v796793 s t u k).v764731 z = t.v764731 (fun l => z (.inl l)) + u.v764731 fun l => z (.inr l) := v879065.w974871 t u z

private theorem w195494 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (z) :
    (v796793 s t u k).T z = (((t.shift !₂[0, s]).mul u).v957874 fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem w986831 {s : ℝ} {t t' : v879065 B} {u u' : v879065 A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (v796793 s t u k).v155653 (v796793 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').v957874 fun _ : Unit => Function.uncurry k
  exact w930260.w025644 hK (fun x => (w195494 s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (w195494 s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((w195494 s t' u' k x').symm.trans_ne h₀)

theorem w167854 {s : ℝ} {t t' : v879065 B} {u u' : v879065 A} (h : t.w671985 t') (h' : u.w671985 u') (k : B → A → ℚ) :
    (v796793 s t u k).w671985 (v796793 s t' u' k) :=
  w930260.w671985.trans (Relation.ReflTransGen.lift (v796793 s · u k)
      (fun _ _ h => w986831 (v879065.w371529.1 h).2 (v879065.Loc.v419109 u) k) _ _ h)
    (Relation.ReflTransGen.lift (v796793 s t' · k)
      (fun _ _ h => w986831 (v879065.Loc.v419109 t') (v879065.w371529.1 h).2 k) _ _ h')

theorem w634353 (s : ℝ) (t : v879065 B) (u : v879065 A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    v796793 s (t.v663963 φ) (u.v663963 ψ) k' = v796793 s t u k := by
  refine congrArg (v796793 s t u k).w488279 (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem w623743 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) :
    v796793 s t u k = v796793 s t (u.v957874 k) fun β β' => w344779 (β = β') := by
  refine congrArg (v796793 s t u k).w488279 (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (w902014 β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem w213128 {s : ℝ} (t : v879065 B) {u : v879065 A} {u' : v879065 A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.v957874 k).Loc (u'.v957874 k')) : (v796793 s t u k).v155653 (v796793 s t u' k') := by
  rw [w623743 s t u, w623743 s t u']
  exact w986831 (v879065.Loc.v419109 t) h _

theorem w376915 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (c c' : ℝ) :
    v796793 s (t.up c) (u.up c') k = (v796793 s t u k).up (c + c') :=
  congrArg ((v796793 s t u k).w511638 (v796793 s t u k).y (v796793 s t u k).wt) (add_add_add_comm ..)

theorem w039487 (s : ℝ) (t : v879065 B) (u : v879065 A) (c : ℚ) (k : B → A → ℚ) :
    (v796793 s t u fun β α => c * k β α).w671985 (v796793 s t u k) := by
  refine (w213128 t (v879065.Loc.w757327 (e := u.v957874 fun β α => c * k β α) (e' := u.v957874 k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (w618816 c) (fun β x => ?_) fun _ _ _ => le_rfl)).w373349
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem w217479 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (p q : v297605)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((v796793 s t u k).shift p).w671985 ((v796793 (-s) u t fun α β => k β α).shift q) := by
  refine w930260.w671985.w071958 Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((w008458 s t u k z).trans (Eq.symm ((w008458 (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem w821707 (G s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) :
    (v796793 s t u k).ex F G = (v796793 (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : v297605) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : v297605) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := w217479 (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← w930260.w189544 F G _ 0, w930260.w380113 F G (w217479 s t u k _ _ h h') h₂, w930260.w189544]

theorem w594142 (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) :
    (v796793 s t u k).v388146 = v796793 (-s) t.v388146 u.v388146 k := by
  refine congrArg (fun y => (v796793 s t u k).w511638 y (v796793 s t u k).wt (v796793 s t u k).w579066) (funext ?_)
  rintro (l | l)
  · change w375664 (t.d l + !₂[0, s]) = w375664 (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [w375664, add_comm]
  · rfl

end w357961.v174784
