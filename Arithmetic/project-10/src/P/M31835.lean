module

public import P.M62067

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w356819
open v879065
variable {A B : Type} (F : Flat) {R : ℝ}

def v791700 (Y : w930260) : v879065 Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, w579066 := Y.w579066 }

def w453731 (e : v879065 A) (Y : w930260) : v879065 A := (e.mul (v791700 Y)).v663963 (·, ())

theorem w710189 (e : v879065 A) (Y : w930260) (z) :
    (w453731 e Y).v764731 z = e.v764731 (fun l => z (.inl l)) + Y.v764731 fun v => z (.inr v) := w974871 e (v791700 Y) z

theorem w634696 (e : v879065 A) (Y : w930260) (c : ℝ) : (w453731 e Y).up c = w453731 (e.up c) Y :=
  congrArg (fun w => { w453731 e Y with w579066 := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem w051399 (e : v879065 A) (Y : w930260) (f : v879065 B) : ((w453731 e Y).mul f).w671985 (w453731 (e.mul f) Y) := by
  refine w671985.w071958 (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((w974871 ..).trans ((congrArg (· + _) (w710189 ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((w710189 ..).trans (congrArg (· + _) (w974871 ..)))

theorem w448468 (f : v879065 B) (e : v879065 A) (Y : w930260) : (f.mul (w453731 e Y)).w671985 (w453731 (f.mul e) Y) := by
  refine w671985.w071958 (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((w974871 ..).trans ((congrArg (_ + ·) (w710189 ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((w710189 ..).trans (congrArg (· + _) (w974871 ..)))

theorem w427479 {e e' : v879065 A} (h : e.w671985 e') (Y : w930260) : (w453731 e Y).w671985 (w453731 e' Y) :=
  (h.mul (w671985.v419109 _)).v663963 _

theorem w973501 (s : ℝ) (t : v879065 B) (Y : w930260) (u : v879065 A) (k : B → A → ℚ) :
    (v796793 s (w453731 t Y) u k).w671985 ((v796793 s t u k).mul (Y.shift !₂[0, s])) := by
  refine w930260.w671985.w071958 (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((w008458 ..).trans ((congrArg (· + _) (w710189 ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((w190916.w974871 ..).trans (congrArg (· + _) (w008458 ..)))

theorem w308912 (ω : A) (z) : (v425603 A).T ω z = w344779 (z () = ω) := (w184558 1).trans (mul_one _)

theorem w291813 (z) : (v425603 A).v764731 z = 0 := (add_zero _).trans sum_const_zero

theorem w812262 (s : ℝ) (τ : v879065 A) (z) : (v796793 s τ (v425603 A) fun β α => w344779 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (w902014 β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (w308912 ..)).trans (mul_comm ..)).trans (w902014 ..)

theorem w351960 (s : ℝ) (τ : v879065 A) :
    (τ.shift !₂[0, s]).Loc (w453731 (v425603 A) (v796793 s τ (v425603 A) fun β α => w344779 (β = α))) := by
  refine Loc.v309051 (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => w344779 ((x' (.inr (.inr ())) : A) = x' (.inl ())) * w344779 ((fun l => x' (.inr (.inl l))) = x))
    (w118756 (w509897.v509008 (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (w801482 (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (w308912 ω fun l => x (.inl l)) (w812262 s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (w013819 (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((w171781 ..).symm.trans (congrArg w344779 (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (w013819 (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg w344779 (propext Prod.ext_iff)).trans (w171781 ..))
  · obtain rfl : p.2 = x := w154526.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((w710189 ..).trans ((congrArg₂ (· + ·) (w291813 _) (w008458 ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (w291813 _)).trans (add_zero _))

theorem w104303 (s s' : ℝ) (t u : v879065 A) :
    (v908891 (s + s') t u).w671985 ((v908891 s (v425603 A) u).mul ((v908891 s' t (v425603 A)).shift !₂[0, s])) := by
  have h₁ (k) : v796793 (s + s') t u k = v796793 s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (v796793 s t u k).w511638 y (v796793 s t u k).wt (v796793 s t u k).w579066) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : w930260) (c c' : ℝ) (p : v297605) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with w579066 := w }) (add_add_add_comm ..)
  rw [w845403, w845403, w845403, h₁, h₂, add_mul, neg_add]
  exact ((w986831 (w351960 s' t) (Loc.v419109 u) _).w373349.trans (w973501 ..)).up _

theorem w836453 (τ : v879065 A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : w930260, Y.T ≠ 0 ∧ Y.w830936 F = τ.w464261 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.w671985 (w453731 (v425603 A) Y) := by
  have h0 : (!₂[0, 0] : v297605) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (v796793 0 τ (v425603 A) fun β α => w344779 (β = α)).T = 0
  ·
    have w551961 (ω x) : τ.T ω x = 0 := (w812262 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(w930260.v791575 Unit τ.d).up (τ.w464261 F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.w373349 ⟨_, w618816 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [w930260.w221883, w930260.w383758]
    · simp [w551961]
  · have e := w351960 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [v879065.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.w373349 fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [v879065.w464261, w845403, w930260.w221883, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end w357961.v174784.w356819
