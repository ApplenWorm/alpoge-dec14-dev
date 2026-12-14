module

public import P.M62067

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w356819
open v879065
variable {A B : Type} (F : Flat) {R : ℝ}

def v791700 (Y : w930260) : v879065 Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, w579066 := Y.w579066 }

def w453731 (e : v879065 A) (Y : w930260) : v879065 A := (e.mul (v791700 Y)).v663963 (·, ())

theorem w710189 (e : v879065 A) (Y : w930260) (z) :
    (w453731 e Y).v764731 z = e.v764731 (fun l => z (.inl l)) + Y.v764731 fun v => z (.inr v) := by
  simp only [w453731, v879065.v764731, v879065.mul, v879065.v663963, v791700, w930260.v764731]; erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem w634696 (e : v879065 A) (Y : w930260) (c : ℝ) : (w453731 e Y).up c = w453731 (e.up c) Y := by
  simp only [w453731, v879065.up, v879065.mul, v879065.v663963]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem w051399 (e : v879065 A) (Y : w930260) (f : v879065 B) :
    ((w453731 e Y).mul f).w671985 (w453731 (e.mul f) Y) := by
  refine w671985.w071958
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [w453731, v879065.v764731, v879065.mul, v879065.v663963, v791700, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem w448468 (f : v879065 B) (e : v879065 A) (Y : w930260) :
    (f.mul (w453731 e Y)).w671985 (w453731 (f.mul e) Y) := by
  refine w671985.w071958
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [w453731, v879065.v764731, v879065.mul, v879065.v663963, v791700, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem w427479 {e e' : v879065 A} (h : e.w671985 e') (Y : w930260) : (w453731 e Y).w671985 (w453731 e' Y) :=
  (h.mul (w671985.v419109 _)).v663963 _

theorem w973501 (s : ℝ) (t : v879065 B) (Y : w930260) (u : v879065 A) (k : B → A → ℚ) :
    (v796793 s (w453731 t Y) u k).w671985 ((v796793 s t u k).mul (Y.shift !₂[0, s])) := by
  refine w930260.w671985.w071958
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun z => ?_)
    (fun z _ => le_of_eq ?_)
  · simp [v796793, w930260.mul, w930260.shift, w930260.w511638, w453731, v879065.mul, v879065.v663963, v791700, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [v796793, w930260.v764731, w930260.mul, w930260.shift, w930260.w511638, w453731, v879065.mul, v879065.v663963, v791700]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r => by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem w308912 (ω : A) (z) : (v425603 A).T ω z = w344779 (z () = ω) := rfl

theorem w291813 (z) : (v425603 A).v764731 z = 0 := by simp [v879065.v764731, v425603]

theorem w812262 (s : ℝ) (τ : v879065 A) (z) : (v796793 s τ (v425603 A) fun β α => w344779 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  simp only [v796793, w308912, mul_assoc, w902014]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h => by
    rw [w656982 fun e => h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (w784055 rfl)).trans (mul_one _))

theorem w351960 (s : ℝ) (τ : v879065 A) :
    (τ.shift !₂[0, s]).Loc (w453731 (v425603 A) (v796793 s τ (v425603 A) fun β α => w344779 (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (w453731 (v425603 A) (v796793 s τ (v425603 A) fun β α => w344779 (β = α))).X l :=
    fun ω p l => match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.v309051 (P := fun _ => A × ∀ l, τ.X l) n (fun _ p => τ.T p.1 p.2) (fun ω x' => ?_)
    (K := fun x x' => w344779 (x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ())) ∧
      ∀ l, x' (Sum.inr (Sum.inl l)) = x l)) ?_ (fun ω x => ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (Sum.inl ()) = ω ∧
        p = (x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) := by
      refine fun p => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ => ?_⟩
      subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩
      exacts [h, rfl, rfl]
    rw [Fintype.sum_eq_single ((x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) :
      A × ∀ l, τ.X l) fun p hp => by rw [w656982 fun h => hp ((hn p).1 h).2, zero_mul]]
    simp only [hn]
    exact congrArg₂ (· * ·) (congrArg w344779 (propext (and_iff_left rfl))).symm
      (w812262 s τ fun v => x' (Sum.inr v))
  · refine w801482 (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (X' := (w453731 (v425603 A) (v796793 s τ (v425603 A) fun β α => w344779 (β = α))).X)
      (fun j x x' => match j with
        | none => x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ()))
        | some l => x' (Sum.inr (Sum.inl l)) = x l)
      (fun j => ?_) (fun x x' => ?_)
    · rcases j with _ | l <;> intro x₁ x₂ x₁' x₂' h h'
      · simp only [h' (Sum.inl ()) rfl, h' (Sum.inr (Sum.inr ())) rfl]
      · simp only [h' (Sum.inr (Sum.inl l)) rfl, h l rfl]
    · simp [Option.forall]
  · erw [Fintype.sum_eq_single (ω, x) fun p hp => ?_]
    · show τ.T ω x = w344779 (ω = ω ∧ ∀ l, x l = x l) * τ.T ω x
      rw [w784055 (show ω = ω ∧ ∀ l, x l = x l from ⟨rfl, fun _ => rfl⟩), one_mul]
    · exact mul_eq_zero_of_left (w656982 fun h => hp (Prod.ext h.1.symm (funext h.2))) _
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain ⟨rfl, h⟩ : ω = p1 ∧ ∀ l, p2 l = x l := w154526.1 hK
    obtain rfl := funext h
    refine le_of_eq ?_
    rw [w710189]
    simp only [w930260.v764731, v796793, v879065.v764731, v879065.shift, v425603]; erw [Fintype.sum_sum_type]
    simp [n]; rfl

theorem w104303 (s s' : ℝ) (t u : v879065 A) :
    (v908891 (s + s') t u).w671985 ((v908891 s (v425603 A) u).mul ((v908891 s' t (v425603 A)).shift !₂[0, s])) := by
  have hl : (v796793 (s + s') t u fun β α => w344779 (β = α)) =
      v796793 s (t.shift !₂[0, s']) u fun β α => w344779 (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp only [v796793, v879065.shift, this, add_assoc]; rfl
  have h := (((w986831 (w351960 s' t) (Loc.v419109 u) fun β α => w344779 (β = α)).w373349).trans
    (w973501 s (v425603 A) _ u _)).up (-((s + s') * Real.log (Fintype.card A)))
  rw [← hl] at h
  rw [w845403, w845403, w845403]
  convert h using 1
  simp only [w930260.mul, w930260.up, w930260.shift, w930260.w511638]; congr 1; ring

theorem w836453 (τ : v879065 A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : w930260, Y.T ≠ 0 ∧ Y.w830936 F = τ.w464261 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.w671985 (w453731 (v425603 A) Y) := by
  have h0 : (!₂[0, 0] : v297605) = 0 := by ext i; fin_cases i <;> simp
  by_cases hT : (v796793 0 τ (v425603 A) fun β α => w344779 (β = α)).T = 0
  · have w951511 : ∀ ω x, τ.T ω x = 0 := fun ω x => by
      simpa [w812262] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(w930260.v791575 Unit τ.d).up (τ.w464261 F), ?_, ?_, hτ,
      Loc.w373349 ?_ fun l => .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ => (); simp [w930260.v791575, w930260.up] at this
      exact one_ne_zero this
    · rw [w930260.w221883, w930260.w383758]; simp
    · exact ⟨_, w618816 0, fun ω x => by simp [w951511], fun _ _ _ _ h => absurd rfl h⟩
  · refine ⟨_, hT, by simp [v879065.w464261, w845403, w930260.w221883], ?_, ?_⟩
    · rintro (l | ⟨⟩)
      · simpa [v796793, h0] using hτ l
      · show ‖(0 : v297605)‖ ≤ R; simpa using hR
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [v879065.shift, h0]
      exact (hs ▸ w351960 0 τ).w373349 fun  l =>
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end w357961.v174784.w356819
