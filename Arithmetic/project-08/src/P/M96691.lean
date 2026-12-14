module

public import P.M24249

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {G : ℝ}

theorem w669831 (ψ : w838692 P B G) {S : w889322 B Z' W' V X'} {T : w889322 B Z W V X} (e : Z' ≃ Z) (k : W' → W)
    (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : w889322 B Z' W' V X := fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU : U ≠ 0 := fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres : S.v949032 U := ⟨fun v a c => if c = g v a then 1 else 0, fun z w x => by
    rw [w713528 (fun _ _ => 1) g, prod_const_one, one_mul, h]⟩
  have w424931 : U.v155653 T := ⟨fun _ => e.symm, fun _ _ => k, fun _ _ _ => 1, fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun w264725 => hz (funext fun b => ?_)
      rw [← w264725 b, e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y w424931 hU)

variable (D : w974874 B)

abbrev w396639 : Type := {a : D.A // D.w263723 a = none} ⊕ D.J

def w925635 : w396639 D → B := Sum.elim (fun a => D.node a) D.w860584

abbrev w478944 (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def w484628 : w396639 D → w478944 D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (w084172 w806956 : Type) (Dc : D.J → Type)

@[reducible] def w701001 (X : V → Type) : w478944 D V → Type :=
  w933840 (w933840 X (w933840 (fun _ => w084172) (w933840 Dc fun _ => w806956))) fun j => w084172 × Dc j × w806956

def v482225 (T : w889322 B Z W V X) : w889322 B (Z × w084172) W (w478944 D V) (w701001 D w084172 w806956 Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.w263723 a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.w860584 j)).2, x (.inl (.inr (.inr (.inl j)))), x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def w076362 : D.J ⊕ D.J → Bool → w478944 D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def w925063 : V ⊕ w396639 D → w478944 D V := Sum.elim (fun v => .inl (.inl v)) (w484628 D)

variable [Fintype w084172] [Nonempty w084172] [Fintype w806956] [Nonempty w806956] [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

instance w060428 (p : w478944 D V) : Fintype (w701001 D w084172 w806956 Dc X p) :=
  inferInstanceAs (Fintype (w933840 (w933840 X (w933840 (fun _ => w084172) (w933840 Dc fun _ => w806956))) (fun j => w084172 × Dc j × w806956) p))

open Classical in
def w042040 (T : w889322 B Z W V X) : w889322 B ((Z × w084172) × Unit) (W × Unit) (w478944 D V) fun _ =>
    (∀ p, w933840 X (fun _ : w396639 D => w084172) p) × ∀ e, w933840 Dc (fun _ : D.J => w806956) e :=
  ((T.v829320 (w925635 D) fun _ => (univ : Finset w084172)).push (w925063 D)).w595371
    (w889322.w842520 B (w372561 (w076362 D) (w933840 Dc fun _ => w806956)))

def w030617 : ∀ p : w478944 D V, (∀ p, w933840 X (fun _ : w396639 D => w084172) p) × (∀ e, w933840 Dc (fun _ : D.J => w806956) e) →
    w701001 D w084172 w806956 Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c => if h : D.w263723 a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary w084172
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem w895196 (T : w889322 B Z W V X) (z w x) : w042040 D w084172 w806956 Dc T z w x =
    v482225 D w084172 w806956 Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => w030617 D w084172 w806956 Dc p (x p) := by
  classical
  have hcap : ∀ a (h : D.w263723 a = none), w030617 D w084172 w806956 Dc (X := X) (.inl (.inr (.inl a))) (x _) =
      (x (w925063 D (.inr (.inl ⟨a, h⟩)))).1 (.inr (.inl ⟨a, h⟩)) := fun a h => dite_eq_left h
  simp only [w042040, w889322.w595371, w357961.w595371, w889322.push, w357961.push, w889322.v829320, w889322.w842520, w372561, v482225, mem_univ,
    implies_true, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a, ha⟩)), fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a, ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w832377 {A : Type} {T : w889322 B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.v829320 node (fun _ => (univ : Finset w084172)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  let l : w084172 := Classical.arbitrary w084172
  let x' : ∀ p, w933840 X (fun _ : A => w084172) p := fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have := congrFun (congrFun (congrFun h fun b => (z b, l)) w) x'
  simp only [w889322.v829320, mem_univ, implies_true, x', and_self, ite_true] at this
  exact hx this

theorem w741059 {V' : Type} [Fintype V'] [DecidableEq V'] {T : w889322 B Z W V X} (h0 : T ≠ 0) (f : V → V') :
    T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => w081962 hw f (congrFun (congrFun h z) w)

theorem w782696 {T : w889322 B Z W V X} (h0 : T ≠ 0) {S : (∀ v, X' v) → ℚ} (hS : S ≠ 0) :
    T.w595371 (w889322.w842520 B S) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => w085598 hw hS (congrFun (congrFun h fun b => (z b, ())) fun b => (w b, ()))

theorem w364737 : ∀ e, Nonempty (w933840 Dc (fun _ : D.J => w806956) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty w806956)

open Classical in
theorem w987507 : w372561 (w076362 D (V := V)) (w933840 Dc fun _ => w806956) ≠ 0 := fun h => by
  have := w364737 D w806956 Dc
  simpa [w372561] using congrFun h fun _ _ => Classical.arbitrary _

theorem w505263 {T : w889322 B Z W V X} (h0 : T ≠ 0) : w042040 D w084172 w806956 Dc T ≠ 0 := by
  classical
  exact w782696 (w741059 (w832377 w084172 h0 _) _) (w987507 D w806956 Dc)

theorem w222984 {T : w889322 B Z W V X} (h0 : T ≠ 0) : v482225 D w084172 w806956 Dc T ≠ 0 := fun h =>
  w505263 D w084172 w806956 Dc h0 (by
    funext z w x
    rw [w895196, h]
    rfl)

theorem w699104 (hG : 0 < G) (ψ : w838692 P B G) {F : v412880 P} (hF : ψ.w024565 F id id) {T : w889322 B Z W V X}
    (h0 : T ≠ 0) (π : w478944 D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // w925635 D h = b} => π (w484628 D h)) * Real.log (Fintype.card w084172) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) * Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card w806956)) ≤
      ψ.val (v482225 D w084172 w806956 Dc T) π := by
  classical
  have := w364737 D w806956 Dc
  refine le_trans (le_of_eq ?_) (w669831 ψ (Equiv.prodUnique _ Unit) Prod.fst (w030617 D w084172 w806956 Dc)
    (w895196 D w084172 w806956 Dc T) (w505263 D w084172 w806956 Dc h0) π)
  have hw : w889322.w842520 B (w372561 (w076362 D (V := V)) (w933840 Dc fun _ => w806956)) ≠ 0 := fun h =>
    w987507 D w806956 Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ w925063 D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (w484628 D h) := by
    funext p
    cases p <;> rfl
  have hF' := hF (w372561 (w076362 D (V := V)) (w933840 Dc fun _ => w806956)) π
  rw [Function.id_comp, F.w372561, Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [w042040, ψ.mul π (w741059 (w832377 w084172 h0 _) _) hw, ψ.push _ _ (w832377 w084172 h0 _), hπ,
    ψ.w818447 hG h0 _ _ _ _ fun _ => univ_nonempty, hF', sum_mul]
  rfl

end w357961.v174784.w283413
