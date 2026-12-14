module

public import P.M24249

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] {G : ℝ}

theorem w669831 (ψ : w838692 P B G) {S : w889322 B Z' W' V X'} {T : w889322 B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v))
    (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : w889322 B Z' W' V X := fun z w x => T (fun b => e (z b)) (fun b => k (w b)) x
  have hU : U ≠ 0 := fun h0 => hS <| funext fun z => funext fun w => funext fun x =>
    (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) fun v => g v (x v))
  refine (ψ.res y ⟨fun v a b => if b = g v a then 1 else 0, fun z w x => ?_⟩ hS).trans
    (ψ.step y ⟨fun _ => e.symm, fun _ _ w => k w, fun _ _ _ => 1, fun z w x => ?_⟩ hU)
  · rw [h, w713528 (fun _ _ => 1) g]
    simp [U]
  · rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · exact fun z' _ hz => if_neg fun h' => hz (funext fun b => e.symm_apply_eq.1 (h' b))
    · simp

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
      ∀ j, x (.inr j) = ((z (D.w860584 j)).2, x (.inl (.inr (.inr (.inl j)))),
        x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def w076362 : D.J ⊕ D.J → Bool → w478944 D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def w925063 : V ⊕ w396639 D → w478944 D V := Sum.elim (fun v => .inl (.inl v)) (w484628 D)

variable [Fintype w084172] [Nonempty w084172] [Fintype w806956] [Nonempty w806956] [∀ j, Fintype (Dc j)]
  [∀ j, Nonempty (Dc j)]

instance w060428 (p : w478944 D V) : Fintype (w701001 D w084172 w806956 Dc X p) :=
  inferInstanceAs (Fintype (w933840 (w933840 X (w933840 (fun _ => w084172) (w933840 Dc fun _ => w806956)))
    (fun j => w084172 × Dc j × w806956) p))

open Classical in
def w042040 (T : w889322 B Z W V X) : w889322 B ((Z × w084172) × Unit) (W × Unit) (w478944 D V) fun _ =>
    (∀ p, w933840 X (fun _ : w396639 D => w084172) p) × ∀ e, w933840 Dc (fun _ : D.J => w806956) e :=
  ((T.v829320 (w925635 D) fun _ => (univ : Finset w084172)).push (w925063 D)).w595371
    (w889322.w842520 B (w372561 (w076362 D) (w933840 Dc fun _ => w806956)))

def w030617 : ∀ p : w478944 D V, (∀ p, w933840 X (fun _ : w396639 D => w084172) p) ×
    (∀ e, w933840 Dc (fun _ : D.J => w806956) e) → w701001 D w084172 w806956 Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c =>
    if h : D.w263723 a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary w084172
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem w895196 (T : w889322 B Z W V X) (z w x) : w042040 D w084172 w806956 Dc T z w x =
    v482225 D w084172 w806956 Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => w030617 D w084172 w806956 Dc p (x p) := by
  classical
  simp only [w042040, v482225, w889322.w595371, w889322.push, w889322.v829320, w889322.w842520, w357961.w595371, w357961.push, w372561,
    mem_univ, implies_true, true_and, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => ?_, fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · have := h1 (.inl ⟨a, ha⟩)
    simp only [w030617, dif_pos ha]
    exact this
  · exact Prod.ext (h1 (.inr j)) (Prod.ext (h2 (.inl j)).symm (h2 (.inr j)))
  · rintro (⟨a, ha⟩ | j)
    · have := h1 a ha
      simp only [w030617, dif_pos ha] at this
      exact this
    · exact congrArg Prod.fst (h2 j)
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)

omit [Fintype B][DecidableEq B][Fintype Z][Fintype W][Fintype V][DecidableEq V][∀v,Fintype (X v)] in
theorem w832377 {A : Type} {T : w889322 B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.v829320 node (fun _ => (univ : Finset w084172)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  have m := Classical.arbitrary w084172
  refine Function.ne_iff.2 ⟨fun b => (z b, m), Function.ne_iff.2 ⟨w, Function.ne_iff.2
    ⟨Sum.rec (motive := fun p => w933840 X (fun _ => w084172) p) x fun _ => m, ?_⟩⟩⟩
  simp only [w889322.v829320]
  rw [if_pos ⟨fun _ => mem_univ _, fun _ => rfl⟩]
  exact hx

theorem w741059 {V' : Type} [Fintype V'] [DecidableEq V'] {T : w889322 B Z W V X} (h0 : T ≠ 0)
    (f : V → V') : T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨z, Function.ne_iff.2 ⟨w, w357961.w081962 hw f⟩⟩

theorem w364737 : ∀ e, Nonempty (w933840 Dc (fun _ : D.J => w806956) e) := by
  rintro (j | j)
  · exact inferInstanceAs (Nonempty (Dc j))
  · exact inferInstanceAs (Nonempty w806956)

open Classical in
theorem w987507 : w372561 (w076362 D (V := V)) (w933840 Dc fun _ => w806956) ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ e => (w364737 D w806956 Dc e).some, by simp [w372561]⟩

theorem w505263 {T : w889322 B Z W V X} (h0 : T ≠ 0) : w042040 D w084172 w806956 Dc T ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ :=
    Function.ne_iff.1 (w741059 (w832377 w084172 h0 (w925635 D)) (w925063 D))
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨fun b => (z b, ()), Function.ne_iff.2
    ⟨fun b => (w b, ()), w357961.w085598 hw (w987507 D w806956 Dc)⟩⟩

theorem w222984 {T : w889322 B Z W V X} (h0 : T ≠ 0) : v482225 D w084172 w806956 Dc T ≠ 0 := fun h =>
  w505263 D w084172 w806956 Dc h0 <| funext fun z => funext fun w => funext fun x =>
    (w895196 D w084172 w806956 Dc T z w x).trans (congrFun (congrFun (congrFun h _) _) _)

theorem w699104 (hG : 0 < G) (ψ : w838692 P B G) {F : v412880 P} (hF : ψ.w024565 F id id)
    {T : w889322 B Z W V X} (h0 : T ≠ 0) (π : w478944 D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // w925635 D h = b} => π (w484628 D h)) * Real.log (Fintype.card w084172) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) *
          Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card w806956)) ≤
      ψ.val (v482225 D w084172 w806956 Dc T) π := by
  classical
  haveI := w364737 D w806956 Dc
  have hL := w832377 w084172 h0 (w925635 D)
  have hW : w889322.w842520 B (w372561 (w076362 D (V := V)) (w933840 Dc fun _ => w806956)) ≠ 0 := fun h =>
    w987507 D w806956 Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ w925063 D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (w484628 D h) :=
    funext fun p => by cases p <;> rfl
  have w033666 := hF (w372561 (w076362 D (V := V)) (w933840 Dc fun _ => w806956)) π
  rw [Function.id_comp] at w033666
  refine le_trans (le_of_eq ?_) (w669831 ψ (Equiv.prodUnique (Z × w084172) Unit) Prod.fst
    (w030617 D w084172 w806956 Dc) (w895196 D w084172 w806956 Dc T) (w505263 D w084172 w806956 Dc h0) π)
  rw [w042040, ψ.mul π (w741059 hL _) hW, ψ.push _ π hL, hπ,
    ψ.w818447 hG h0 _ _ _ (fun _ => (univ : Finset w084172)) fun _ => univ_nonempty,
    w033666, F.w372561, Fintype.sum_sum_type, card_univ, sum_mul, sum_add_distrib]
  rfl

end w357961.v174784.w283413
