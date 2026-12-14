import P.M50358
import P.M52454

namespace w823596.w439952

open Polynomial Filter

variable {Ω : Type} [Field Ω] {P O : Set Ω}

abbrev v792976 (Ω : Type) := Germ (hyperfilter ℕ : Filter ℕ) Ω

def star (P : Set Ω) : Set (v792976 Ω) := {x | x.LiftPred (· ∈ P)}

theorem w723007 (w : ℕ → ℕ → Ω) (t : v425721) :
    (t.eval fun i => (w i : v792976 Ω)) = ((fun m => t.eval fun i => w i m : ℕ → Ω) : v792976 Ω) := by
  induction t with
  | var i => rfl
  | nat n => rfl
  | add a b h h' => rw [v425721.eval, h, h']; rfl
  | mul a b h h' => rw [v425721.eval, h, h']; rfl
  | neg a h => rw [v425721.eval, h]; rfl
  | inv a h => rw [v425721.eval, h]; rfl

omit [Field Ω] in
theorem w401820 (x : ℕ → Ω) (w : ℕ → ℕ → Ω) :
    (fun i => Nat.casesOn i (x : v792976 Ω) fun i => (w i : v792976 Ω) : ℕ → v792976 Ω) =
      fun i => ((fun m => (Nat.casesOn i (x m) fun i => w i m : Ω) : ℕ → Ω) : v792976 Ω) :=
  funext fun i => by cases i <;> rfl

theorem w418405 (φ : w651995) (w : ℕ → ℕ → Ω) : (φ.w165908 (star P) (star O) fun i => (w i : v792976 Ω)) ↔
    ∀ᶠ m in hyperfilter ℕ, φ.w165908 P O fun i => w i m := by
  induction φ generalizing w with
  | eq a b => rw [w651995.w165908, w723007, w723007]; exact Germ.coe_eq
  | base a => rw [w651995.w165908, w723007]; rfl
  | int a => rw [w651995.w165908, w723007]; rfl
  | not φ ih => exact (not_congr (ih w)).trans Ultrafilter.eventually_not.symm
  | and φ ψ ih ih' => exact (and_congr (ih w) (ih' w)).trans eventually_and.symm
  | w876644 l φ ih => exact ih _
  | ex φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      induction x using Germ.inductionOn with | h x => ?_
      rw [w401820, ih] at hx
      exact hx.mono fun m k => ⟨_, k⟩
    · intro h
      obtain ⟨x, hx⟩ := Eventually.choice h
      exact ⟨x, by rwa [w401820, ih]⟩

omit [Field Ω] in
theorem v153612 (v : ℕ → v792976 Ω) : ∃ w : ℕ → ℕ → Ω, v = fun i => (w i : v792976 Ω) := by
  choose w hw using fun i => Quotient.exists_rep (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem w628916 {p : ℕ} (h : w887255 p P O) : w887255 p (star P) (star O) := by
  obtain ⟨φ, -, k⟩ := w133077
  refine w470181.1 fun n v => ?_
  obtain ⟨w, rfl⟩ := v153612 v
  rw [k, w418405]
  exact Eventually.of_forall fun m => (k ..).1 (w470181.2 h n _)

def v515128 (S : v792976 Ω → Prop) : Prop :=
  ∃ T : ℕ → Ω → Prop, ∀ x : ℕ → Ω, S x ↔ ∀ᶠ m in hyperfilter ℕ, T m (x m)

theorem v853529 {R : ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : w697402 fun (_ : ℕ) Ω _ P O v => R Ω P O (v 0) fun i => v (i + 1)) (v : ℕ → v792976 Ω) :
    v515128 fun x => R _ (star P) (star O) x v := by
  obtain ⟨φ, -, k⟩ := h
  obtain ⟨w, rfl⟩ := v153612 v
  refine ⟨fun m y => (φ 0).w165908 P O fun i => Nat.casesOn i y fun i => w i m, fun x => ?_⟩
  rw [← w418405, ← w401820, ← k]
  rfl

theorem w215269 {S : ℕ → v792976 Ω → Prop} (hS : ∀ i, v515128 (S i))
    (h : ∀ k, ∃ x, ∀ i < k, S i x) : ∃ x, ∀ i, S i x := by
  classical
  choose T hT using hS
  have h1 : ∀ k, ∀ᶠ m in hyperfilter ℕ, ∃ y, ∀ i < k, T i m y := fun k => by
    obtain ⟨x, hx⟩ := h k
    induction x using Germ.inductionOn with | h x => ?_
    exact ((eventually_all_finite (Set.finite_lt_nat k)).2 fun i hi => (hT i x).1 (hx i hi)).mono
      fun m e => ⟨_, e⟩
  choose y hy using fun m => Nat.findGreatest_spec (P := fun k => ∃ y, ∀ i < k, T i m y)
    m.zero_le ⟨0, by simp⟩
  exact ⟨y, fun i => (hT i y).2 (((h1 (i + 1)).and
    ((eventually_ge_atTop (i + 1)).filter_mono Nat.hyperfilter_le_atTop)).mono
      fun m e => hy m i (Nat.le_findGreatest e.2 e.1))⟩

def w895908 (N n : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (x : Ω) (v : ℕ → Ω) : Prop :=
  x ∈ P ∧ (¬ ∃ a ∈ O, a * ∑ i ∈ Finset.range N, v (3 * i) * x ^ i =
    ∑ i ∈ Finset.range N, v (3 * i + 1) * x ^ i) ∧ ∃ y ∈ P, y ^ n = v 2 * x

theorem w557114 (P : Subfield Ω) (O : ValuationSubring P) (g h : P[X]) (n : ℕ) (c : P) :
    ∃ N v, ∀ x : P, w895908 N n Ω P (Subtype.val '' (O : Set P)) x v ↔
      O.valuation (g.eval x) < O.valuation (h.eval x) ∧ ∃ y, y ^ n = c * x := by
  refine ⟨g.natDegree + h.natDegree + 1, fun i =>
    if i % 3 = 0 then g.coeff (i / 3) else if i % 3 = 1 then h.coeff (i / 3) else c, fun x => ?_⟩
  have e : ∀ i, (3 * i + 1) / 3 = i := fun i => by omega
  rw [eval_eq_sum_range' (p := g) (n := g.natDegree + h.natDegree + 1) (by omega),
    eval_eq_sum_range' (p := h) (n := g.natDegree + h.natDegree + 1) (by omega), ← not_le,
    O.valuation_le_iff]
  refine (and_iff_right x.2).trans (and_congr (not_congr ?_) ?_)
  · exact ⟨fun ⟨_, ⟨a, a1, rfl⟩, k⟩ => ⟨⟨a, a1⟩, Subtype.ext (by simpa [e] using k)⟩,
      fun ⟨a, k⟩ => ⟨_, ⟨a, a.2, rfl⟩, by simpa [e] using congrArg Subtype.val k⟩⟩
  · exact ⟨fun ⟨y, w223984, k⟩ => ⟨⟨y, w223984⟩, Subtype.ext k⟩, fun ⟨y, k⟩ => ⟨y, y.2, congrArg Subtype.val k⟩⟩

theorem w892192 {p : ℕ} [Fact p.Prime] (h : w887255 p P O) : w949130 p (star P) (star O) := by
  obtain ⟨h1, P', O', e1, e2, h2⟩ := w628916 h
  refine ⟨h1, P', O', e1, e2, h2, fun g h n c k => ?_, fun a => ?_⟩
  · choose N v w573381 using fun i => w557114 P' O' (g i) (h i) (n i) (c i)
    obtain ⟨x, hx⟩ := w215269 (S := fun i x => w895908 (N i) (n i) _ (star P) (star O) x (v i))
      (fun i => v853529 (by unfold w895908; w113447) _) fun m => by
        obtain ⟨x, hx⟩ := k m
        rw [e1, e2]
        exact ⟨x, fun i hi => (w573381 i x).2 (hx i hi)⟩
    rw [e1, e2] at hx
    exact ⟨⟨x, (hx 0).1⟩, fun i => (w573381 i _).1 (hx i)⟩
  · obtain ⟨b, hb⟩ := w547718 P' a
    obtain ⟨x, hx⟩ := w215269 (S := fun N x => ¬ w153461 N (star P) b x)
      (fun N => v853529 (O := O) (R := fun _ _ P _ x b => ¬ w153461 N P b x) (by unfold w153461; w113447) _)
      (e1 ▸ w443898 (w078928 h2) b)
    rw [e1] at hx ⊢
    exact ⟨x, fun k => (hb x k).elim hx⟩

end w823596.w439952

namespace w823596

theorem w229239 {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {P O : Set Ω}
    (h : w887255 p P O) : ∃ (Ω' : Type) (_ : Field Ω') (P' O' : Set Ω'), w949130 p P' O' ∧
      ∀ φ : w651995, (φ.w165908 P O fun _ => 0) ↔ φ.w165908 P' O' fun _ => 0 := by
  exact ⟨_, _, _, _, w439952.w892192 h,
    fun φ => Filter.eventually_const.symm.trans (w439952.w418405 φ fun _ _ => 0).symm⟩

end w823596
