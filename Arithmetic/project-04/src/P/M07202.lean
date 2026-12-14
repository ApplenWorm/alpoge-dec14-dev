module

public import P.M60476
public import P.M57832
import P.M16581

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace w357961.w560388
open w075803 w646996

def w923779 (R : w913560) (τ : Fin 7 → ℝ≥0) : w536022 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.v153197 * R.J i
  | (_, true) => R.w195082

variable {R : w913560} {τ : Fin 7 → ℝ≥0} {Z : w536022 R.n → w453644} {y : w300491 v998482}

private theorem w447752 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : w536022 R.n) :
    R.w300071 (w923779 R τ α) ∧ R.v115716 (w923779 R τ α) = v918387 (fun β => τ β.v153197) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [w557871 (hτ β.v153197).1 (hτ β.v153197).2, w387061]

theorem w208515 (R : w913560) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.v490046 Z (w923779 R τ) := by
  obtain ⟨Z, w512847, -⟩ := w913560.w069119 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (w447752 hτ α).1
  exact ⟨Z, w512847⟩

theorem w752306 (hτ : ∀ l, 0 < τ l) (y : w300491 ℤ) : w668408 R τ fun l => (y l : v998482) := by
  refine fun l => ⟨w913560.w058786 _, ?_⟩
  exact (w913560.v999886 (w627428 (y l))).trans_lt (hτ l)

theorem w430026 (hτ : ∀ l, 0 < τ l) : w668408 R τ 0 := w752306 hτ 0

private theorem w519400 (hy : w668408 R τ y) {V : w536022 R.n → w453644} (h : R.v490046 V (w923779 R τ)) (β : w036615 R.n) :
    R.v490046 (w707443.w381272 (β, false) (β, true) (y β.v153197) V) (w923779 R τ) :=
  w707443.w425288 h (by simp) (w104817 (w094882 (hy β.v153197).1) (hy β.v153197).2)

theorem w158752 (h : R.v490046 Z (w923779 R τ)) (hy : w668408 R τ y) : R.v490046 (v099498 y Z) (w923779 R τ) :=
  w761848 (P := fun V => R.v490046 V (w923779 R τ)) h fun _ β hV => w519400 hy hV β

theorem w454469 {E} (h : R.w648824 Z E) : R.w648824 (v099498 y Z) fun p => v099498 (v163401 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := w016296.w813058 h (Z' := v099498 y Z) (fun p => w615164 (v163401 p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => w855414 _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [w615164, v099498, v163401]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : w370565 R a b c)

def w646030 (Z : w536022 R.n → w453644) (y : w300491 v998482) (s t : w036615 R.n → ℝ≥0) : W.X := W.K (v099498 y Z) (wt s t)

def v599993 (τ : Fin 7 → ℝ≥0) (Z : w536022 R.n → w453644) (y : w300491 v998482) : W.X := w646030 W Z y (fun β => τ β.v153197) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.v490046 Z (w923779 R τ)) (hy : w668408 R τ y)
include hn hτ h

section
include hy

theorem w745013 (s s' t t' : w036615 R.n → ℝ≥0) : w646030 W Z y (s + s') (t + t') = w646030 W Z y s t ⊞ w646030 W Z y s' t' := by
  rw [w646030, w406458, W.tow678855.w648077 (.w845256 (w158752 h hy)), w646030, w646030]

theorem w519102 (ξ : ℝ≥0) (s t : w036615 R.n → ℝ≥0) : w646030 W Z y (ξ • s) (ξ • t) = ξ • w646030 W Z y s t := by
  rw [w646030, w006112, W.tow678855.w340089 (.w845256 (w158752 h hy)), w646030]

theorem w957132 {s t : w036615 R.n → ℝ≥0} : w646030 W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← w005382 hn]
  refine ⟨w450643 W.tow678855 (.w845256 (w158752 h hy)), fun e => ?_⟩
  rw [w646030, e, W.tow678855.w419600 (.w845256 (w158752 h hy))]

theorem w005591 {s t : w036615 R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.v153197 = 0) : w646030 W Z y s t = w646030 W Z 0 s t := by
  rw [w646030, w646030, w631590]
  refine (w761848 (P := fun V => R.v490046 V (w923779 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨w519400 hy hV β, ?_⟩).2
  rw [← e, w707443.w381272]
  rcases hst β with le | zero
  · have size := (w519400 hy hV β).w905906 (β, false)
    rw [w707443.w381272, Function.update_self] at size
    have := W.w941383 V (β, false) (β, true) 1 (y β.v153197) (wt s t) (by simp) (w678855.w889322.w845256 hV).1 hV.w519313
      (w913560.w058786 1) (hy β.v153197).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [w803443 hn, w026550 hn] using w827861 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem w363710 (s t : w036615 R.n → ℝ≥0) : W.D (w646030 W Z y s t) = w530770 (w646030 W Z y s t) (v599993 W τ Z y) := by
  rw [v599993, w646030, w646030, w383210 hn (fun β => τ β.v153197) 0]
  refine W.w442600 hn (w158752 h hy) _ (fun α => (w447752 hτ α).2.symm) fun α j hj => .inl ?_
  rw [w383210 hn]
  exact ite_eq_right hj.ne'

theorem w539045 (s t : w036615 R.n → ℝ≥0) : w530770 (w646030 W Z y s 0) (w646030 W Z y 0 t) = 0 := by
  rw [w646030, w646030, W.tow678855.w152492 (.w845256 (w158752 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem w146458 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (hd : 𝔭.depth R = 1) : W.tow678855.Top 𝔭 (v599993 W τ Z y) := by
  let e : w036615 R.n ↪ w536022 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have w002935 := w678855.w889322.w845256 (w158752 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.v153197) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [v599993, w646030, W.w273594 _ e _ w002935.1 w002935.2 off, w383210 hn]
  exact W.w847965 hn w233979 hd ((w158752 h hy).comp e) (v121985 hn) (t := fun β => τ β.v153197)
    fun β => ⟨(hτ β.v153197).1, (w447752 hτ (β, false)).2.symm⟩

omit hτ in
theorem w721744 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (s s' t t' : w036615 R.n → ℝ≥0) :
    W.tow678855.v977017 𝔭 (w646030 W Z y s t) (w646030 W Z y s' t') :=
  W.tow678855.w270567 w233979 (.w845256 (w158752 h hy))
    (W.w798046 hn w233979 hd _ _ (w158752 h hy) fun _ => trivial) _ _

theorem w622603 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R)
    (h2 : 2 * (v921748.fin u).depth R < τ 6) (e : y 6 = w220534 u) {s : w036615 R.n → ℝ≥0}
    (hs : ∀ β, s β = if w036615.v153197 β = 6 then 1 else 0) :
    W.ν (.fin u) (w646030 W Z y s 0) = W.ν (.fin u) (w646030 W Z 0 s 0) := by
  have small : R.v721114 (Z (none, true)) := by simpa using w815426 (h.w905906 (none, true)) 1
  have indep := w181798 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.w060251 hu hd (o := v121985 hn none) rfl (h.w905906 (none, false))
    (h2.trans_eq (w447752 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [w646030, w646030, w631590, w049881 hn hs, W.tow678855.w028864 (.w845256 (w158752 h hy)),
    W.tow678855.w028864 (.w845256 h)]
  rw [← e] at this
  exact this

end

theorem w947605 (hs : W.tow678855.w816080) {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R) (hd : (v921748.inf u).depth R = 1)
    (y : w300491 ℤ) : W.ν (.inf u) (v599993 W τ Z fun l => (y l : v998482)) = W.ν (.inf u) (v599993 W τ Z 0) := by
  have hy := w752306 (R := R) (fun l => (hτ l).1) y
  rw [v599993, v599993, w646030, w646030, w631590]
  set w := wt (fun β : w036615 R.n => τ β.v153197) 0 with hw
  refine (w761848 (P := fun V => R.v490046 V (w923779 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨w519400 hy hV β, ?_⟩).2
  have one := W.w977634 hn hs hu hd (v121985 hn β) (hV.w905906 (β, false)) (hτ β.v153197).1
    (w447752 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.v153197 * ·))
    (w181798 hV (γ := (β, true)) (by simp) (y β.v153197)) (w815426 (hV.w905906 (β, true)) _)
  have all := W.tow678855.w992132 hu (W.w798046 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (w519400 hy hV β) w (w803443 hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, w707443.w381272]
  simpa using all

end w357961.w560388
