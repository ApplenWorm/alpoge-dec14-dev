import P.M17587
import P.M07202

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388.w646996 (w094882 w627428 w104817 w387061 w557871
  w181798 w815426)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def w489906 (R : w913560) (τ : ι → ℝ≥0) : w536022 dep → ℕ → ℝ
  | (β, false) => fun i => τ (w036615.v153197 β) * R.J i
  | (_, true) => R.w195082

variable {dep} {R : w913560} {τ : ι → ℝ≥0} {Z : w536022 dep → w453644} {y : ι → v998482}

theorem w447752 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : w536022 dep) :
    R.w300071 (w489906 dep R τ α) ∧ R.v115716 (w489906 dep R τ α) = w506878 (fun β => τ (w036615.v153197 β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [w557871 (hτ (w036615.v153197 β)).1 (hτ (w036615.v153197 β)).2, w387061]

variable (dep) in
theorem w208515 (R : w913560) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : w536022 dep → w453644, R.v490046 Z (w489906 dep R τ) := by
  obtain ⟨Z, w512847, -⟩ := w913560.w069119 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (w447752 (dep := dep) (R := R) hτ α).1
  exact ⟨Z, w512847⟩

theorem w752306 (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : v732368 R τ fun l => (y l : v998482) := by
  refine fun l => ⟨w913560.w058786 _, ?_⟩
  exact (w913560.v999886 (w627428 (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem w430026 (hτ : ∀ l, 0 < τ l) : v732368 R τ (0 : ι → v998482) := w752306 hτ 0

theorem w003031 (hτ : ∀ l, 0 < τ l) {x : ι → v998482} (h : w428059 R x) : v732368 R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem w196851 (y : ι → ℤ) : w428059 R fun l => (y l : v998482) :=
  fun l => ⟨w913560.w058786 _, w913560.v999886 (w627428 (y l))⟩

theorem w519400 (hy : v732368 R τ y) {V : w536022 dep → w453644} (h : R.v490046 V (w489906 dep R τ)) (β : w036615 dep) :
    R.v490046 (w707443.w381272 (β, false) (β, true) (y (w036615.v153197 β)) V) (w489906 dep R τ) :=
  w707443.w425288 h (by simp) (w104817 (w094882 (hy (w036615.v153197 β)).1) (hy (w036615.v153197 β)).2)

theorem w158752 (h : R.v490046 Z (w489906 dep R τ)) (hy : v732368 R τ y) : R.v490046 (v099498 dep y Z) (w489906 dep R τ) :=
  w761848 (P := fun V => R.v490046 V (w489906 dep R τ)) h fun _ β hV => w519400 hy hV β

theorem w454469 {E} (h : R.w648824 Z E) :
    R.w648824 (v099498 dep y Z) fun p => v099498 dep (w783352 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := w016296.w813058 h (Z' := v099498 dep y Z) (fun p => w182713 (w783352 p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => w855414 _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [w182713, v099498, w783352]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : w370565 R a b c)

variable (dep) in
def w699512 (Z : w536022 dep → w453644) (y : ι → v998482) (s t : w036615 dep → ℝ≥0) : W.X := W.K (v099498 dep y Z) (wt dep s t)

variable (dep) in
def w560752 (τ : ι → ℝ≥0) (Z : w536022 dep → w453644) (y : ι → v998482) : W.X := w699512 dep W Z y (fun β => τ (w036615.v153197 β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.v490046 Z (w489906 dep R τ))
  (hy : v732368 R τ y)
include hn hd hτ h

section
include hy

theorem w745013 (s s' t t' : w036615 dep → ℝ≥0) :
    w699512 dep W Z y (s + s') (t + t') = w699512 dep W Z y s t ⊞ w699512 dep W Z y s' t' := by
  rw [w699512, w406458, W.tow678855.w648077 (.w845256 (w158752 h hy)), w699512, w699512]

theorem w519102 (ξ : ℝ≥0) (s t : w036615 dep → ℝ≥0) : w699512 dep W Z y (ξ • s) (ξ • t) = ξ • w699512 dep W Z y s t := by
  rw [w699512, w006112, W.tow678855.w340089 (.w845256 (w158752 h hy)), w699512]

theorem w957132 {s t : w036615 dep → ℝ≥0} : w699512 dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← w005382 hd]
  refine ⟨w560388.w646996.w450643 W.tow678855 (.w845256 (w158752 h hy)), fun e => ?_⟩
  rw [w699512, e, W.tow678855.w419600 (.w845256 (w158752 h hy))]

theorem w005591 {s t : w036615 dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (w036615.v153197 β) = 0) :
    w699512 dep W Z y s t = w699512 dep W Z 0 s t := by
  rw [w699512, w699512, w631590]
  refine (w761848 (P := fun V => R.v490046 V (w489906 dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨w519400 hy hV β, ?_⟩).2
  rw [← e, w707443.w381272]
  rcases hst β with le | zero
  · have size := (w519400 hy hV β).w905906 (β, false)
    rw [w707443.w381272, Function.update_self] at size
    have := W.w941383 V (β, false) (β, true) 1 (y (w036615.v153197 β)) (wt dep s t) (by simp) (w678855.w889322.w845256 hV).1
      hV.w519313 (w913560.w058786 1) (hy (w036615.v153197 β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [w803443 hd, w026550 hd] using w827861 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem w363710 (s t : w036615 dep → ℝ≥0) : W.D (w699512 dep W Z y s t) = w530770 (w699512 dep W Z y s t) (w560752 dep W τ Z y) := by
  rw [w560752, w699512, w699512, w383210 hd (fun β => τ (w036615.v153197 β)) 0]
  refine W.w442600 hn (w158752 h hy) _ (fun α => (w447752 hτ α).2.symm) fun α j hj => .inl ?_
  rw [w383210 hd]
  exact ite_eq_right hj.ne'

theorem w539045 (s t : w036615 dep → ℝ≥0) : w530770 (w699512 dep W Z y s 0) (w699512 dep W Z y 0 t) = 0 := by
  rw [w699512, w699512, W.tow678855.w152492 (.w845256 (w158752 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem w146458 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (w350140 : 𝔭.depth R = 1) : W.tow678855.Top 𝔭 (w560752 dep W τ Z y) := by
  let e : w036615 dep ↪ w536022 dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have w002935 := w678855.w889322.w845256 (w158752 h hy)
  have off : ∀ p : w536022 dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (w036615.v153197 β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [w560752, w699512, W.w273594 _ e _ w002935.1 w002935.2 off, w383210 hd]
  exact W.w847965 hn w233979 w350140 ((w158752 h hy).comp e) (w844262 hd) (t := fun β => τ (w036615.v153197 β))
    fun β => ⟨(hτ (w036615.v153197 β)).1, (w447752 hτ (β, false)).2.symm⟩

omit hτ in
theorem w721744 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (w350140 : 0 < 𝔭.depth R) (s s' t t' : w036615 dep → ℝ≥0) :
    W.tow678855.v977017 𝔭 (w699512 dep W Z y s t) (w699512 dep W Z y s' t') :=
  W.tow678855.w270567 w233979 (.w845256 (w158752 h hy))
    (W.w798046 hn w233979 w350140 _ _ (w158752 h hy) fun _ => trivial) _ _

theorem w622603 {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) (hdu : 0 < (v921748.fin u).depth R)
    (h2 : 2 * (v921748.fin u).depth R < τ ϖ) (e : y ϖ = w220534 u) {s : w036615 dep → ℝ≥0}
    (hs : ∀ β, s β = if w036615.v153197 β = ϖ then 1 else 0) :
    W.ν (.fin u) (w699512 dep W Z y s 0) = W.ν (.fin u) (w699512 dep W Z 0 s 0) := by
  have small : R.v721114 (Z (w962929 ϖ h1, true)) := by simpa using w815426 (h.w905906 (w962929 ϖ h1, true)) 1
  have indep := w181798 h (α := (w962929 ϖ h1, false)) (γ := (w962929 ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.w060251 hu hdu (o := w844262 hd (w962929 ϖ h1)) rfl (h.w905906 (w962929 ϖ h1, false))
    (h2.trans_eq (w447752 hτ (w962929 ϖ h1, false)).2.symm) (h.1 (w962929 ϖ h1, true)) indep small
  rw [w699512, w699512, w631590, w667225 hd h1 hs, W.tow678855.w028864 (.w845256 (w158752 h hy)),
    W.tow678855.w028864 (.w845256 h)]
  rw [← e] at this
  exact this

end

theorem w977634 (hs : W.tow678855.w816080) {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R) (hdu : (v921748.inf u).depth R = 1)
    (hy : w428059 R y) : W.ν (.inf u) (w560752 dep W τ Z y) = W.ν (.inf u) (w560752 dep W τ Z 0) := by
  have hy' : v732368 R τ y := w003031 (fun l => (hτ l).1) hy
  rw [w560752, w560752, w699512, w699512, w631590]
  set w := wt dep (n := R.n) (fun β : w036615 dep => τ (w036615.v153197 β)) 0 with hw
  refine (w761848 (P := fun V => R.v490046 V (w489906 dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨w519400 hy' hV β, ?_⟩).2
  have one := W.w977634 hn hs hu hdu (w844262 hd β) (hV.w905906 (β, false)) (hτ (w036615.v153197 β)).1
    (w447752 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (w036615.v153197 β) i * ·))
    (w181798 hV (γ := (β, true)) (by simp) (y (w036615.v153197 β)))
    (v571768 (hV.w905906 (β, true)) (hy (w036615.v153197 β)).1 (hy (w036615.v153197 β)).2)
  have all := W.tow678855.w992132 hu (W.w798046 hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (w519400 hy' hV β) w (w803443 hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, w707443.w381272]
  simpa using all

end w439130.G
