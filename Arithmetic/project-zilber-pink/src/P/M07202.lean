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
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨h1, h2⟩ :=
      w557871 (R := R) (t := τ β.v153197) (mod_cast (hτ β.v153197).1) (mod_cast (hτ β.v153197).2)
    exact ⟨h1, by simpa [w923779, v918387] using h2⟩
  · exact ⟨w387061.1, by simpa [w923779, v918387] using (w387061 (R := R)).2⟩

private theorem w945925 {σ : Type} [Fintype σ] {V : σ → w453644} {z : σ → ℕ → ℝ} (h : R.v490046 V z)
    (α : σ) : R.v322820 (V α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩

theorem w208515 (R : w913560) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) :
    ∃ Z, R.v490046 Z (w923779 R τ) :=
  let ⟨V, hV, _⟩ :=
    w913560.w069119 (Z := fun e : Empty => e.elim) (·.elim) (w447752 hτ · |>.1)
  ⟨V, hV⟩

theorem w752306 (hτ : ∀ l, 0 < τ l) (y : w300491 ℤ) : w668408 R τ fun l => (y l : v998482) := fun l =>
  ⟨w913560.w058786 (y l), by
    simpa [w913560.v115716, w913560.v999886 (w627428 (y l))] using hτ l⟩

theorem w430026 (hτ : ∀ l, 0 < τ l) : w668408 R τ 0 := by
  convert w752306 (R := R) hτ 0 using 1

private theorem w519400 (hy : w668408 R τ y) {V : w536022 R.n → w453644} (h : R.v490046 V (w923779 R τ))
    (β : w036615 R.n) : R.v490046 (w707443.w381272 (β, false) (β, true) (y β.v153197) V) (w923779 R τ) :=
  w707443.w425288 h (by simp) <| by
    simpa [w923779] using w104817 (w094882 (hy β.v153197).1) (hy β.v153197).2

theorem w158752 (h : R.v490046 Z (w923779 R τ)) (hy : w668408 R τ y) : R.v490046 (v099498 y Z) (w923779 R τ) :=
  w761848 (P := fun V => R.v490046 V (w923779 R τ)) h fun _ β hV => w519400 hy hV β

private theorem w571489 (h : R.v490046 Z (w923779 R τ)) (hy : w668408 R τ y) : w678855.w889322 R (v099498 y Z) :=
  .w845256 (w158752 h hy)

theorem w454469 {E} (h : R.w648824 Z E) :
    R.w648824 (v099498 y Z) fun p => v099498 (v163401 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  convert w016296.w813058 h (fun p => w615164 (v163401 p.1 ((p.2 : ℕ) ^ R.n) y))
    (.of_forall fun p => w855414 _) (fun p ω => ?_) using 1 <;>
    [funext p ⟨β, b⟩ ω; funext ⟨β, b⟩] <;> cases b <;> simp [v099498, w615164, v163401]

variable {a b c : ℕ → ℕ} (W : w370565 R a b c)

def w646030 (Z : w536022 R.n → w453644) (y : w300491 v998482) (s t : w036615 R.n → ℝ≥0) : W.X := W.K (v099498 y Z) (wt s t)

def v599993 (τ : Fin 7 → ℝ≥0) (Z : w536022 R.n → w453644) (y : w300491 v998482) : W.X := w646030 W Z y (fun β => τ β.v153197) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.v490046 Z (w923779 R τ))
  (hy : w668408 R τ y)
include hn hτ h

section
include hy

theorem w745013 (s s' t t' : w036615 R.n → ℝ≥0) :
    w646030 W Z y (s + s') (t + t') = w646030 W Z y s t ⊞ w646030 W Z y s' t' := by
  simp only [w646030, w406458, W.tow678855.w648077 (w571489 h hy)]

theorem w519102 (ξ : ℝ≥0) (s t : w036615 R.n → ℝ≥0) :
    w646030 W Z y (ξ • s) (ξ • t) = ξ • w646030 W Z y s t := by
  simp only [w646030, w006112, W.tow678855.w340089 (w571489 h hy)]

theorem w957132 {s t : w036615 R.n → ℝ≥0} : w646030 W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun e => (w005382 hn).1 (w450643 _ (w571489 h hy) e), ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [w646030, (w005382 hn).2 ⟨rfl, rfl⟩, W.tow678855.w419600 (w571489 h hy)]

theorem w005591 {s t : w036615 R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.v153197 = 0) :
    w646030 W Z y s t = w646030 W Z 0 s t := by
  simp only [w646030, w631590]
  refine (w761848 (P := fun V => R.v490046 V (w923779 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t))
    ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hK⟩
  refine ⟨w519400 hy hV β, hK ▸ ?_⟩
  rcases hst β with hle | h0
  · have hF := w678855.w889322.w845256 hV
    have w240261 := w945925 (w519400 hy hV β) (β, false)
    simp only [w707443.w381272, Function.update_self] at w240261
    simpa [w707443.w381272] using W.tow678855.w941383 V (β, false) (β, true) 1 (y β.v153197) (wt s t)
      (by simp) hF.1 hF.2 (w913560.w058786 1) (hy β.v153197).1 (.of_forall fun _ => one_ne_zero)
      ⟨_, by simpa using w240261⟩ fun l => Finset.sum_le_sum fun j _ => by
        simp only [wt]
        split_ifs <;> simp_all
  · simp [w707443.w381272, h0]

theorem w363710 (s t : w036615 R.n → ℝ≥0) : W.D (w646030 W Z y s t) = w530770 (w646030 W Z y s t) (v599993 W τ Z y) := by
  simp only [v599993, w646030, w383210 hn]
  exact W.w442600 hn (w158752 h hy) _ (fun α => (w447752 hτ α).2.symm) fun α j hj => by
    simp [w308083, w939442, hj.ne']

theorem w539045 (s t : w036615 R.n → ℝ≥0) : w530770 (w646030 W Z y s 0) (w646030 W Z y 0 t) = 0 := by
  rw [w646030, w646030, W.tow678855.w152492 (w571489 h hy)]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero ?_
  cases b <;> simp [wt]

theorem w146458 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (hd : 𝔭.depth R = 1) : W.tow678855.Top 𝔭 (v599993 W τ Z y) := by
  have hF := w571489 h hy
  let e : w036615 R.n ↪ w536022 R.n := ⟨fun β => (β, false), fun _ _ h => (Prod.mk.inj h).1⟩
  have he : ∀ β, e β = (β, false) := fun _ => rfl
  rw [v599993, w646030, W.tow678855.w273594 (v099498 y Z) e _ hF.1 hF.2]
  · convert W.w847965 hn w233979 hd ((w158752 h hy).comp e) (fun β => v121985 hn β) fun β =>
      ⟨(hτ β.v153197).1, by simpa [he, v918387] using ((w447752 hτ (β, false)).2).symm⟩ using 2
    funext ⟨β, j⟩
    simp only [he, wt, w308083, w939442, v121985, Fin.ext_iff]
    split_ifs <;> simp_all
  · rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]

omit hτ in
theorem w721744 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (s s' t t' : w036615 R.n → ℝ≥0) :
    W.tow678855.v977017 𝔭 (w646030 W Z y s t) (w646030 W Z y s' t') :=
  W.tow678855.w270567 w233979 (w571489 h hy)
    (W.w798046 hn w233979 hd _ _ (w158752 h hy) fun _ => trivial) _ _

theorem w622603 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R)
    (h2 : 2 * (v921748.fin u).depth R < τ 6) (e : y 6 = w220534 u) {s : w036615 R.n → ℝ≥0}
    (hs : ∀ β, s β = if w036615.v153197 β = 6 then 1 else 0) :
    W.ν (.fin u) (w646030 W Z y s 0) = W.ν (.fin u) (w646030 W Z 0 s 0) := by
  have e1 : v099498 y Z (none, false) = Z (none, false) + w220534 u • Z (none, true) := by
    rw [← e]
    rfl
  simp only [w646030, w631590, w049881 hn hs]
  rw [W.tow678855.w028864 (w571489 h hy), W.tow678855.w028864 (.w845256 h), e1]
  exact W.w060251 hu hd (o := v121985 hn none) rfl (w945925 h _)
    (by rw [(w447752 hτ _).2]; exact h2) (h.1 (none, true))
    (by simpa using w181798 h (α := (none, false)) (γ := (none, true)) (by simp) 1)
    (by simpa using w815426 (w945925 h (none, true)) 1)

end

theorem w947605 (hs : W.tow678855.w816080) {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R)
    (hd : (v921748.inf u).depth R = 1) (y : w300491 ℤ) :
    W.ν (.inf u) (v599993 W τ Z fun l => (y l : v998482)) = W.ν (.inf u) (v599993 W τ Z 0) := by
  have hA := w752306 (R := R) (fun l => (hτ l).1) y
  simp only [v599993, w646030, w631590]
  set w := wt (fun β : w036615 R.n => τ β.v153197) 0
  refine (w761848 (P := fun V => R.v490046 V (w923779 R τ) ∧
    W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w)) ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hν⟩
  refine ⟨w519400 hA hV β, hν ▸ ?_⟩
  have hloc : ∀ i, Loc ((((y β.v153197 : ℤ) : v998482) • V (β, true)) i) := fun i => by
    obtain ⟨I, hI⟩ := hV.1 (β, true) i
    exact ⟨I, fun ω ω' hω => by simp only [w908549, hI hω]⟩
  have w387345 := W.w977634 hn hs hu hd (v121985 hn β) (w945925 hV _) (t := τ β.v153197) (hτ β.v153197).1
    (by rw [(w447752 hτ _).2]; exact le_rfl) hloc
    (w181798 hV (α := (β, false)) (γ := (β, true)) (by simp) _)
    (w815426 (w945925 hV (β, true)) (y β.v153197))
  have w469865 := W.tow678855.w992132 hu (W.w798046 hn hu (by rw [hd]; exact one_pos))
    (fun _ => trivial) (β, false) hV (w519400 hA hV β) w
    (fun j => w803443 hn _ _ β j) (le_of_eq (by rw [w387345, dist_self]))
  simp at w469865
  exact w469865.symm

end w357961.w560388
