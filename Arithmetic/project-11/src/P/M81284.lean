module

public import P.M60767
import P.M57842
import P.M19633

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w080701
open w903466 v767560 w188164
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w407738 (g : w234091 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    w369767 fun ω α => w864189 (v099498 g (i α)) ω := w029197 w509575 g i
theorem w022300 (g : w234091 p j) (l : ℕ) : (w636091 w509575 g l).Is (w864189 (v099498 g l)) := w243620 w509575 g l
theorem w501424 {a : w617383 p j} (h : w135277 a ≠ 0) : w369767 (w864189 a) :=
  (w834876.1 (w606606 w509575 (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
include h hG
theorem w019895 (g g' : w234091 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (v099498 g' '' s')) :
    w151294 G g s = w151294 G g' s' := w973443 (w394632 h hG) e
theorem w694488 (g : w234091 p j) : ∀ᶠ d in atTop, (w596133 W j).w392085 g (w071100 G d) = w071100 G d ∧ w071100 G d = w151294 G g (Finset.range d) :=
  (w666990.w902114 g).mono fun d hd => have range := w556411 (ι := w509575) (w394632 h hG) hd
    ⟨(w482659 g _).trans ((w742412 (w394632 h hG).w228972.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem w113574 {d : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    w530770 (w071100 G d) (v821188 W w509575 g β) = (β.sum fun _ b => b) * (j * v489123 η) :=
  (congrArg (w530770 · _) (w556411 (w394632 h hG) hg)).trans (w121152 (w394632 h hG) hβ)
theorem w413497 (g : w234091 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, w530770 (w071100 G d) (v821188 W w509575 g β) = (β.sum fun _ b => b) * (j * v489123 η) :=
  (w414638 g β).mono fun _ hd => w113574 h hG hd.1 hd.2
theorem w189828 {d : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : v086637 d g β u) : w530770 (w071100 G d) u ≤ w530770 (w071100 G d) (v821188 W w509575 g β) :=
  (w584328 (w394632 h hG) hg hβ hu).trans_eq (w113574 h hG hg hβ).symm
private theorem w447445 {d : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    w530770 (w071100 G d) (v821188 W w509575 g (∑ v ∈ C, β v)) = ∑ v ∈ C, w530770 (w071100 G d) (v821188 W w509575 g (β v)) := by
  have w403448 : w071100 G d ∈ w441683 W w509575 g :=
    Set.mem_of_eq_of_mem (w556411 (w394632 h hG) hg) (w970308 (w394632 h hG).w228972.eqv)
  rw [(w408716 w509575 g C β).w360990 _ w403448]
  exact Finset.sum_congr rfl fun v _ => ((w588119 w509575 g (β v)).w360990 _ w403448).symm
theorem w898473 {d : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : v086637 d g β u) (hu' : v086637 d g β' u')
    (e : w530770 (w071100 G d) u = w530770 (w071100 G d) (v821188 W w509575 g β)) (e' : w530770 (w071100 G d) u' = w530770 (w071100 G d) (v821188 W w509575 g β')) :
    v086637 d g (β + β') (u ⊞₂ u') ∧ w530770 (w071100 G d) (u ⊞₂ u') = w530770 (w071100 G d) (v821188 W w509575 g (β + β')) ∧
      w530770 (w071100 G d) (u ⊞₂ u') = w530770 (w071100 G d) u + w530770 (w071100 G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := w189828 h hG hg supp (w188164.w898473 hu hu')
  have lower := w828581 (w071100 G d) u u'
  have add : w530770 (w071100 G d) (v821188 W w509575 g (β + β')) = w530770 (w071100 G d) u + w530770 (w071100 G d) u' := by
    rw [e, e', w113574 h hG hg supp, w113574 h hG hg hβ, w113574 h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨w188164.w898473 hu hu', by linarith, by linarith⟩
theorem w520398 (g : w234091 p j) (β : ℕ →₀ ℝ) : w160238 G g β (v821188 W w509575 g β) :=
  (w414638 g β).mono fun _ hd => ⟨w336529 hd.1 hd.2, rfl⟩
theorem w112935 (g : w234091 p j) {y : W.M.F} (hy : w636820 p j y) : w160238 G g 0 y :=
  (w666990.w902114 g).mono fun d hd => ⟨w750186 hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := w394632 h hG
    rw [w206218, w087532]
    exact w450247 (w689074 (fun l => off _) d).symm (w458071 nice.w228972)
      ((w556411 nice hd).symm ▸ w840221 nice.w228972.eqv hd) on⟩
theorem w800500 (g : w234091 p j) (i : ℕ) {x : w583508 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • w851296 W E)
    (hip : ∀ L, w369767 L → w530770 (x L) (G.up (j + 1) L) = ϱ * (j * v489123 η)) :
    w160238 G g (Finsupp.single i ϱ) (x (w864189 (v099498 g i))) := by
  filter_upwards [w414638 g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨w375026 hd.1 hi hx hle, ?_⟩
  have nice := w394632 h hG
  rw [w113574 h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (w081300 w509575 g i), w044525 (x _),
    ← w850226 nice.w228972 (Finset.mem_range.2 hi) (hx.v062926 (w081300 w509575 g i)), ← w556411 nice hd.1]
  rfl
theorem w160238.box {g : w234091 p j} {β β'} {u u' : W.M.F} (hu : w160238 G g β u) (hu' : w160238 G g β' u') :
    w160238 G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', w414638 g β, w414638 g β'] with d a a' b b'
  exact (w898473 h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem w160238.smul {g : w234091 p j} {β} {u : W.M.F} (hu : w160238 G g β u) (c : ℝ≥0) : w160238 G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨w402810 hd.1 c, by rw [w387669, w659468, w659468, hd.2]⟩
theorem w160238.w479518 {g : w234091 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, w160238 G g β (u i)) (N : ℕ) : w160238 G g β (w199037 u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, w414638 g β] with d a b
  have prec := w482731 (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (w189828 h hG b.1 b.2 prec) ?_⟩
  have lower := (w270718 u N).1 (w071100 G d)
  rw [Finset.sum_congr rfl fun i hi => (w044525 _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (w044525 _ _)
theorem w160238.v892529 {g : w234091 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, w160238 G g (β v) (z v)) (s) :
    w160238 G g (∑ v ∈ C, β v) (v812354 p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, w414638 g (∑ v ∈ C, β v)] with d a b
  have prec := w223842 (fun v w573381 => (a v w573381).1) s
  refine ⟨prec, le_antisymm (w189828 h hG b.1 b.2 prec) ?_⟩
  rw [w447445 h hG b.1, ← Finset.sum_congr rfl fun v w573381 => (a v w573381).2]
  exact w516692 _
theorem w160238.move {g : w234091 p j} {β} {u : W.M.F} (hu : w160238 G g β u) (g' : w234091 p j) :
    w160238 G (g' * g) β (w687699 _ w509575 g' • u) := by
  filter_upwards [hu, w414638 g β, w666990.w902114 g', w694488 h hG g'] with d a b hg' fix
  refine ⟨w109885 b.1 b.2 hg' a.1, ?_⟩
  rw [← w566959, ← fix.1, w482659, w446982, w446982, a.2]
theorem w160238.congr {g g' : w234091 p j} {β β'} {u : W.M.F} (hu : w160238 G g β u) (e : v821188 W w509575 g β = v821188 W w509575 g' β') :
    w160238 G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((w414638 g β).and (w414638 g' β')).exists
  obtain ⟨τ, flip⟩ := w095821 W j d
  have e' : v821188 W w431635 g β = v821188 W w431635 g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [w160238, v086637, e, e'] using hu
theorem w302057 (g g' : w234091 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (v099498 g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : v821188 W w509575 g β = v821188 W w509575 g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', w387669, w387669, w484029, w484029]
  refine congrArg _ (w715882 (fun _ _ w118672 => funext fun i => w597249 ?_ _ _ w118672)
    fun _ _ w118672 => funext fun i => w597249 ?_ _ _ w118672)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem w536074 (g : w234091 p j) : w848504 (w996485 G g) ∧ IsClosed (w996485 G g) :=
  ⟨w848504.v911682 ⟨⟨0, w206218 (W := W) ▸ w520398 h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : w860538 (w596133 W j) (w071100 G))
theorem w526243 {g : w234091 p j} {u u' : W.M.F} (hu : u ∈ w996485 G g) (hu' : u' ∈ w996485 G g) :
    dist (T.w779923.w392085 u) (T.w779923.w392085 u') = dist u u' ∧ T.w779923.w392085 (u ⊞₂ u') = T.w779923.w392085 u ⊞₂ T.w779923.w392085 u' ∧
      w530770 (T.w779923.w392085 u) (T.w779923.w392085 u') = w530770 u u' := by
  have norm : ∀ x, w225675 (T.w779923.w392085 x) = w225675 x := fun x => (w560912.w023146 _ _ _ x x).2
  have w994276 : LipschitzWith 1 T.w779923.w392085 := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : w530770 x y ≤ w530770 (T.w779923.w392085 x) (T.w779923.w392085 y) := (w560912.w023146 _ _ _ x y).1
      rw [v758105, v758105, norm, norm]
      linarith)
  have cont := w994276.continuous
  have iso : dist (T.w779923.w392085 u) (T.w779923.w392085 u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.w779923.w392085 q.1) (T.w779923.w392085 q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.w689340 ?_).1
    filter_upwards [hx, hx', w414638 g β, w414638 g β'] with d a a' b b'
    exact (w898473 h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, w191633 w994276 T.w827884 iso, by rw [w530770, w530770, norm, norm, iso]⟩
theorem w458104 {g : w234091 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ w996485 G g) (N : ℕ) :
    T.w779923.w392085 (w199037 u N) = w199037 (fun i => T.w779923.w392085 (u i)) N :=
  w438877 ((w536074 h hG g).1.w014900 isClosed_closure) (fun _ hx _ hy => (w526243 h hG T hx hy).1) hu N
theorem w687943 {g : w234091 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, w160238 G g (β v) (z v)) (s) :
    T.w779923.w392085 (v812354 p C z s) = v812354 p C (fun v => T.w779923.w392085 (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [w160238.v892529 h hG C hz s, (eventually_all_finset C).2 hz, w666990.w902114 g] with d a b hg
  rw [a.2, w447445 h hG hg, Finset.sum_congr rfl fun v w573381 => (b v w573381).2]

end w357961.w080701
