module

public import P.M48059

import P.M99320

import P.M19633

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w860538 w270718 w135277 w911203)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w860538
export _root_.w357961.w080701.w860538 (w689340)
end w357961.w534253.w357961.w080701.w860538
namespace w357961.w534253.w357961.w080701.w848504
export _root_.w357961.w080701.w848504 (v911682)
end w357961.w534253.w357961.w080701.w848504
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560 w188164

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w407738 (g : w234091 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    w369767 fun ω α => w864189 (v099498 g (i α)) ω :=
  w029197 w509575 g i

theorem w022300 (g : w234091 p j) (l : ℕ) : (w636091 w509575 g l).Is (w864189 (v099498 g l)) :=
  w243620 w509575 g l

theorem w501424 {a : w617383 p j} (h : w135277 a ≠ 0) : w369767 (w864189 a) := by
  obtain ⟨g, hg⟩ := w911203 (m := 1) (fun _ => a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩
  rw [← (hg 0 : v099498 g 0 = a)]
  exact w081300 w509575 g 0

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)

include h hG

private theorem w027784 {g : w234091 p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : w666990.w231743 g d) (hβ : β.support ⊆ Finset.range d) :
    w530770 (w071100 G d) (v821188 W w509575 g β) = (β.sum fun _ b => b) * (j * v489123 η) := by
  have hN := w394632 h hG
  show w530770 (V w509575 (w583508.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [w556411 hN hg]
  exact w121152 hN hβ

private theorem w113574 {d : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    w530770 (w071100 G d) (v821188 W w509575 g β) = (β.sum fun _ b => b) * (j * v489123 η) :=
  w027784 h hG hg hβ

private theorem w447445 {d : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    w530770 (w071100 G d) (v821188 W w509575 g (∑ v ∈ C, β v)) = ∑ v ∈ C, w530770 (w071100 G d) (v821188 W w509575 g (β v)) := by
  have hn := w394632 h hG
  have hk : w071100 G d ∈ w441683 W w509575 g := Set.mem_of_eq_of_mem (w556411 hn hg) (w970308 hn.w228972.eqv)
  refine ((w408716 w509575 g C β).w360990 _ hk).trans (Finset.sum_congr rfl ?_)
  intro v _
  exact ((w588119 w509575 g (β v)).w360990 _ hk).symm

theorem w019895 (g g' : w234091 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (v099498 g' '' s')) :
    w151294 G g s = w151294 G g' s' :=
  w973443 (ι := w509575) (w394632 h hG) e

theorem w694488 (g : w234091 p j) : ∀ᶠ d in atTop, (w596133 W j).w392085 g (w071100 G d) = w071100 G d ∧ w071100 G d = w151294 G g (Finset.range d) := by
  have hN := w394632 h hG
  filter_upwards [w666990.w902114 g] with d hd
  have hr := w556411 (ι := w509575) hN hd
  refine ⟨?_, hr⟩
  rw [w482659]
  show w687699 _ w509575 g • V w509575 (w583508.up (j + 1) G) 1 (Finset.range d) = V w509575 (w583508.up (j + 1) G) 1 (Finset.range d)
  rw [w742412 hN.w228972.eqv, mul_one, hr]

theorem w413497 (g : w234091 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, w530770 (w071100 G d) (v821188 W w509575 g β) = (β.sum fun _ b => b) * (j * v489123 η) := by
  filter_upwards [w414638 g β] with d hd
  exact w027784 h hG hd.1 hd.2

theorem w189828 {d : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : v086637 d g β u) : w530770 (w071100 G d) u ≤ w530770 (w071100 G d) (v821188 W w509575 g β) := by
  rw [w027784 h hG hg hβ]
  exact w584328 (w394632 h hG) hg hβ hu

theorem w898473 {d : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : v086637 d g β u) (hu' : v086637 d g β' u')
    (e : w530770 (w071100 G d) u = w530770 (w071100 G d) (v821188 W w509575 g β)) (e' : w530770 (w071100 G d) u' = w530770 (w071100 G d) (v821188 W w509575 g β')) :
    v086637 d g (β + β') (u ⊞₂ u') ∧ w530770 (w071100 G d) (u ⊞₂ u') = w530770 (w071100 G d) (v821188 W w509575 g (β + β')) ∧
      w530770 (w071100 G d) (u ⊞₂ u') = w530770 (w071100 G d) u + w530770 (w071100 G d) u' := by
  have hs : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have P := w188164.w898473 hu hu'
  have up := w189828 h hG hg hs P
  have low : w530770 (w071100 G d) u + w530770 (w071100 G d) u' ≤ w530770 (w071100 G d) (u ⊞₂ u') := by
    exact w828581 (w071100 G d) u u'
  have t := w027784 h hG hg hs
  rw [w027784 h hG hg hβ] at e
  rw [w027784 h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

theorem w520398 (g : w234091 p j) (β : ℕ →₀ ℝ) : w160238 G g β (v821188 W w509575 g β) :=
  (w414638 g β).mono fun _ hd => ⟨w336529 hd.1 hd.2, rfl⟩

theorem w112935 (g : w234091 p j) {y : W.M.F} (hy : w636820 p j y) : w160238 G g 0 y := by
  have hN := w394632 h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [w666990.w902114 g] with d hd
  refine ⟨w750186 ⟨I, hI, hO⟩, ?_⟩
  rw [w206218, w087532]
  show w530770 (V w509575 (w583508.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [w556411 hN hd]
  exact w450247 (w689074 (fun l => hO _) d).symm (w458071 hN.w228972) (w840221 hN.w228972.eqv hd) hI

theorem w800500 (g : w234091 p j) (i : ℕ) {x : w583508 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • w851296 W E)
    (hip : ∀ L, w369767 L → w530770 (x L) (G.up (j + 1) L) = ϱ * (j * v489123 η)) :
    w160238 G g (Finsupp.single i ϱ) (x (w864189 (v099498 g i))) := by
  have hN := w394632 h hG
  filter_upwards [(w666990.w902114 g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨w375026 hd hi hx hle, ?_⟩
  have hs : (Finsupp.single i (ϱ : ℝ)).support ⊆ Finset.range d :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi))
  have w977210 := w081300 w509575 g i
  rw [w027784 h hG hd hs, Finsupp.sum_single_index rfl, ← hip _ w977210, w044525 (x (w676138 w509575 g i))]
  show w530770 (V w509575 (w583508.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [w556411 hN hd]
  exact w850226 hN.w228972 (Finset.mem_range.2 hi) fun σ hσ => by rw [hx σ _ w977210, hσ]

theorem w160238.box {g : w234091 p j} {β β'} {u u' : W.M.F} (hu : w160238 G g β u) (hu' : w160238 G g β' u') :
    w160238 G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', w414638 g β, w414638 g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (w357961.w080701.w898473 h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem w160238.smul {g : w234091 p j} {β} {u : W.M.F} (hu : w160238 G g β u) (c : ℝ≥0) : w160238 G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨w402810 hp c, by rw [w387669, w659468, w659468, e]⟩

theorem w160238.w479518 {g : w234091 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, w160238 G g β (u i)) (N : ℕ) : w160238 G g β (w199037 u N) := by
  have off : ∀ i, w232149 p j (u i) := fun i => (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ Finset.range (N + 1), v086637 d g β (u i) ∧ w530770 (w071100 G d) (u i) = w530770 (w071100 G d) (v821188 W w509575 g β) :=
    (eventually_all_finset _).2 fun i _ => hu i
  filter_upwards [ev, w414638 g β] with d hd ⟨hg, hβ⟩
  have P := w482731 off fun i hi => (hd i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (w189828 h hG hg hβ P) ?_⟩
  have low := (w270718 u N).1 (w071100 G d)
  rw [Finset.sum_congr rfl fun i hi => by rw [w044525, (hd i hi).2], Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [w044525 (v821188 W w509575 g β) (w071100 G d), w044525 (w199037 u N) (w071100 G d)]

theorem w160238.v892529 {g : w234091 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, w160238 G g (β v) (z v)) (s) :
    w160238 G g (∑ v ∈ C, β v) (v812354 p C z s) := by
  have ev := (w414638 g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v w573381 =>
    (hz v w573381).and (w414638 g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, w573381⟩
  have P := w223842 (fun v hv' => (w573381 v hv').1.1) s
  refine ⟨P, le_antisymm (w189828 h hG hd hs P) ?_⟩
  rw [w027784 h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' => ?_) (w516692 _)
  rw [(w573381 v hv').1.2, w027784 h hG hd (w573381 v hv').2.2]

theorem w160238.move {g : w234091 p j} {β} {u : W.M.F} (hu : w160238 G g β u) (g' : w234091 p j) :
    w160238 G (g' * g) β (w687699 _ w509575 g' • u) := by
  have hN := w394632 h hG
  filter_upwards [hu, w414638 g β, w666990.w902114 g', w666990.w902114 (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' w836134
  refine ⟨w109885 hd hβ hd' hp, ?_⟩
  have fix : w687699 (p ^ (j + 1)) w509575 g' • w071100 G d = w071100 G d := by
    show w687699 _ w509575 g' • V w509575 (w583508.up (j + 1) G) 1 (Finset.range d) = V w509575 (w583508.up (j + 1) G) 1 (Finset.range d)
    rw [w742412 hN.w228972.eqv, mul_one, ← w556411 hN hd']
  rw [w027784 h hG w836134 hβ, ← w027784 h hG hd hβ, ← e, ← w446982 (w687699 (p ^ (j + 1)) w509575 g') (w071100 G d) u, fix]

theorem w160238.congr {g g' : w234091 p j} {β β'} {u : W.M.F} (hu : w160238 G g β u) (e : v821188 W w509575 g β = v821188 W w509575 g' β') :
    w160238 G g' β' u := by
  filter_upwards [hu, w414638 g β, w414638 g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := w095821 W j d
  have hO : v821188 W w431635 g β = v821188 W w431635 g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
  obtain ⟨⟨hoff, w028350, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, w028350, fun σ hσ => hO ▸ hshift σ hσ⟩, e ▸ hip⟩

theorem w302057 (g g' : w234091 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (v099498 g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : v821188 W w509575 g β = v821188 W w509575 g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have w590779 : ∀ {g g' : w234091 p j} {s s' : Finset ℕ}, Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s) =
      Submodule.span (ZMod (p ^ (j + 1))) (v099498 g' '' s') → w704569 (fun ω (l : s) => w676138 w509575 g l ω) fun ω (l : s') => w676138 w509575 g' l ω :=
    fun e ω ω' hz => funext fun l => w597249 (by rw [← e]; exact Submodule.subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', w387669, w387669, w484029, w484029, w715882 (w590779 e) (w590779 e.symm)]

theorem w536074 (g : w234091 p j) : w848504 (w996485 G g) ∧ IsClosed (w996485 G g) := by
  refine ⟨w848504.v911682 ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ => ⟨_, w160238.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ => ⟨_, w160238.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [w206218] using w520398 h hG g 0

private theorem w113545 {g : w234091 p j} {β : ℕ →₀ ℝ} {u : W.M.F} (hu : w160238 G g β u) :
    ∀ᶠ d in atTop, w530770 (w071100 G d) u = (β.sum fun _ b => b) * (j * v489123 η) :=
  (hu.and (w413497 h hG g β)).mono fun _ hd => hd.1.2.trans hd.2

variable (T : w860538 (w596133 W j) (w071100 G))

theorem w526243 {g : w234091 p j} {u u' : W.M.F} (hu : u ∈ w996485 G g) (hu' : u' ∈ w996485 G g) :
    dist (T.w779923.w392085 u) (T.w779923.w392085 u') = dist u u' ∧ T.w779923.w392085 (u ⊞₂ u') = T.w779923.w392085 u ⊞₂ T.w779923.w392085 u' ∧
      w530770 (T.w779923.w392085 u) (T.w779923.w392085 u') = w530770 u u' := by
  set S : Set W.M.F := {u | ∃ β, w160238 G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.w779923.w392085 x.1) (T.w779923.w392085 x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (w860538.w689340 T ?_).1
    filter_upwards [w113545 h hG hx, w113545 h hG hy, w113545 h hG (w160238.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.w779923.w392085 u) (T.w779923.w392085 u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F => dist (T.w779923.w392085 x.1) (T.w779923.w392085 x.2)) (g := fun x => dist x.1 x.2) hS
      (by have := T.w779923.w178083.continuous; fun_prop) continuous_dist hmem
  have hip : w530770 (T.w779923.w392085 u) (T.w779923.w392085 u') = w530770 u u' := by
    have e := v758105 (T.w779923.w392085 u) (T.w779923.w392085 u')
    have e' := v758105 u u'
    rw [hdist, T.w779923.w785356, T.w779923.w785356] at e
    linarith
  exact ⟨hdist, T.w779923.w939713 hip, hip⟩

theorem w458104 {g : w234091 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ w996485 G g) (N : ℕ) :
    T.w779923.w392085 (w199037 u N) = w199037 (fun i => T.w779923.w392085 (u i)) N :=
  w438877 ((w536074 h hG g).1.w014900 isClosed_closure) (fun _ hx _ hy => (w526243 h hG T hx hy).1) hu N

theorem w687943 {g : w234091 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, w160238 G g (β v) (z v)) (s) :
    T.w779923.w392085 (v812354 p C z s) = v812354 p C (fun v => T.w779923.w392085 (z v)) s := by
  refine T.bot C z s ?_
  have w264725 : ∀ᶠ d in atTop, ∀ v ∈ C, w530770 (w071100 G d) (z v) = ((β v).sum fun _ b => b) * (j * v489123 η) :=
    (eventually_all_finset C).2 fun v w573381 => w113545 h hG (hz v w573381)
  filter_upwards [w264725, w113545 h hG (w160238.v892529 h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]

end w357961.w534253.w357961.w080701
