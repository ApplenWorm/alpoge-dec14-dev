module

public import P.M36749

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j d : ℕ}

namespace w703576
theorem w284476 (q l l' : ℕ) : v558972 q (w509575 l) ≠ v558972 q (w431635 l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem w116603 {q : ℕ} (l : ℕ) : v558972 q (w431635 l) ∉ w490805 q w509575 d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  w284476 q l' l e
omit [Fact p.Prime] in
theorem w717995 {σ : w328301} (hσ : w473735 p j d σ) {a : w617383 p j} (ha : a.support ⊆ Finset.range d) :
    w205776 σ (w864189 a) = (fun ω => w864189 a ω + v489398 _ w431635 a ω) ∧ w205776 σ (v489398 _ w431635 a) = v489398 _ w431635 a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem w981815 {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (w864189 (v663444 a : w617383 p j)) (w886509 (w773382 (p ^ (j + 1)) w509575 t)) :=
  w188743 (w896041 w509575 (s := {a}) Finsupp.support_single_subset) (w866709 _)
    (w258113 (by simpa using ha))
theorem w554095 (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G) {g : w234091 p j}
omit h hG in
theorem w279372 {β : ℕ →₀ ℝ} {u : W.M.F} (hu : w964890 (w490805 (p ^ (j + 1)) w509575 d) u)
    (hσ : ∀ σ, w473735 p j d σ → σ • (u ⊞₂ v821188 W w431635 g β) = u ⊞₂ v821188 W w431635 g β) : v086637 d g β u :=
  ⟨⟨_, hu, w116603⟩, hu.w990904, hσ⟩
include h hG
theorem w375026 (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    v086637 d g (Finsupp.single i 1) (v749107 G c (w864189 (v099498 g i))) ∧
      w530770 (w071100 G d) (v749107 G c (w864189 (v099498 g i))) = w530770 (w071100 G d) (v821188 W w509575 g (Finsupp.single i 1)) := by
  have theta : ∀ ι, v821188 W ι g (Finsupp.single i 1) = w851296 W (v489398 _ ι (v099498 g i)) := fun ι => by
    rw [w289509 ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], w068635]
  have u := w142250 g i
  have u' := w266779 w431635 g i
  have dep := fun ι => w968086 ι (hg.2 i hi)
  refine ⟨w279372 ((w296547 h hG u).2.w658189 (dep w509575)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (w864189 (v099498 g i)) (v489398 _ w431635 (v099498 g i)) := w188743 (dep w509575) (dep w431635)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact w116603 l')
    rw [theta, w497732, (w428192 h hG).eqv σ _ u, w700113 σ u'.1, (w717995 hσ (hg.2 i hi)).1,
      (w717995 hσ (hg.2 i hi)).2]
    exact w012682 h hG _ _ (w250976.2 ⟨u, u', ind⟩)
  · have prod := fun y => w782485 (Z := fun i => w864189 (v099498 g i)) (w618105 g (Finset.range d))
      (fun i _ => w296547 (c := i ∈ (∅ : Finset ℕ)) h hG (w142250 g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, w043445 h hG hg, w090382, (prod _ (w072898 h hG u)).1, (prod _ (w335514 u (w296547 h hG u))).1,
      w497642 h hG u, w583059 h hG u]
    simp
theorem w859980 (hg : w666990.w231743 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : v086637 d g β (w381257 s fun i => v749107 G (c i) (w864189 (v099498 g i))) ∧
      w530770 (w071100 G d) (w381257 s fun i => v749107 G (c i) (w864189 (v099498 g i))) = w530770 (w071100 G d) (v821188 W w509575 g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [w289509 w509575 g hβ, w715694, w715694]
    refine ⟨w279372 (w070183 _).1.zero fun σ _ => ?_, rfl⟩
    rw [w289509 w431635 g hβ, w715694, w360789, w834850]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := w554095 s
    have hs' := (Finset.subset_insert a s).trans hs
    have w437290 := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := w375026 h hG hg (Finset.mem_range.1 w437290) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := w898473 h hG hg (Finsupp.support_single_subset.trans (by simpa using w437290)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(w992815 h hG g _ c).v354434 ha, e]
    exact ⟨this.1, this.2.1⟩
theorem w318504 {w053045 : Submodule (ZMod p) (v954643 p)} (hB : w053045 ≤ w691908 p d) (hg : w666990.w231743 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    v086637 d' g β (w332852 G w053045 d) ∧ w530770 (w071100 G d') (w332852 G w053045 d) = w530770 (w071100 G d') (v821188 W w509575 g β) := by
  obtain ⟨k, s, ha⟩ := w116988 (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, v821188 W ι g β = v821188 W ι k β := fun ι => by
    rw [w289509 ι g hβ', w289509 ι k hβ', ← w581549 ι hg, ← w581549 ι ha.1]
  rw [w573309 h hG ha, v086637, theta, theta]
  exact w859980 h hG (w185742 ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end w703576
open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)}
include h hG
theorem w438129 (hB : w053045 ≤ w691908 p d) {g : w234091 p j} (hg : w666990.w231743 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    v086637 d g β (w332852 G w053045 d) ∧ w530770 (w071100 G d) (w332852 G w053045 d) = w530770 (w071100 G d) (v821188 W w509575 g β) :=
  w318504 h hG hB hg hβ le_rfl
theorem w184241 (hB : w053045 ≤ w691908 p d) (hB' : w815867 ≤ w691908 p d) :
    w530770 (w071100 G d) (w332852 G w053045 d ⊞₂ w332852 G w815867 d) = w530770 (w071100 G d) (w332852 G w053045 d) + w530770 (w071100 G d) (w332852 G w815867 d) := by
  obtain ⟨β, supp, hβ⟩ := w554095 (Finset.range d)
  obtain ⟨p₁, i₁⟩ := w438129 h hG hB (w008213 d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := w438129 h hG hB' (w008213 d) β (by simpa using hβ)
  exact (w898473 h hG (w008213 d) supp supp p₁ p₂ i₁ i₂).2.2

theorem w305012 {d₀ : ℕ} (hB : w053045 ≤ w691908 p d₀) : w668408 (w071100 G) (w332852 G w053045) := by
  refine w467757 (y := w332852 G w053045 d₀) (y' := w071100 G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (w237055 hd)
    have mem := w296547 (c := False) h hG (w142250 1 d)
    rw [w000785 G not_false] at mem
    have zero : ∀ y : W.M.F, v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) y → w530770 (G.up (j + 1) (w864189 (v663444 d))) y = 0 :=
      fun y => w145035 (w981815 Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (w386418 h hG hd').2.1
    have f₂ := (w386418 h hG (bot_le (a := w691908 p d))).2.1
    rw [← ih, ← w710765 h hG, ← w710765 h hG, w394180 h hG hd', w394180 h hG bot_le]
    refine w672475 _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((w140289 _).1.box _ f₁ _ f₂), add_zero]
theorem w275263 (g : w234091 p j) (i : ℕ) : w668408 (w071100 G) fun d => w151294 G g ((Finset.range d).erase i) := by
  refine w467757 (y := 0) (y' := G.up (j + 1) (w864189 (v099498 g i))) ?_
  filter_upwards [w666990.w902114 g, eventually_gt_atTop i] with d hg hi
  rw [w043445 h hG hg, w090382, (w992815 h hG g _ _).erase (Finset.mem_range.2 hi),
    ← w672475 (w151294 G g ((Finset.range d).erase i)) 0 _ (by simp), w305512]
  rfl

end w357961.w080701
