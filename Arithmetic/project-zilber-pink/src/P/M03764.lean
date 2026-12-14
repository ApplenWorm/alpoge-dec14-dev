module

public import P.M25016

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w668408 w467757 w070183 w968086 w672475)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w703576
export _root_.w357961.w080701.w703576 (w715694 w068635)
end w357961.w534253.w357961.w080701.w703576
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j d : ℕ}

namespace w703576
open _root_.w357961.w080701.w703576
theorem w284476 (q l l' : ℕ) : v558972 q (w509575 l) ≠ v558972 q (w431635 l') := by
  intro e
  have h : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem w116603 {q : ℕ} (l : ℕ) : v558972 q (w431635 l) ∉ w490805 q w509575 d := by
  intro hm
  obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
  exact w284476 q m l e
omit [Fact p.Prime] in
theorem w717995 {σ : w328301} (hσ : w473735 p j d σ) {a : w617383 p j} (ha : a.support ⊆ Finset.range d) :
    w205776 σ (w864189 a) = (fun ω => w864189 a ω + v489398 _ w431635 a ω) ∧ w205776 σ (v489398 _ w431635 a) = v489398 _ w431635 a := by
  refine ⟨funext fun ω => ?_, funext fun ω => ?_⟩ <;>
    simp only [w205776, v489398, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl => congrArg (a l * ·) ?_
  exacts [congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).1 ω,
    congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem w981815 {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (w864189 (v663444 a : w617383 p j)) (w886509 (w773382 (p ^ (j + 1)) w509575 t)) := by
  exact w188743 (w896041 w509575 Finsupp.support_single_subset) (w866709 _)
    (w258113 (Finset.disjoint_singleton_left.2 ha))
theorem w554095 (s : Finset ℕ) :
    ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 := by
  exact ⟨Finsupp.indicator s fun _ _ => 1, Finsupp.support_indicator_subset _ _, fun i => by
    simp [Finsupp.indicator_apply]⟩
variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {g : w234091 p j}
omit h hG in
theorem w279372 {β : ℕ →₀ ℝ} {u : W.M.F} (hu : w964890 (w490805 (p ^ (j + 1)) w509575 d) u)
    (hσ : ∀ σ, w473735 p j d σ → σ • (u ⊞₂ v821188 W w431635 g β) = u ⊞₂ v821188 W w431635 g β) :
    v086637 d g β u := by
  exact ⟨⟨_, hu, fun l => w116603 l⟩, hu.w990904, hσ⟩
include h hG
theorem w375026 (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    v086637 d g (Finsupp.single i 1) (v749107 G c (w864189 (v099498 g i))) ∧
      w530770 (w071100 G d) (v749107 G c (w864189 (v099498 g i))) = w530770 (w071100 G d) (v821188 W w509575 g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := w266779 w509575 g i
  have w456816 (ι : ℕ ↪ ℕ) : v821188 W ι g (.single i 1) = w851296 W (v489398 _ ι (v099498 g i)) := by
    rw [w289509 ι g (s := {i}) fun k => by simp [Finsupp.single_apply, eq_comm],
      w703576.w068635]
  have e (y) (hy : w227749 (w864189 (v099498 g i)) (v749107 G (i ∈ (∅ : Finset ℕ)) (w864189 (v099498 g i))) y) :
      w530770 (w071100 G d) y = w530770 (v749107 G (i ∈ (∅ : Finset ℕ)) (w864189 (v099498 g i))) y := by
    rw [w043445 h hG hg, w090382]
    exact (w782485 (Z := fun l => w864189 (v099498 g l)) (w618105 g _)
      (fun l _ => w296547 (c := l ∈ (∅ : Finset ℕ)) h hG (w266779 w509575 g l))
      (Finset.mem_range.2 hi) hy).1
  refine ⟨w279372 ((w296547 h hG hL).2.w658189 (w968086 w509575 sup)) fun σ hσ => ?_, ?_⟩
  · have := w717995 hσ sup
    rw [w456816, w497732, (w428192 (c := c) h hG).eqv σ _ hL, w700113 σ (w266779 w431635 g i).1, this.1,
      this.2]
    exact w012682 h hG _ _ (w250976.2 ⟨hL, w266779 w431635 g i, w188743
      (w968086 w509575 sup) (w968086 w431635 sup) (Finset.disjoint_right.2 fun _ hn =>
        let ⟨l, _, e⟩ := Finset.mem_image.1 hn; e ▸ w116603 l)⟩)
  · rw [w456816, e _ (w072898 h hG hL), e _ (w335514 hL (w296547 h hG hL))]
    simp [w497642 h hG hL, w583059 h hG hL]
theorem w859980 (hg : w666990.w231743 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ Finset.range d) {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    v086637 d g β (w381257 s fun i => v749107 G (c i) (w864189 (v099498 g i))) ∧
      w530770 (w071100 G d) (w381257 s fun i => v749107 G (c i) (w864189 (v099498 g i))) = w530770 (w071100 G d) (v821188 W w509575 g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hβ, Finsupp.single_apply]
  clear hβ
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : v821188 W ι g 0 = 0 := w703576.w715694 _
    rw [Finset.sum_empty, w703576.w715694, t0]
    exact ⟨w279372 (w070183 _).1.zero fun σ _ => by rw [t0, w305512, w834850], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨p₀, e₀⟩ := w375026 h hG hg (Finset.mem_range.1 h₁) (c a)
    obtain ⟨p₁, e₁⟩ := ih h₂
    rw [Finset.sum_insert ha, (w992815 h hG g _ c).v354434 ha]
    exact (w898473 h hG hg (by simpa using h₁) (Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.2 fun i hi => by simpa using h₂ hi)) p₀ p₁ e₀ e₁).imp_right And.left
theorem w318504 {w053045 : Submodule (ZMod p) (v954643 p)} (hB : w053045 ≤ w691908 p d) (hg : w666990.w231743 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    v086637 d' g β (w332852 G w053045 d) ∧ w530770 (w071100 G d') (w332852 G w053045 d) = w530770 (w071100 G d') (v821188 W w509575 g β) := by
  obtain ⟨g', s, ha⟩ := w116988 (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := fun i => by simpa using hβ i
  have w456816 (ι) : v821188 W ι g' β = v821188 W ι g β := by
    rw [w289509 ι g' hβ', w289509 ι g hβ', ← w581549 ι ha.1, ← w581549 ι hg]
  obtain ⟨hp, e⟩ := w859980 h hG (w185742 ha.1 hd) (· ∈ s) (Finset.range_subset_range.2 hd) hβ'
  rw [w573309 h hG ha, w090382]
  refine ⟨?_, e.trans (by rw [w456816])⟩
  unfold v086637 at hp ⊢
  rwa [← w456816]
end w703576
open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)}
include h hG
theorem w438129 (hB : w053045 ≤ w691908 p d) {g : w234091 p j} (hg : w666990.w231743 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    v086637 d g β (w332852 G w053045 d) ∧ w530770 (w071100 G d) (w332852 G w053045 d) = w530770 (w071100 G d) (v821188 W w509575 g β) := by
  exact w318504 h hG hB hg hβ le_rfl
theorem w184241 (hB : w053045 ≤ w691908 p d) (hB' : w815867 ≤ w691908 p d) :
    w530770 (w071100 G d) (w332852 G w053045 d ⊞₂ w332852 G w815867 d) = w530770 (w071100 G d) (w332852 G w053045 d) + w530770 (w071100 G d) (w332852 G w815867 d) := by
  obtain ⟨β, hs, hβ⟩ := w554095 (Finset.range d)
  have u (B) (hB : B ≤ w691908 p d) := w438129 h hG hB (w008213 d) β fun i => by simpa using hβ i
  exact (w898473 h hG (w008213 d) hs hs (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem w305012 {d₀ : ℕ} (hB : w053045 ≤ w691908 p d₀) : w668408 (w071100 G) (w332852 G w053045) := by
  refine w467757 (y := w332852 G w053045 d₀) (y' := w071100 G d₀) ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have w259668 := hB.trans (w237055 hd)
    have hw := w296547 (c := False) (L := w864189 (v663444 d)) h hG (w501424 (by simp [w688438]))
    rw [w000785 G not_false] at hw
    have w338389 := (w386418 h hG w259668).2.1
    have w202373 := (w386418 h hG (bot_le (a := w691908 p d))).2.1
    rw [w394180 h hG w259668, ← w710765 h hG, w394180 h hG bot_le, w672475 _ _ _ (by
      rw [w145035 (w981815 (by simp)) hw.1 hw.2 w338389, w145035 (w981815 (by simp)) hw.1 hw.2 w202373,
        w145035 (w981815 (by simp)) hw.1 hw.2 ((w140289 _).1.box _ w338389 _ w202373), add_zero]),
      w710765 h hG, ih]
theorem w275263 (g : w234091 p j) (i : ℕ) : w668408 (w071100 G) fun d => w151294 G g ((Finset.range d).erase i) := by
  apply w467757
  filter_upwards [w694488 h hG g, eventually_gt_atTop i] with d hd hi
  have fl : w517465 (Finset.range d) fun l => G.up (j + 1) (w864189 (v099498 g l)) :=
    w992815 h hG g _ fun _ => False
  rw [hd.2, w151294, w151294, fl.erase (Finset.mem_range.2 hi)]
  simpa using w672475 _ 0 _ (by simp)
end w357961.w534253.w357961.w080701
