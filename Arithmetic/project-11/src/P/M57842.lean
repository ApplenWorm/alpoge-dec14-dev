module

public import P.M38963
import P.M19633

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w188164
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {g g' : w234091 p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem w930299 : v086637 d g β u ↔ w232149 p j u ∧
    w903466.w478944 (w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d))) (w457746 W (w490805 (p ^ (j + 1)) w509575 d)) u ∧
    ∀ σ, w085080 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ v821188 W w431635 g β) = u ⊞₂ v821188 W w431635 g β := by
  simp only [v086637, w716440]
  exact and_congr_right fun _ => and_congr_left' ((w616543 _).w584887 u)

theorem w314045 {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, w232149 p j (z i)) :
    ∃ I, (∀ i ∈ s, w964890 I (z i)) ∧ ∀ l, v558972 (p ^ (j + 1)) (w431635 l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem w414638 (g : w234091 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, w666990.w231743 g d ∧ β.support ⊆ Finset.range d :=
  (w666990.w902114 g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem w109885 (hg : w666990.w231743 g d) (hβ : β.support ⊆ Finset.range d) (hg' : w666990.w231743 g' d) (hu : v086637 d g β u) :
    v086637 d (g' * g) β (w687699 _ w509575 g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := w930299.1 hu
  have w876644 := w480470 w509575 (v847862 p j) hg'
  refine w930299.2 ⟨⟨I ∪ w490805 _ w509575 d, (on.mono Finset.subset_union_left).renaming
    (w876644.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (w141987 d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [w903466.w478944, ← w446982 (w687699 _ w509575 g'), ← w446982 (w687699 _ w509575 g') u, (w665064 w876644).1, (w665064 w876644).2] at par
  · have both : w687699 _ w509575 g' • u ⊞₂ v821188 W w431635 (g' * g) β =
        (w687699 _ w509575 g' * w687699 _ w431635 g') • (u ⊞₂ v821188 W w431635 g β) := by
      have supp : w964890 (w490805 (p ^ (j + 1)) w431635 d) (v821188 W w431635 (g' * g) β) := w566959 (W := W) g' ▸
        (w354059 hg hβ).renaming (w480470 w431635 (v847862 p j) hg')
      rw [w497732, mul_smul, mul_smul, w377228 on off, w566959, supp _ _ w876644 (w277092 d d).symm]
    rw [both, ← mul_smul, hσ.v473848 (v847862 p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem w802760 (h : w232149 p j u) (g : w234091 p j) : u ∈ w441683 W w431635 g :=
  let ⟨_, on, off⟩ := h
  w026069 on off g
theorem w570719 {I J : Finset v642603} (h : w964890 I u) (hd : Disjoint J I) :
    w903466.w478944 (w851296 W (w886509 J)) (w457746 W J) u :=
  ((w616543 J).w584887 u).1 fun t => w560012 (h.v187697 hd t)
theorem w279372 (h : w964890 (w490805 (p ^ (j + 1)) w509575 d) u)
    (fix : ∀ σ, w085080 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ v821188 W w431635 g β) = u ⊞₂ v821188 W w431635 g β) :
    v086637 d g β u :=
  w930299.2 ⟨⟨_, h, w141987 d⟩, ((w616543 _).w584887 u).1 h.w990904, fix⟩

theorem w584328 {x : w583508 W (j + 1)} {m : ℝ} (hx : w759782 x m) (hg : w666990.w231743 g d) (hβ : β.support ⊆ Finset.range d)
    (hu : v086637 d g β u) : w530770 (V w509575 x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := w930299.1 hu
  obtain ⟨σ, hσ⟩ := w630247 (v847862 p j) (Finset.range d)
  have level := w588119 (W := W) w431635 g β
  have w403448 := w026069 on off g
  have w769438 : w964890 (w490805 _ w509575 d) (V w509575 x 1 (Finset.range d)) := w556411 hx hg ▸ w840221 hx.w228972.eqv hg
  have w990708 : w964890 (w490805 _ w431635 d) (V w431635 x g (Finset.range d)) := w840221 hx.w228972.eqv hg
  have w853289 := w354059 (W := W) (ι := w431635) hg hβ
  have h₁ : w530770 (V w509575 x 1 (Finset.range d)) u = w530770 (σ • V w509575 x 1 (Finset.range d)) (u ⊞₂ v821188 W w431635 g β) := by
    rw [← fix σ hσ, w446982, level.w828581 w403448 (w026069 w769438 (w141987 d) g),
      w450247 (w277092 d d) (w458071 hx.w228972) w769438 w853289, add_zero]
  have h₂ := w828581 (u ⊞₂ v821188 W w431635 g β) (σ • V w509575 x 1 (Finset.range d)) (w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)))
  rw [w767033 hx hσ, w556411 (ι := w431635) hx hg, w903466.w478944.w828581 (w616543 _) (w570719 w990708 (w277092 d d))
    (par.box (w616543 _) (w570719 w853289 (w277092 d d)))] at h₂
  have h₃ : w530770 (V w431635 x g (Finset.range d)) (u ⊞₂ v821188 W w431635 g β) = (β.sum fun _ b => b) * m := by
    rw [level.w828581 w403448 (w970308 hx.w228972.eqv), w450247 (w689074 off d).symm (w458071 hx.w228972) w990708 on, zero_add,
      w121152 hx hβ]
  rw [h₁, ← h₃, w044525, w044525 (V w431635 x g _)]
  linarith

theorem w898473 (hu : v086637 d g β u) (hu' : v086637 d g β' u') : v086637 d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := w930299.1 hu
  obtain ⟨w566051, par', fix'⟩ := w930299.1 hu'
  refine w930299.2 ⟨?_, par.box (w616543 _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', w937026, hI'⟩ := w566051
    exact ⟨I ∪ I', (w070183 _).1.box _ (on.mono Finset.subset_union_left) _ (w937026.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [w137293, ← (w588119 w431635 g β).w703333 w367691 (w588119 w431635 g β') (w802760 off g)
      (w802760 w566051 g), w497732, fix σ hσ, fix' σ hσ]

theorem w402810 (hu : v086637 d g β u) (c : ℝ≥0) : v086637 d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := w930299.1 hu
  refine w930299.2 ⟨⟨I, (w070183 I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [w387669, ← w658576, smul_comm, fix σ hσ]

theorem w482731 {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, w232149 p j (z i)) (hz : ∀ i ≤ N, v086637 d g β (z i)) :
    v086637 d g β (w199037 z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : w848504 𝒦 ∧ IsClosed 𝒦) => (w270718 z N).2.2.2 𝒦 (h.1.w014900 h.2)
  obtain ⟨I, on, hI⟩ := w314045 (s := Finset.Iic N) fun i _ => off i
  refine w930299.2 ⟨⟨I, mem z (w070183 I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (w270718 z N).2.2.2 _ (w076971 (w616543 _)) fun i hi => (w930299.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(w588119 w431635 g β).w455863 fun i => w802760 (off i) g]
  exact mem _ (w822078 {σ}) (fun i hi _ e => e ▸ (w930299.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem w408716 {τ : Type} (ι : ℕ ↪ ℕ) (g : w234091 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    w302273 (w441683 W ι g) (v821188 W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * w530770 z ((w636091 ι g l).top W) :=
  (w588119 ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem w223842 {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, v086637 d g (β v) (z v)) (s) : v086637 d g (∑ v ∈ C, β v) (v812354 p C z s) := by
  obtain ⟨I, on, hI⟩ := w314045 fun v w573381 => (hz v w573381).1
  refine w930299.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (w476190 (w616543 _) fun v w573381 => (w930299.1 (hz v w573381)).2.1).1, fun σ hσ => ?_⟩
  · rw [w862898]
    exact w996528 fun v w573381 => on v w573381 a I' ha hd
  · rw [← w438006 w367691 (fun v w573381 => w026069 (on v w573381) hI g) (fun v => w588119 w431635 g (β v))
      (w408716 w431635 g C β), w862898]
    exact w996528 fun v w573381 => (w930299.1 (hz v w573381)).2.2 σ hσ

theorem w750186 (h : w636820 p j u) : v086637 d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine w930299.2 ⟨⟨I, on, fun l => off _⟩, w570719 on (w689074 (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [w206218, w360789]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := w986675.1 hn <;> exact off _

theorem w375026 (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) {x : w583508 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • w851296 W E) : v086637 d g (Finsupp.single i ϱ) (x (w676138 w509575 g i)) := by
  have w639798 := w968086 w509575 (hg.2 i hi)
  have w405995 : w369767 (v908891 (w676138 w509575 g i) (w676138 w431635 g i)) := w250976.2 ⟨w081300 w509575 g i, w081300 w431635 g i,
    w188743 w639798 (w968086 w431635 (hg.2 i hi)) (w277092 d d)⟩
  refine w279372 ((hx.v062926 (w081300 w509575 g i)).w658189 w639798) fun σ hσ => ?_
  rw [w847889, w497732, hx _ _ (w081300 w509575 g i), smul_comm, w700113 _ (w081300 w431635 g i).1,
    hσ.w156784 (hg.2 i hi), hσ.w997334 (hg.2 i hi)]
  exact hle _ _ w405995

theorem w336529 (hg : w666990.w231743 g d) (hβ : β.support ⊆ Finset.range d) : v086637 d g β (v821188 W w509575 g β) := by
  have add : ∀ a b, v086637 d g a (v821188 W w509575 g a) → v086637 d g b (v821188 W w509575 g b) →
      v086637 d g (a + b) (v821188 W w509575 g (a + b)) := fun a b ha hb => w137293 (W := W) ▸ w898473 ha hb
  have zero : v086637 d g 0 (v821188 W w509575 g 0) :=
    w750186 ⟨∅, fun a _ _ _ => by rw [w206218, w834850], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, v086637 d g (Finsupp.single l c) (v821188 W w509575 g (Finsupp.single l c)) := fun l hl c => by
    rw [w847889]
    exact w375026 hg hl (x := fun E => c • w851296 W E) (fun a E hE => by rw [smul_comm, w700113 a hE.1]) (w291415.smul c)
  have neg : v086637 d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (v821188 W w509575 g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(w764119 hg).2]
    refine w279372 (by simpa [w036615.w662836, w036615.v480196, w036615.v114596] using (w036615.v114596 _).w208856.2) fun σ hσ => ?_
    rw [(w764119 hg).2, ← w839758 (w277092 d d)]
    exact (w665064 hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => v086637 d g a (v821188 W w509575 g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (w387669 (W := W) c ▸ w402810 neg c)

end w357961.w080701.w188164
