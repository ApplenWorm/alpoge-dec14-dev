module

public import P.M09649

import P.M19633

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w662836)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w188164
export _root_.w357961.w080701.w188164 (w438006 w996528 w476190)
end w357961.w534253.w357961.w080701.w188164
namespace w357961.w534253.w357961.w080701.w302273
export _root_.w357961.w080701.w302273 (w703333)
end w357961.w534253.w357961.w080701.w302273
namespace w357961.w534253.w357961.w080701.w964890
export _root_.w357961.w080701.w964890 (w990904)
end w357961.w534253.w357961.w080701.w964890
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w199037 w291415 w438877)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w188164
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w188164

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {g g' : w234091 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

theorem w930299 : v086637 d g β u ↔ w232149 p j u ∧
    w903466.w478944 (w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d))) (w457746 W (w490805 (p ^ (j + 1)) w509575 d)) u ∧
    ∀ σ, w085080 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ v821188 W w431635 g β) = u ⊞₂ v821188
        W w431635 g β := by
  have hFE : (w036615.v114596 (w490805 (p ^ (j + 1)) w509575 d)).top W = w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)) := by
    rw [w036615.v385934]; exact one_smul _ _
  unfold v086637
  rw [hFE, (w616543 _).w083920]
  simp only [w716440]

theorem w314045 {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, w232149 p j (z i)) :
    ∃ I, (∀ i ∈ s, w964890 I (z i)) ∧ ∀ l, v558972 (p ^ (j + 1)) (w431635 l) ∉ I := by
  classical
  choose! I hI hO using h
  refine ⟨s.biUnion I, fun i hi => (hI i hi).mono (Finset.subset_biUnion_of_mem I hi),
      fun l hl => ?_⟩
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hO i hi l hl

omit [Fact p.Prime] in
theorem w414638 (g : w234091 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, w666990.w231743 g d ∧ β.support ⊆ Finset.range d := by
  refine (w666990.w902114 g).and ((eventually_ge_atTop (β.support.sup id + 1)).mono ?_)
  intro d hd l hl
  exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hl) (Nat.lt_of_succ_le hd))

private theorem w096231 (q d l : ℕ) : v558972 q (w509575 l) ∉ w490805 q w431635 d := fun hl => by
  obtain ⟨l', -, e⟩ := w825548.1 hl
  exact w970262 l l' (w957760.1 e).symm

theorem w109885 (hg : w666990.w231743 g d) (hβ : β.support ⊆ Finset.range d) (hg' : w666990.w231743 g' d)
    (hu : v086637 d g β u) :
    v086637 d (g' * g) β (w687699 _ w509575 g' • u) := by
  have w105579 := v847862 p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := w930299.1 hu
  have w425014 := w480470 w509575 w105579 hg'
  have w445967 : w687699 (p ^ (j + 1)) w431635 g' • u = u := w377228 hI hO g'
  have w612381 : w687699 (p ^ (j + 1)) w509575 g' • v821188 W w431635 (g' * g) β = v821188 W w431635 (g' * g) β := by
    rw [← w566959]
    exact w377228 ((w354059 hg hβ).renaming (w480470 w431635 w105579 hg'))
        (w096231 _ d) g'
  have key : w687699 (p ^ (j + 1)) w509575 g' • u ⊞₂ v821188 W w431635 (g' * g) β =
      (w687699 (p ^ (j + 1)) w509575 g' * w687699 (p ^ (j + 1)) w431635 g') • (u ⊞₂ v821188 W w431635 g β) := by
    rw [mul_smul, w497732 (w687699 (p ^ (j + 1)) w431635 g'), w445967, w566959, w497732, w612381]
  obtain ⟨e1, e2⟩ := w665064 (W := W) w425014
  refine w930299.2 ⟨⟨I ∪ w490805 (p ^ (j + 1)) w509575 d,
    (hI.mono Finset.subset_union_left).renaming (w425014.mono Finset.subset_union_right),
    fun l hl => (Finset.mem_union.1 hl).elim (hO l) (w141987 d l)⟩, ?_, fun σ hσ => ?_⟩
  · show w530770 _ _ + w530770 _ _ = 0
    rw [← e1, ← e2, w446982, w446982]
    exact hp
  · rw [key, ← mul_smul, w085080.v473848 w105579 hσ hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem w802760 (h : w232149 p j u) (g : w234091 p j) : u ∈ w441683 W w431635 g := by
  obtain ⟨I, hI, hO⟩ := h
  exact w026069 hI hO g

theorem w570719 {I J : Finset v642603} (h : w964890 I u) (hd : Disjoint J I) :
    w903466.w478944 (w851296 W (w886509 J)) (w457746 W J) u := by
  have w990904 : w560912.w746031 (w851296 W (w886509 J)) (w457746 W J) u := fun t => w560012 (w964890.v187697 h hd t)
  exact (w616543 J).w083920.1 w990904

theorem w279372 (h : w964890 (w490805 (p ^ (j + 1)) w509575 d) u)
    (fix : ∀ σ, w085080 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ v821188 W w431635 g β) = u ⊞₂
        v821188 W w431635 g β) :
    v086637 d g β u :=
  ⟨⟨_, h, fun l => w141987 d l⟩, w964890.w990904 h, fun σ hσ => fix σ (w716440.1 hσ)⟩

theorem w584328 {x : w583508 W (j + 1)} {m : ℝ} (hx : w759782 x m) (hg : w666990.w231743 g d)
    (hβ : β.support ⊆ Finset.range d) (hu : v086637 d g β u) :
    w530770 (V w509575 x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, w593586, w012328⟩, w160753, w800729⟩ := w930299.1 hu
  have hq := v847862 p j
  have : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := w630247 hq (Finset.range d)
  set T := v821188 W w431635 g β with w954161
  set w832602 := w188164.V w509575 x 1 (Finset.range d)
  set w128263 := w188164.V w431635 x 1 (Finset.range d)
  set w801853 := w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d))
  have w339905 : w903466.box w801853 (w457746 W (w490805 (p ^ (j + 1)) w509575 d)) = 0 := w616543 _
  have hdisj : Disjoint (w490805 (p ^ (j + 1)) w509575 d) (w490805 (p ^ (j + 1)) w431635 d) := w277092 d d
  have h1 : w666990.w231743 (1 : w234091 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have w601425 : w964890 (w490805 (p ^ (j + 1)) w509575 d) w832602 := w840221 hx.w228972.eqv h1
  have w613849 : w964890 (w490805 (p ^ (j + 1)) w431635 d) w128263 := w840221 hx.w228972.eqv h1
  have hT : w964890 (w490805 (p ^ (j + 1)) w431635 d) T := w354059 hg hβ
  have w794179 := w160753.box w339905 (w570719 hT hdisj)
  have s1 : w903466.w530770 w832602 u ≤ w903466.w530770 w832602 (w903466.box u T) := by
    have := w903466.w828581 w832602 u T
    linarith [w450247 hdisj (w458071 hx.w228972) w601425 hT]
  have s2 : w903466.w530770 w832602 (w903466.box u T) = w903466.w530770 (σ • w832602) (w903466.box u T) := by
    rw [← w446982 σ w832602 (w903466.box u T), w800729 σ hσ]
  have w624511 : w903466.w530770 (w903466.box u T) (σ • w832602) + w903466.w530770 (w903466.box u T) w801853 ≤
      w903466.w530770 (w903466.box u T) (w903466.box w128263 w801853) := by
    rw [← w767033 hx hσ]; exact w903466.w828581 _ _ _
  have w886459 : w903466.w530770 (w903466.box u T) (w903466.box w128263 w801853) =
      w903466.w530770 (w903466.box u T) w128263 + w903466.w530770 (w903466.box u T) w801853 :=
    w903466.w478944.w828581 w339905 (w570719 w613849 hdisj) w794179
  have w870251 : w128263 = w188164.V w431635 x g (Finset.range d) := w556411 hx hg
  have w046396 : w903466.box T (v821188 W w431635 g (-β)) = 0 := by
    rw [w954161, ← w137293, add_neg_cancel, w206218]
  have w006126 : ∀ z ∈ w188164.w441683 W w431635 g, w903466.w478944 T (v821188 W w431635 g (-β)) z := fun z hz => by
    unfold w903466.w478944
    rw [(w588119 w431635 g β).w360990 z hz, (w588119 w431635 g (-β)).w360990 z hz]
    simp [Finsupp.sum, Finsupp.support_neg, Finset.sum_neg_distrib]
  have w407511 : w903466.w530770 w128263 (w903466.box u T) = w903466.w530770 w128263 u + w903466.w530770 w128263 T :=
    w903466.w478944.w828581 w046396 (w006126 u (w026069 w593586 w012328 g)) (w006126 w128263 (w870251 ▸ w970308 hx.w228972.eqv))
  have w215507 : w903466.w530770 w128263 u = 0 := w450247 (w689074 w012328 d).symm (w458071 hx.w228972) w613849 w593586
  have w550863 : w903466.w530770 w128263 T = (β.sum fun _ b => b) * m := by rw [w870251]; exact w121152 hx hβ
  rw [w903466.w044525 (w903466.box u T) w128263] at w886459
  rw [w903466.w044525 (w903466.box u T) (σ • w832602)] at w624511
  linarith

theorem w898473 (hu : v086637 d g β u) (hu' : v086637 d g β' u') : v086637 d g (β + β') (u ⊞₂ u') := by
  have w450018 := w802760 hu.1 g
  have w639350 := w802760 hu'.1 g
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := w930299.1 hu
  obtain ⟨⟨I', hI', w494166⟩, hp', hs'⟩ := w930299.1 hu'
  refine w930299.2 ⟨⟨I ∪ I', (w070183 _).1.box _ (hI.mono Finset.subset_union_left) _
    (hI'.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (hO l) (w494166 l)⟩,
    hp.box (w616543 _) hp', fun σ hσ => ?_⟩
  rw [w137293, ← w302273.w703333 w367691 (w588119 w431635 g β) (w588119 w431635 g β') w450018 w639350,
    w497732, hs σ hσ, hs' σ hσ]

theorem w402810 (hu : v086637 d g β u) (c : ℝ≥0) : v086637 d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := w930299.1 hu
  refine w930299.2 ⟨⟨I, fun σ I' hσ hd => by rw [smul_comm, hI σ I' hσ hd], hO⟩, hp.smul c,
      fun σ hσ => ?_⟩
  rw [w387669, ← w658576, smul_comm, hs σ hσ]

private theorem w895261 (N : ℕ) :
    (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ (fun _ => 1 / (N + 1 : ℝ)) i) ∧
    ∑ i ∈ Finset.range (N + 1), (fun _ => 1 / (N + 1 : ℝ)) i = 1 :=
  ⟨fun _ _ => by positivity, by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp⟩

omit [W.IsDense] in
private theorem w869470 {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : w199037 u N = w199037 v N :=
  dist_le_zero.1 <|
    (v767560.w822073 _ _ u (w895261 N).1 (w895261 N).2 v).trans_eq <|
    Finset.sum_eq_zero fun i hi => by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self, mul_zero]

theorem w482731 {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, w232149 p j (z i))
    (hz : ∀ i ≤ N, v086637 d g β (z i)) :
    v086637 d g β (w199037 z N) := by
  obtain ⟨I, hI, hO⟩ := w314045 (s := Finset.range (N + 1)) fun i _ => off i
  obtain ⟨h0, h1⟩ := w895261 N
  refine w930299.2 ⟨⟨I, w273300 _ _ _ h0 h1 ((w070183 I).1.w014900 (w070183 I).2) hI, hO⟩,
    w273300 _ _ _ h0 h1 (w076971 (w616543 (W := W) _)) fun i hi =>
      (w930299.1 (hz i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).2.1, fun σ hσ => ?_⟩
  rw [(w588119 w431635 g β).w455863 (fun i => w802760 (off i) g),
    w438877 (f := (σ • ·)) (K := {y | w903466.w478944 0 0 y}) (w076971 (w360789 0))
      (fun x _ y _ => dist_smul σ x y) (fun _ => by simp [w903466.w478944]) N]
  exact w869470 fun i hi => (w930299.1 (hz i hi)).2.2 σ hσ

theorem w408716 {τ : Type} (ι : ℕ ↪ ℕ) (g : w234091 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    w302273 (w441683 W ι g) (v821188 W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * w530770 z ((w636091 ι g l).top W) :=
  (w588119 ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem w223842 {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, v086637 d g (β v) (z v)) (s) : v086637 d g (∑ v ∈ C, β v) (v812354 p C z s) := by
  obtain ⟨I, hI, hO⟩ := w314045 fun v w573381 => (hz v w573381).1
  have w499190 := w438006 (s := s) w367691 (fun v w573381 => w802760 (hz v w573381).1 g)
    (fun v => w588119 w431635 g (β v)) (w408716 w431635 g C β)
  refine w930299.2 ⟨⟨I, fun σ I' hσ hd => ?_, hO⟩,
    (w476190 (w616543 _) fun v w573381 => (w930299.1 (hz v w573381)).2.1).1, fun σ hσ => ?_⟩
  · rw [w862898]; exact w996528 fun v w573381 => hI v w573381 σ I' hσ hd
  · rw [← w499190, w862898]
    exact w996528 fun v w573381 => (w930299.1 (hz v w573381)).2.2 σ hσ

theorem w750186 (h : w636820 p j u) : v086637 d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine w930299.2 ⟨⟨I, hI, fun l => hO _⟩, w570719 hI (w689074 (fun l => hO _) d).symm,
      fun σ hσ => ?_⟩
  rw [w206218, w360789]
  refine hI σ _ hσ.1 (Finset.disjoint_left.2 fun n hn hb => ?_)
  obtain ⟨l, -, e | e⟩ := w986675.1 hb <;> exact hO _ (e ▸ hn)

private theorem w840780 (g : w234091 p j) (i : ℕ) : w369767 (v908891 (w676138 w509575 g i) (w676138 w431635 g i)) := by
  have w105579 := v847862 p j
  obtain ⟨d, hg, hi⟩ := ((w666990.w902114 g).and (eventually_gt_atTop i)).exists
  have hs : (v099498 g i).support ⊆ Finset.range d := hg.2 i hi
  let e : Fin 2 ↪ ℕ := ⟨![w509575 i, w431635 i], fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (w970262 i i) | exact absurd hab.symm (w970262 i i)⟩
  have U : w369767 (v908891 (v724479 (p ^ (j + 1)) (w509575 i)) (v724479 (p ^ (j + 1)) (w431635 i))) :=
    w644385 (E := fun α => v724479 (p ^ (j + 1)) (e α)) (w750216 w105579 e)
      (a := 0) (b := 1) (by decide)
  have key : v908891 (w676138 w509575 g i) (w676138 w431635 g i) = w205776 (w687699 (p ^ (j + 1)) w509575 g * w687699 (p ^ (j + 1)) w431635 g)
      (v908891 (v724479 (p ^ (j + 1)) (w509575 i)) (v724479 (p ^ (j + 1)) (w431635 i))) := by
    rw [w514767]
    show v908891 _ _ = v908891 (w205776 _ (w205776 _ (v724479 (p ^ (j + 1)) (w509575 i))))
        (w205776 _ (w205776 _ (v724479 (p ^ (j + 1)) (w431635 i))))
    rw [w346387 (w480470 w431635 w105579 hg) (w096231 _ d i), w286819
        w105579, w286819 w105579,
      Renaming.w238273 (w480470 w509575 w105579 hg) (w277092 d d) (w968086 w431635 hs)]
  rw [key]
  exact w369767.w205776 U _

theorem w375026 (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) {x : w583508 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • w851296 W E) : v086637 d g (Finsupp.single i ϱ) (x (w676138 w509575 g i)) := by
  have hs : (v099498 g i).support ⊆ Finset.range d := hg.2 i hi
  have w977210 := w081300 w509575 g i
  refine w279372 (v050344.w658189 (fun σ hσ => by rw [hx σ _ w977210, hσ]) (w968086 w509575 hs))
      fun σ hσ => ?_
  rw [w847889, w497732, hx σ _ w977210, smul_comm, w700113 σ (w081300 w431635 g i).1,
      w085080.w156784 hσ hs,
    w085080.w997334 hσ hs]
  exact hle _ _ (w840780 g i)

private theorem w195442 {g : w234091 p j} {d : ℕ} (hg : w666990.w231743 g d) (γ : ℕ → ℝ≥0)
    (s : Finset ℕ)
    (hs : s ⊆ Finset.range d) :
    v086637 d g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))
        (v821188 W w509575 g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, w206218]
    exact w750186 ⟨∅, fun σ _ _ _ => w834850 σ, fun _ => Finset.notMem_empty _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, w137293]
    refine w898473 ?_ (ih ((Finset.subset_insert a s).trans hs))
    have one := w375026 hg (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))) (x := w851296 W)
      (w401404 (W := W)) (ϱ := 1) (by simpa only [one_smul] using w291415 (W := W))
    have := w402810 one (γ a)
    rw [w847889]
    simpa only [Finsupp.smul_single, NNReal.coe_one, smul_eq_mul, mul_one] using this

private theorem w211061 {g : w234091 p j} {d : ℕ} (hg : w666990.w231743 g d) :
    v086637 d g (∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ))
        (w457746 W (w490805 (p ^ (j + 1)) w509575 d)) := by
  have hl : w964890 (w490805 (p ^ (j + 1)) w509575 d) (w457746 W (w490805 (p ^ (j + 1)) w509575 d)) := by
    simpa [w036615.w662836, w036615.v114596, w036615.v480196] using
        (w036615.w208856 (W := W) (w036615.v114596 (w490805 (p ^ (j + 1)) w509575 d))).2
  refine w279372 hl fun σ hσ => ?_
  rw [(w764119 hg).2, ← w839758 (w277092 d d)]
  exact (w665064 (W := W) (I := w490805 (p ^ (j + 1)) w509575 d ∪ w490805 (p ^ (j + 1)) w431635 d) hσ.1).2

theorem w336529 (hg : w666990.w231743 g d) (hβ : β.support ⊆ Finset.range d) : v086637 d g β
    (v821188 W w509575 g β) := by
  classical
  set c : ℝ := ∑ l ∈ Finset.range d, |β l| with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      ((c.toNNReal : ℝ≥0) : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ) := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hl : l < d
    · have : |β l| ≤ c := Finset.single_le_sum (f := fun l => |β l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hl)
      rw [ite_eq_left hl, ite_eq_left hl, Real.coe_toNNReal _ (by linarith [neg_abs_le (β l)]),
          Real.coe_toNNReal _ c0]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm => hl (Finset.mem_range.1 (hβ hm))
  rw [split, w137293, w387669, (w764119 hg).2]
  exact w898473 (w195442 hg _ _ subset_rfl) (w402810 (w211061 hg) _)

end w357961.w534253.w357961.w080701.w188164
