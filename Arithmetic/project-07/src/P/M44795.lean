module

public import P.M80661

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

variable {Γ Δ : Type}

theorem w515402 [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') : ∃ g : w328301, w205776 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem w586157 [Fintype Γ] {E E' : w131897 → Γ} {Z : w131897 → Δ} (h : w369767 E) (h' : w369767 E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : w328301, w205776 g E = E' ∧ w205776 g Z = Z := by
  have law : w294322 (v908891 E Z) (v908891 E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.v908891 i.2.1) (h'.1.v908891 i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem w948667 {g : w328301} {Z : w131897 → Γ} {E : w131897 → Δ} (h : w704569 E Z) (hg : w205776 g Z = Z) : w205776 g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  fun _ _ h => funext fun n => h n n.2

theorem w890656 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset v642603) :
    ∃ (E : w131897 → Γ) (J : Finset v642603), Disjoint I J ∧ w369767 E ∧ DependsOn E (J : Set v642603) := by
  obtain ⟨E, J, hd, hE, hB⟩ := w945056 Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (w886509 J) := hB.trans (w651897 1 (w886509 J)).symm
  have : Setoid.ker E ω ω' := ker ▸ w866709 J h
  exact this

theorem v654149 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (hi : Indep E Z) :
    ∃ (w847231 : ℕ → w131897 → Γ) (g : ℕ → w328301), w847231 0 = E ∧ w353212 Z w847231 g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.v908891 hi.2.1
  obtain ⟨f, hf, w821279⟩ := exists_seq_of_forall_finset_exists
    (fun x : (w131897 → Γ) × Finset v642603 => w369767 x.1 ∧ DependsOn x.1 (x.2 : Set v642603) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, w745764, dep⟩ := w890656 Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨w745764, dep, hd.1⟩, hd.2⟩
  let w847231 : ℕ → w131897 → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have w405995 : ∀ l, w369767 (w847231 l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (w847231 i) (v908891 Z fun ω (l : Fin i) => w847231 l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine w188743 (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (w821279 l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => w586157 hE (w405995 l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨w847231, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : w058570 K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem w208704 {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : w131897 → Γ} (h : w369767 (v908891 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : w838105 δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := w515402 h hF
  obtain rfl : w205776 g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : w205776 g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, w745764, hi⟩ := w250976.1 h
  have sum : w369767 fun ω => E ω + E' ω := (hi.w381272 hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, w497732, w497732, hx g _ sum, hx g _ hE, hy g _ w745764] at hd
  exact hd

theorem w400172 [Fintype Δ] {x : (w131897 → Γ) → W.M.F} {y : (w131897 → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : w131897 → Γ} {X : w131897 → Δ} (h : w369767 (v908891 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : w131897 → Δ) (hX' : w369767 X') :
    w074979 δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := w515402 h (w250976.2 ⟨hF, hX', hi'⟩)
  obtain rfl : w205776 g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : w205776 g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := w250976.1 h
  have sum : w369767 fun ω => E ω + f (X ω) := (hi.w381272 hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, w497732, w497732, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem w555288 {g : w328301} {Z : w131897 → Δ} (h : w704569 Z (w205776 g Z)) (h' : w704569 (w205776 g Z) Z) (v : W.M.F) :
    dist (g • w831599 Z v) (w831599 Z v) ≤ dist (g • v) v := by
  rw [w622988, ← w542026 h h']
  simpa [w831599] using (v767560.w576907 ((w140289 Z).1.w014900 (w140289 Z).2)).dist_le_mul (g • v) v

theorem w348128 (Z : w131897 → Δ) (v : W.M.F) : v050344 Z (w831599 Z v) := (w304560 (w140289 Z).1 (w140289 Z).2 v).1

theorem w606451 {Z : w131897 → Δ} {v : W.M.F} (h : v050344 Z v) : w831599 Z v = v :=
  v767560.w999090 ((w140289 Z).1.w014900 (w140289 Z).2) h

theorem w005887 {Z : w131897 → Δ} {x y : W.M.F} (hx : v050344 Z x) (hy : v050344 Z y) : v050344 Z (x ⊞₂ y) :=
  (w140289 Z).1.box x hx y hy

theorem w979112 {Z : w131897 → Δ} {x : W.M.F} (hx : v050344 Z x) (c : ℝ≥0) : v050344 Z (c • x) := (w140289 Z).1.smul c x hx

end w357961.w080701.w565168
