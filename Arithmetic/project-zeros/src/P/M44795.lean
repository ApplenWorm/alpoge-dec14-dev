module

public import P.M80661

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

variable {Γ Δ : Type}

theorem w515402 [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') :
    ∃ g : w328301, w205776 g E = E' :=
  conj' h.1 h'.1 fun c => by rw [h.2, h'.2]

theorem w586157 [Fintype Γ] {E E' : w131897 → Γ} {Z : w131897 → Δ} (h : w369767 E) (h' : w369767 E')
    (i : Indep E Z) (i' : Indep E' Z) : ∃ g : w328301, w205776 g E = E' ∧ w205776 g Z = Z :=
  w063112.w058781 (i.1.v908891 i.2.1) (i'.1.v908891 i'.2.1) fun c => by
    simp only [Prod.ext_iff]; rw [i.2.2, i'.2.2, h.2, h'.2]

theorem w948667 {g : w328301} {Z : w131897 → Γ} {E : w131897 → Δ} (h : w704569 E Z) (hg : w205776 g Z = Z) :
    w205776 g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  w063112.w866709 I

theorem w890656 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset v642603) :
    ∃ (E : w131897 → Γ) (J : Finset v642603), Disjoint I J ∧ w369767 E ∧ DependsOn E (J : Set v642603) :=
  let ⟨E, J, hd, hE, w513829⟩ := w945056 Γ I
  ⟨E, J, hd, hE, w063112.w963161 w513829⟩

theorem v654149 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (hi : Indep E Z) :
    ∃ (w847231 : ℕ → w131897 → Γ) (g : ℕ → w328301), w847231 0 = E ∧ w353212 Z w847231 g := by
  obtain ⟨A, hA⟩ := hi.2.1
  obtain ⟨B, hB⟩ := hi.1
  have : Nonempty Γ := ⟨E (Classical.arbitrary _)⟩
  choose F J hd hF w513829 using w890656 Γ
  let U : ℕ → Finset v642603 := fun n => Nat.rec (A ∪ B) (fun _ S => S ∪ J S) n
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let w847231 : ℕ → w131897 → Γ := fun i => Nat.casesOn i E fun k => F (U k)
  have hu : ∀ i, w369767 (w847231 i) := fun i => by cases i; exacts [hE, hF _]
  have ind : ∀ i, Indep (w847231 i) (v908891 Z fun ω (l : Fin i) => w847231 l ω) := fun i => by
    cases i with
    | zero => exact hi.mono (fun _ _ e => e) fun _ _ e => Prod.ext e (funext fun l => l.elim0)
    | succ k =>
      have hU : A ∪ B ⊆ U k := mono (Nat.zero_le k)
      refine w188743 (w513829 (U k)) (fun x y hxy => Prod.ext ?_ (funext fun l => ?_))
        (hd _).symm
      · exact hA fun n hn => hxy n (hU (Finset.mem_union_left _ hn))
      · obtain ⟨_ | m, hm⟩ := l
        · exact hB fun n hn => hxy n (hU (Finset.mem_union_right _ hn))
        · exact w513829 (U m) fun n hn =>
            hxy n (mono (show m + 1 ≤ k by omega) (Finset.mem_union_right _ hn))
  choose g hg using fun i =>
    w586157 hE (hu i) hi ((ind i).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e)
  exact ⟨w847231, g, rfl, fun i => (hg i).2, fun i => (hg i).1, ind⟩

private theorem w573425 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] {E : w131897 → Γ} {X : w131897 → Δ}
    (f : Δ → Γ) (h : w369767 (v908891 E X)) : w369767 fun ω => E ω + f (X ω) :=
  w063112.w812984 (E' := X) (w063112.w523873 h
    { toFun := fun p => (p.1 + f p.2, p.2), invFun := fun p => (p.1 - f p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp })

variable {K : Type} [Field K] {W : w058570 K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem w208704 {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : w131897 → Γ}
    (h : w369767 (v908891 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : w838105 δ x y := by
  intro F F' hF
  obtain ⟨g, e1, e2⟩ := w063112.w058781 h.1 hF.1 fun c => by rw [h.2, hF.2]
  have w410163 : w205776 g (fun ω => E ω + E' ω) = fun ω => F ω + F' ω := by rw [← e1, ← e2]; rfl
  rw [← w410163, ← e1, ← e2, ← hx g (fun ω => E ω + E' ω) (w573425 id h),
    ← hx g _ (w063112.w812984 h), ← hy g _ (w063112.w949131 h), ← w497732,
    ← w497732, _root_.dist_smul]
  exact hd

theorem w400172 [Fintype Δ] {x : (w131897 → Γ) → W.M.F} {y : (w131897 → Δ) → W.M.F} (hx : Eqv x)
    (hy : Eqv y) {f : Δ → Γ} {E : w131897 → Γ} {X : w131897 → Δ} (h : w369767 (v908891 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : w131897 → Δ)
    (hX' : w369767 X') : w074979 δ x X' f (y X') := by
  intro F hF hi
  have hp : w369767 (v908891 F X') := ⟨hF.1.v908891 hi.2.1, fun c => by
    simp only [Prod.ext_iff]
    rw [hi.2.2, hF.2, hX'.2, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]⟩
  obtain ⟨g, e1, e2⟩ := w063112.w058781 h.1 hp.1 fun c => by rw [h.2, hp.2]
  have w410163 : w205776 g (fun ω => E ω + f (X ω)) = fun ω => F ω + f (X' ω) := by rw [← e1, ← e2]; rfl
  rw [← w410163, ← e1, ← e2, ← hx g _ (w573425 f h), ← hx g _ (w063112.w812984 h),
    ← hy g _ (w063112.w949131 h), ← w497732, ← w497732, _root_.dist_smul]
  exact hd

theorem w555288 {g : w328301} {Z : w131897 → Δ} (h : w704569 Z (w205776 g Z)) (h' : w704569 (w205776 g Z) Z)
    (v : W.M.F) : dist (g • w831599 Z v) (w831599 Z v) ≤ dist (g • v) v := by
  rw [w622988, w542026 h' h]
  simpa [w831599] using (v767560.w576907 ((w140289 Z).1.w014900 (w140289 Z).2)).dist_le_mul (g • v) v

theorem w348128 (Z : w131897 → Δ) (v : W.M.F) : v050344 Z (w831599 Z v) :=
  v767560.w441289 ((w140289 Z).1.w014900 (w140289 Z).2) v

theorem w606451 {Z : w131897 → Δ} {v : W.M.F} (h : v050344 Z v) : w831599 Z v = v :=
  v767560.w999090 ((w140289 Z).1.w014900 (w140289 Z).2) h

theorem w005887 {Z : w131897 → Δ} {x y : W.M.F} (hx : v050344 Z x) (hy : v050344 Z y) : v050344 Z (x ⊞₂ y) :=
  fun g hg => by rw [w497732, hx g hg, hy g hg]

theorem w979112 {Z : w131897 → Δ} {x : W.M.F} (hx : v050344 Z x) (c : ℝ≥0) : v050344 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end w357961.w080701.w565168
