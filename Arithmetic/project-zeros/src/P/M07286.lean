module

public import P.M34857

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w920300.w502244.w894803.w434618

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

section w142571
variable {w : w883580.w178017} {Γ Δ Δ' : Type} [Fintype Γ]

theorem w509691 {β : w131897 → Δ} (hβ : Loc β) {Z : w131897 → Δ'} (h : Indep β Z) {y y' : w.A.M.F}
    (hy : v050344 Z y) (hy' : v050344 Z y') :
    w851296 w.A.tow058570 β ⊞₂ (y ⊞₂ y') = (w851296 w.A.tow058570 β ⊞₂ y) ⊞₂ y' :=
  (w408906 h (w386961 hβ) (w866599 hβ) hy hy').2

theorem w651924 {ι : Type} (P : ι → w889322 w Γ) {B B' : w131897 → Γ} :
    ∀ l : List ι, (∀ j ∈ l, (P j).Y B = (P j).Y B') →
      ((l.map P).foldr add v665726).Y B = ((l.map P).foldr add v665726).Y B'
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    show (P j).Y B ⊞₂ _ = (P j).Y B' ⊞₂ _
    rw [h j List.mem_cons_self, w651924 P l fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem w765402 {ι : Type} {β : w131897 → Δ} (hβ : Loc β) (P : ι → w889322 w Γ) {B B' : w131897 → Γ}
    (hB : w369767 B) (hB' : w369767 B') (w117570 : Indep β B) (w055530 : Indep β B') (i₀ : ι)
    (hP : ∀ i, i ≠ i₀ → (P i).Y B = (P i).Y B') :
    ∀ l : List ι, l.Nodup →
      dist (w851296 w.A.tow058570 β ⊞₂ ((l.map P).foldr add v665726).Y B)
          (w851296 w.A.tow058570 β ⊞₂ ((l.map P).foldr add v665726).Y B') ≤
        dist (w851296 w.A.tow058570 β ⊞₂ (P i₀).Y B) (w851296 w.A.tow058570 β ⊞₂ (P i₀).Y B')
  | [], _ => by
    show dist (w851296 w.A.tow058570 β ⊞₂ (0 : w.A.M.F)) (w851296 w.A.tow058570 β ⊞₂ (0 : w.A.M.F)) ≤ _
    rw [dist_self]
    exact dist_nonneg
  | i :: l, hl => by
    obtain ⟨w425870, hnd⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    set R : w889322 w Γ := (l.map P).foldr add v665726 with w528665
    show dist (w851296 w.A.tow058570 β ⊞₂ ((P i).Y B ⊞₂ R.Y B))
      (w851296 w.A.tow058570 β ⊞₂ ((P i).Y B' ⊞₂ R.Y B')) ≤ _
    by_cases hi : i = i₀
    · subst hi
      have hR : R.Y B = R.Y B' :=
        w651924 P l fun j hj => hP j fun hji => w425870 (hji ▸ hj)
      rw [w509691 hβ w117570 ((P i).fix B hB) (R.fix B hB),
        w509691 hβ w055530 ((P i).fix B' hB') (R.fix B' hB'), hR]
      refine le_trans (w933315 _ _ _ _) ?_
      simp
    · rw [w661912 ((P i).Y B), w661912 ((P i).Y B'),
        w509691 hβ w117570 (R.fix B hB) ((P i).fix B hB),
        w509691 hβ w055530 (R.fix B' hB') ((P i).fix B' hB'), hP i hi]
      refine le_trans (w933315 _ _ _ _) ?_
      simpa using w765402 hβ P hB hB' w117570 w055530 i₀ hP l hnd

end w142571

section Frame
variable {w : w883580.w178017} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  [Fintype w776805] {e : w561867 Pl w776805 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)]

theorem w375314 (w468052 : e.w077896 a Q) (J' : ∀ α, w889322 w (ZMod (e.w342685 a Q α)))
    (w757713 : ∀ π, w889322 w (ZMod (Q (e.lo π)))) {Δ : Type} {β : w131897 → Δ} (hβ : Loc β) {B B' : w131897 → Box (e.w342685 a Q)}
    (hB : w369767 B) (hB' : w369767 B') (w117570 : Indep β B) (w055530 : Indep β B') (π₀ : Pl) (k : Δ → ℤ)
    (hk : ∀ d, (a : ℤ) ∣ k d)
    (w446106 : B' = fun o => w137891 e 0 (fun π => if π = π₀ then k (β o) else 0) (B o)) :
    dist ((w655110 e w468052 J' w757713).Y B ⊞₂ w851296 w.A.tow058570 β)
        ((w655110 e w468052 J' w757713).Y B' ⊞₂ w851296 w.A.tow058570 β) ≤
      dist ((J' (e.up π₀)).Y (v156606 (fun o => B o (e.up π₀)) (k ∘ β)) ⊞₂ w851296 w.A.tow058570 β)
        ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ w851296 w.A.tow058570 β) := by
  set F := w851296 w.A.tow058570 β with w995398
  set P : Pl → w889322 w (Box (e.w342685 a Q)) := fun π => add (v663963 (proj (e.up π)) (w370506 _) (J' (e.up π)))
    (v663963 (w208934 e a π) (w550591 e w468052 π) (w757713 π)) with w513159
  set I : w776805 → w889322 w (Box (e.w342685 a Q)) := fun i =>
    v663963 (proj (e (Sum.inr i))) (w370506 _) (J' (e (Sum.inr i))) with hId
  have w617340 : w655110 e w468052 J' w757713 = add (w974497 P) (w974497 I) := rfl
  have hc : ∀ o π, (a : ℤ) ∣ (if π = π₀ then k (β o) else 0) := by
    intro o π; split_ifs
    · exact hk _
    · exact dvd_zero _
  have w800715 : ∀ π, (fun o => w208934 e a π (B' o)) = fun o => w208934 e a π (B o) := by
    intro π; funext o
    simp only [w446106, w208934]
    rw [w944671 e _ (hc o)]
  have w974735 : ∀ π, π ≠ π₀ → (fun o => B' o (e.up π)) = fun o => B o (e.up π) := by
    intro π hπ; funext o
    simp only [w446106]
    rw [w121026]
    simp [hπ]
  have w847125 : ∀ i, (fun o => B' o (e (Sum.inr i))) = fun o => B o (e (Sum.inr i)) := by
    intro i; funext o
    simp only [w446106]
    rw [w880271]
  have hP : ∀ π, π ≠ π₀ → (P π).Y B = (P π).Y B' := by
    intro π hπ
    show (J' (e.up π)).Y (fun o => B o (e.up π)) ⊞₂ (w757713 π).Y (fun o => w208934 e a π (B o)) =
      (J' (e.up π)).Y (fun o => B' o (e.up π)) ⊞₂ (w757713 π).Y (fun o => w208934 e a π (B' o))
    rw [w974735 π hπ, w800715 π]
  have hI : (w974497 I).Y B = (w974497 I).Y B' :=
    w651924 I _ fun i _ => by
      show (J' (e (Sum.inr i))).Y (fun o => B o (e (Sum.inr i))) =
        (J' (e (Sum.inr i))).Y (fun o => B' o (e (Sum.inr i)))
      rw [w847125 i]
  rw [w661912 _ F, w661912 _ F, w617340]
  show dist (F ⊞₂ ((w974497 P).Y B ⊞₂ (w974497 I).Y B)) (F ⊞₂ ((w974497 P).Y B' ⊞₂ (w974497 I).Y B')) ≤ _
  rw [w509691 hβ w117570 ((w974497 P).fix B hB) ((w974497 I).fix B hB),
    w509691 hβ w055530 ((w974497 P).fix B' hB') ((w974497 I).fix B' hB'), hI]
  refine le_trans (w933315 _ _ _ _) ?_
  rw [dist_self, add_zero]
  refine le_trans (w765402 hβ P hB hB' w117570 w055530 π₀ hP _ (Finset.nodup_toList _)) ?_
  set U := v663963 (proj (e.up π₀)) (w370506 _) (J' (e.up π₀)) with w563258
  set V := v663963 (w208934 e a π₀) (w550591 e w468052 π₀) (w757713 π₀) with w165578
  have hV : V.Y B = V.Y B' := by
    show (w757713 π₀).Y (fun o => w208934 e a π₀ (B o)) = (w757713 π₀).Y (fun o => w208934 e a π₀ (B' o))
    rw [w800715 π₀]
  show dist (F ⊞₂ (U.Y B ⊞₂ V.Y B)) (F ⊞₂ (U.Y B' ⊞₂ V.Y B')) ≤ _
  rw [w509691 hβ w117570 (U.fix B hB) (V.fix B hB), w509691 hβ w055530 (U.fix B' hB') (V.fix B' hB'),
    hV]
  refine le_trans (w933315 _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, w661912 F, w661912 F]
  have w800729 : (fun o => B' o (e.up π₀)) = v156606 (fun o => B o (e.up π₀)) (k ∘ β) := by
    funext o
    simp only [w446106, v156606, Function.comp]
    rw [w121026]
    simp
  show dist ((J' (e.up π₀)).Y (fun o => B' o (e.up π₀)) ⊞₂ F) ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ F) ≤ _
  rw [w800729]

end Frame

end w920300.w502244.w894803
