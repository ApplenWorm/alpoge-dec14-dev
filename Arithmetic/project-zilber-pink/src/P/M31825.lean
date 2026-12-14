module
public import P.M71341
public import P.M26108
public import P.M86157
public import P.M19620

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {σ : Type}


theorem w045039 {Γ : Type} (Z : w131897 → Γ) (u : σ → h.W.M.F) (l : List σ) (hu : ∀ j ∈ l, v050344 Z (u j)) :
    v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (w140289 Z).1.zero
  | cons j l ih =>
    exact (w140289 Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem w811067 (u : σ → h.W.M.F) (hu : ∀ j, w521195 (u j)) (l : List σ) :
    w521195 ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact fun _ _ => by simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.w038301.2.1 _ _ (hu j) ih

theorem w956808 {I K : Finset v642603} {x : h.W.M.F} (hx : v050344 (w886509 I) x) (hIK : I ⊆ K) : v050344 (w886509 K) x :=
  hx.mono (w046331.w945478 ((w046331.w866709 I).mono (by exact_mod_cast hIK)))

variable [DecidableEq σ]

theorem w918725 (hI : w595660 h) (p : v921748 L) {y : h.W.M.F} (hy : y.v463997 = 0) (u : σ → h.W.M.F)
    (I : σ → Finset v642603) (hu : ∀ j, w950391 h (u j)) (huf : ∀ j, v050344 (w886509 (I j)) (u j))
    (hu0 : ∀ j, w521195 (u j)) (S : Set σ) (w003997 : ∀ j ∈ S, w530770 y (u j) = 0) :
    ∀ (l : List σ) (K : Finset v642603) (x : h.W.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → v050344 (w886509 K) x → w521195 x →
      (h.v485645 p).b y ((h.v485645 p).v885041 x) ≤ (h.v485645 p).b y ((h.v485645 p).v885041 (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  haveI := h.toExt.w175832
  induction l with
  | nil => intro K x _ _ _ _ _; simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr
      ⟨hK j (by simp), (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hK k (by simp [List.mem_toFinset.mp hk])⟩
    have w457843 : v050344 (w886509 (I j ∪ l.toFinset.biUnion I)) (u j) := w956808 (huf j) Finset.subset_union_left
    have w630093 : v050344 (w886509 (I j ∪ l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      w045039 _ u l fun k hk => w956808 (huf k)
        ((Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans Finset.subset_union_right)
    have w812489 := (w408906 (w883580.w627114 hKM) hx0 hx w457843 w630093).2
    rw [w812489]
    obtain ⟨a, w350689, w158765⟩ := hu j
    have w706711 : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := w849867 hI p (w883580.w627114 w706711) w350689 (by rw [w158765]; exact huf j) hx hx0.v463997 hy
    rw [w158765, w003997 j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((w140289 _).1.box _ (w956808 hx Finset.subset_union_left) _
        (w956808 (huf j) Finset.subset_union_right)) (h.w038301.2.1 _ _ hx0 (hu0 j)))

theorem w774047 (hI : w595660 h) (p : v921748 L) {y : h.W.M.F} (hy : y.v463997 = 0) (u : σ → h.W.M.F)
    (I : σ → Finset v642603) (hu : ∀ j, w950391 h (u j)) (huf : ∀ j, v050344 (w886509 (I j)) (u j))
    (hu0 : ∀ j, w521195 (u j)) (i : σ) (w003997 : ∀ j, j ≠ i → w530770 y (u j) = 0) (J : Finset v642603) (ρ : h.W.M.F)
    (hρ : v050344 (w886509 J) ρ) (w401770 : w521195 ρ) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (h.v485645 p).b y ((h.v485645 p).v885041 (u i ⊞₂ ρ)) ≤
        (h.v485645 p).b y ((h.v485645 p).v885041 ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  haveI := h.toExt.w175832
  induction l with
  | nil => intro hi; simp at hi
  | cons j l ih =>
    intro hi hnd w513829 hp
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    have w055339 : Disjoint J (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => w513829 k (by simp [List.mem_toFinset.mp hk])
    have hjl : Disjoint (I j) (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have w960050 : Disjoint J (I j) := w513829 j (by simp)
    have w948087 : v050344 (w886509 (l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      w045039 _ u l fun k hk => w956808 (huf k) (Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk))
    have hF0 := w811067 u hu0 l
    by_cases hji : j = i
    · subst hji
      have hM : Disjoint J (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr ⟨w960050, w055339⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := w661912 _ _
          _ = (ρ ⊞₂ u j) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 :=
            (w408906 (w883580.w627114 hM) w401770 hρ (w956808 (huf j) Finset.subset_union_left)
              (w956808 w948087 Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [w661912 ρ (u j)]
      rw [he]
      exact w918725 hI p hy u I hu huf hu0 {k | k ≠ j} (fun k hk => w003997 k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, w513829 k (by simp [hk])⟩) hp.2
        ((w140289 _).1.box _ (w956808 (huf j) Finset.subset_union_left) _
          (w956808 hρ Finset.subset_union_right)) (h.w038301.2.1 _ _ (hu0 j) w401770)
    · have w425870 : i ∈ l := by
        rcases List.mem_cons.mp hi with h' | h'
        · exact absurd h'.symm hji
        · exact h'
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨w055339, w960050⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [w661912 _ ρ, w661912 (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (w408906 (w883580.w627114 hM) w401770 hρ (w956808 w948087 Finset.subset_union_left)
              (w956808 (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [w661912 ρ]
      rw [he]
      obtain ⟨a, w350689, w158765⟩ := hu j
      have w706711 : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, w960050.symm⟩
      have hoff := w849867 hI p (w883580.w627114 w706711) w350689 (by rw [w158765]; exact huf j)
        ((w140289 _).1.box _ (w956808 w948087 Finset.subset_union_left) _ (w956808 hρ Finset.subset_union_right))
        (h.w038301.2.1 _ _ hF0 w401770).v463997 hy
      rw [w158765, w003997 j hji, add_zero] at hoff
      exact (ih w425870 hnd.2 (fun k hk => w513829 k (by simp [hk])) hp.2).trans hoff

end w883580.Field.v690086
