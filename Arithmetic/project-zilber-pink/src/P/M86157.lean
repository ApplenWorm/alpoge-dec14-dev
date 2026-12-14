module

public import P.M08508
public import P.M26108

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

variable {A : v746865} {σ : Type}

theorem w045039 {Γ : Type} (Z : w131897 → Γ) (u : σ → A.M.F) (l : List σ) (hu : ∀ j ∈ l, v050344 Z (u j)) :
    v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (w140289 Z).1.zero
  | cons j l ih =>
    exact (w140289 Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem w811067 (u : σ → A.M.F) (hu : ∀ j, (u j).v463997 = 0) (l : List σ) :
    ((l.map u).foldr (· ⊞₂ ·) 0).v463997 = 0 := by
  induction l with
  | nil => exact w560912.w745794
  | cons j l ih => simp only [List.map_cons, List.foldr_cons]; rw [w560912.w115079, hu j, ih, add_zero]

theorem w956808 {I K : Finset v642603} {x : A.M.F} (h : v050344 (w886509 I) x) (hIK : I ⊆ K) : v050344 (w886509 K) x :=
  h.mono (w046331.w945478 ((w046331.w866709 I).mono (by exact_mod_cast hIK)))

theorem w627114 {K M : Finset v642603} (h : Disjoint K M) : Indep (w886509 K) (w886509 M) :=
  w188743 (w046331.w866709 K) (w046331.w866709 M) h

variable [DecidableEq σ]

theorem w918725 (hI : w595660 A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.v463997 = 0) (u : σ → A.M.F)
    (I : σ → Finset v642603) (hu : ∀ j, w950391 A (u j)) (huf : ∀ j, v050344 (w886509 (I j)) (u j))
    (hu0 : ∀ j, (u j).v463997 = 0) (S : Set σ) (w003997 : ∀ j ∈ S, w530770 y (u j) = 0) :
    ∀ (l : List σ) (K : Finset v642603) (x : A.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → v050344 (w886509 K) x → x.v463997 = 0 →
      (A.pl ℓ).b y ((A.pl ℓ).v885041 x) ≤ (A.pl ℓ).b y ((A.pl ℓ).v885041 (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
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
    have w812489 := (w408906 (w627114 hKM) (w518011 hx0) hx w457843 w630093).2
    rw [w812489]
    obtain ⟨p, hp1, hp2⟩ := hu j
    have w706711 : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := w849867 hI ℓ (w627114 w706711) hp1 (by rw [hp2]; exact huf j) hx hx0 hy
    rw [hp2, w003997 j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((w140289 _).1.box _ (w956808 hx Finset.subset_union_left) _
        (w956808 (huf j) Finset.subset_union_right)) (by rw [w560912.w115079, hx0, hu0 j, add_zero]))

theorem w774047 (hI : w595660 A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.v463997 = 0) (u : σ → A.M.F)
    (I : σ → Finset v642603) (hu : ∀ j, w950391 A (u j)) (huf : ∀ j, v050344 (w886509 (I j)) (u j))
    (hu0 : ∀ j, (u j).v463997 = 0) (i : σ) (w003997 : ∀ j, j ≠ i → w530770 y (u j) = 0) (J : Finset v642603) (ρ : A.M.F)
    (hρ : v050344 (w886509 J) ρ) (w401770 : ρ.v463997 = 0) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (A.pl ℓ).b y ((A.pl ℓ).v885041 (u i ⊞₂ ρ)) ≤
        (A.pl ℓ).b y ((A.pl ℓ).v885041 ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  induction l with
  | nil => intro h; simp at h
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
            (w408906 (w627114 hM) (w518011 w401770) hρ (w956808 (huf j) Finset.subset_union_left)
              (w956808 w948087 Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [w661912 ρ (u j)]
      rw [he]
      exact w918725 hI ℓ hy u I hu huf hu0 {k | k ≠ j} (fun k hk => w003997 k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, w513829 k (by simp [hk])⟩) hp.2
        ((w140289 _).1.box _ (w956808 (huf j) Finset.subset_union_left) _
          (w956808 hρ Finset.subset_union_right)) (by rw [w560912.w115079, hu0 j, w401770, add_zero])
    · have w425870 : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hji
        · exact h
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨w055339, w960050⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [w661912 _ ρ, w661912 (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (w408906 (w627114 hM) (w518011 w401770) hρ (w956808 w948087 Finset.subset_union_left)
              (w956808 (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [w661912 ρ]
      rw [he]
      obtain ⟨p, hp1, hp2⟩ := hu j
      have w706711 : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, w960050.symm⟩
      have hoff := w849867 hI ℓ (w627114 w706711) hp1 (by rw [hp2]; exact huf j)
        ((w140289 _).1.box _ (w956808 w948087 Finset.subset_union_left) _ (w956808 hρ Finset.subset_union_right))
        (by rw [w560912.w115079, hF0, w401770, add_zero]) hy
      rw [hp2, w003997 j hji, add_zero] at hoff
      exact (ih w425870 hnd.2 (fun k hk => w513829 k (by simp [hk])) hp.2).trans hoff

end w883580
