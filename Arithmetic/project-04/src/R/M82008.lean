import Mathlib
import R.M88175
import R.M70167
import R.M25312
import R.M20108

namespace w947660

namespace w165449

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem w195503 (h : ι) :
    v724479 k ι S h • w175951 k ι S h ∈
      w428697 k (Ideal.span ({v724479 k ι S h} : Set S)) :=
  w004852 k (Ideal.span ({v724479 k ι S h} : Set S))
    (Ideal.mem_span_singleton_self (v724479 k ι S h)) (w175951 k ι S h)

theorem w817651 {i h : ι} (w680186 : i ≠ h) :
    w175951 k ι S i ∈ w428697 k (Ideal.span ({v724479 k ι S h} : Set S)) := by
  rw [w433476, w484034 k ι S i h w680186]
  exact Submodule.zero_mem _

theorem w907994 (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    v724479 k ι S h * w175951 k ι S h g ∈
      w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) J := by
  have hmem := w167468 k (Ideal.span ({v724479 k ι S h} : Set S)) J
    (v724479 k ι S h • w175951 k ι S h)
    (w195503 k ι S h) hg
  simpa [smul_eq_mul] using hmem

theorem w306966 {i h : ι} (w680186 : i ≠ h) (J : Ideal S) {g : S}
    (hg : g ∈ J) :
    w175951 k ι S i g ∈ w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) J :=
  w167468 k (Ideal.span ({v724479 k ι S h} : Set S)) J
    (w175951 k ι S i) (w817651 k ι S w680186) hg

def w689693 (h : ι) (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ g ∈ J, w175951 k ι S h g = x}

private theorem w869277 (h : ι) (J : Ideal S) :
    w689693 k ι S h J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, w175951 k ι S h g = x} := rfl

theorem w243580 (h : ι) (J : Ideal S) : J ≤ w689693 k ι S h J := by
  rw [w869277]
  exact le_sup_left

theorem w130816 (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    w175951 k ι S h g ∈ w689693 k ι S h J := by
  rw [w869277]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩)

theorem w770666 (h : ι) (J K : Ideal S) :
    w689693 k ι S h J ≤ K ↔ J ≤ K ∧ ∀ g ∈ J, w175951 k ι S h g ∈ K := by
  rw [w869277, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g hg => h2 ⟨g, hg, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact h2 g hg

theorem w786308 (h : ι) {J K : Ideal S} (hJK : J ≤ K)
    (hD : ∀ g ∈ J, w175951 k ι S h g ∈ K) : w689693 k ι S h J ≤ K :=
  (w770666 k ι S h J K).mpr ⟨hJK, hD⟩

theorem w089766 (h : ι) : Monotone (w689693 k ι S h) := by
  intro I J hIJ
  rw [w770666]
  refine ⟨hIJ.trans (w243580 k ι S h J), fun g hg => ?_⟩
  exact w130816 k ι S h J (hIJ hg)

theorem w339625 (h : ι) {I J : Ideal S} (hIJ : I ≤ J) :
    w689693 k ι S h I ≤ w689693 k ι S h J :=
  w089766 k ι S h hIJ

theorem w971837 (h : ι) (J : Ideal S) :
    w689693 k ι S h J ≤ w516337 k J := by
  rw [w770666]
  refine ⟨w359464 k J, fun g hg => ?_⟩
  exact w441353 k J (w175951 k ι S h) hg

theorem w796088 (h : ι) {G : Set S} {T : Ideal S}
    (w232560 : Ideal.span G ≤ T) (hG : ∀ g ∈ G, w175951 k ι S h g ∈ T)
    {g : S} (hg : g ∈ Ideal.span G) : w175951 k ι S h g ∈ T :=
  w958088 (w175951 k ι S h) w232560 hG hg

def w939437 (h : ι) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | l + 1, J => w689693 k ι S h (w939437 h l J)

theorem w010076 (h : ι) (J : Ideal S) :
    w939437 k ι S h 0 J = J := rfl

theorem w446156 (h : ι) (l : ℕ) (J : Ideal S) :
    w939437 k ι S h (l + 1) J =
      w689693 k ι S h (w939437 k ι S h l J) := rfl

theorem w660859 (h : ι) (J : Ideal S) :
    w939437 k ι S h 1 J = w689693 k ι S h J := rfl

theorem w622309 (h : ι) (l : ℕ) (J : Ideal S) :
    J ≤ w939437 k ι S h l J := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
      rw [w446156]
      exact ih.trans (w243580 k ι S h _)

theorem w770954 (h : ι) (l : ℕ) :
    Monotone (w939437 k ι S h l) := by
  induction l with
  | zero =>
      intro I J hIJ
      exact hIJ
  | succ l ih =>
      intro I J hIJ
      rw [w446156, w446156]
      exact w089766 k ι S h (ih hIJ)

theorem w324223 (h : ι) (l : ℕ) (J : Ideal S) :
    w939437 k ι S h l J ≤ w939437 k ι S h (l + 1) J := by
  rw [w446156]
  exact w243580 k ι S h _

theorem w664048 (h : ι) (l m : ℕ) (J : Ideal S) :
    w939437 k ι S h (l + m) J =
      w939437 k ι S h l (w939437 k ι S h m J) := by
  induction l with
  | zero => rw [Nat.zero_add, w010076]
  | succ l ih =>
      rw [Nat.succ_add, w446156, w446156, ih]

theorem w133050 (h : ι) {l l' : ℕ} (hl : l ≤ l') (J : Ideal S) :
    w939437 k ι S h l J ≤ w939437 k ι S h l' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm l d, w664048]
  exact w622309 k ι S h d _

theorem w541212 (h : ι) (l : ℕ) (J : Ideal S) :
    w939437 k ι S h l J ≤ w307510 k l J := by
  induction l with
  | zero => rw [w010076, w677239]
  | succ l ih =>
      rw [w446156, w280806]
      exact (w971837 k ι S h _).trans (w458067 k ih)

private def w444605 (g : S) : Derivation k S S →+ S where
  toFun D := D g
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem w627309 (s : Finset ι) (f : ι → Derivation k S S) (g : S) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (w444605 k S g) f s

theorem w723463 [Fintype ι] (D : Derivation k S S) (g : S) :
    D g = ∑ i, D (v724479 k ι S i) * w175951 k ι S i g := by
  have h1 : D g = (∑ i, D (v724479 k ι S i) • w175951 k ι S i : Derivation k S S) g :=
    congrArg (fun E : Derivation k S S => E g) (w128283 k ι S D)
  have h2 : (∑ i, D (v724479 k ι S i) • w175951 k ι S i : Derivation k S S) g
      = ∑ i, D (v724479 k ι S i) * w175951 k ι S i g :=
    w627309 k ι S Finset.univ (fun i => D (v724479 k ι S i) • w175951 k ι S i) g
  exact h1.trans h2

private theorem w802589 [Fintype ι] (h : ι) (I : Ideal S) :
    w516337 k I ≤
      w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) I ⊔ w689693 k ι S h I := by
  rw [w965287]
  refine ⟨(w791376 k (Ideal.span ({v724479 k ι S h} : Set S)) I).trans le_sup_left, ?_⟩
  intro D g hg
  rw [w723463 k ι S D g]
  refine Ideal.sum_mem _ ?_
  intro i _
  by_cases hi : i = h
  · rw [hi]
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_left _ _ (w130816 k ι S h I hg))
  · exact Submodule.mem_sup_left
      (Ideal.mul_mem_left _ _ (w306966 k ι S hi I hg))

private def w200037 (h : ι) (K : Ideal S) : Ideal S where
  carrier := {g : S | g ∈ K ∧ w175951 k ι S h g ∈ K}
  add_mem' := by
    intro a b ha hb
    obtain ⟨w350689, w158765⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨Submodule.add_mem K w350689 hb1, ?_⟩
    rw [map_add]
    exact Submodule.add_mem K w158765 hb2
  zero_mem' := by
    refine ⟨Submodule.zero_mem K, ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem K
  smul_mem' := by
    intro c x hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨Ideal.mul_mem_left K c hx1, ?_⟩
    have hl : w175951 k ι S h (c * x)
        = c * w175951 k ι S h x + x * w175951 k ι S h c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show w175951 k ι S h (c * x) ∈ K
    rw [hl]
    exact Submodule.add_mem K (Ideal.mul_mem_left K c hx2) (Ideal.mul_mem_right _ K hx1)

private theorem w807891 (h : ι) (K : Ideal S) (g : S) :
    g ∈ w200037 k ι S h K ↔ g ∈ K ∧ w175951 k ι S h g ∈ K := Iff.rfl

private theorem w183024 [Fintype ι] [DecidableEq ι] (h : ι) (I : Ideal S) :
    w689693 k ι S h
        (w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) I) ≤
      w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) (w689693 k ι S h I) := by
  have key : w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) I ≤
      w200037 k ι S h
        (w153257 k (Ideal.span ({v724479 k ι S h} : Set S))
          (w689693 k ι S h I)) := by
    rw [w644904]
    constructor
    · intro g hg
      rw [w807891]
      refine ⟨?_, ?_⟩
      · exact w791376 k _ _ (w243580 k ι S h I hg)
      · exact w791376 k _ _ (w130816 k ι S h I hg)
    · intro D hD y hy
      rw [w807891]
      have w971667 : D (v724479 k ι S h) ∈ Ideal.span ({v724479 k ι S h} : Set S) :=
        (w433476 k (v724479 k ι S h) D).mp hD
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp w971667
      refine ⟨?_, ?_⟩
      · exact w469413 k _ (w243580 k ι S h I)
          (w167468 k _ I D hD hy)
      · rw [w723463 k ι S D y]
        rw [map_sum]
        refine Ideal.sum_mem _ ?_
        intro i _
        rw [Derivation.leibniz]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul, ← hc, mul_assoc]
            refine Ideal.mul_mem_left _ _ ?_
            exact w907994 k ι S h
              (w689693 k ι S h I)
              (w130816 k ι S h I hy)
          · rw [smul_eq_mul, w964072 k ι S h i y]
            refine Ideal.mul_mem_left _ _ ?_
            exact w306966 k ι S hi
              (w689693 k ι S h I)
              (w130816 k ι S h I hy)
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact w791376 k _ _ (w130816 k ι S h I hy)
          · rw [smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact w469413 k _ (w243580 k ι S h I)
              (w306966 k ι S hi I hy)
  refine w786308 k ι S h ?_ ?_
  · intro g hg
    exact ((w807891 k ι S h _ g).mp (key hg)).1
  · intro g hg
    exact ((w807891 k ι S h _ g).mp (key hg)).2

private theorem w303508 [Fintype ι] [DecidableEq ι] (h : ι) (m : ℕ)
    (I : Ideal S) :
    w689693 k ι S h
        (w191813 k (Ideal.span ({v724479 k ι S h} : Set S)) m I) ≤
      w191813 k (Ideal.span ({v724479 k ι S h} : Set S)) m
        (w689693 k ι S h I) := by
  induction m with
  | zero => exact le_of_eq (by simp only [w992961])
  | succ m ih =>
      rw [w167359, w167359]
      exact (w183024 k ι S h _).trans (w469413 k _ ih)

theorem w866218 [Fintype ι] [DecidableEq ι]
    (h : ι) (n : ℕ) (J : Ideal S) :
    w307510 k n J ≤
      ⨆ l, ⨆ _ : l ≤ n,
        w191813 k (Ideal.span ({v724479 k ι S h} : Set S)) (n - l)
          (w939437 k ι S h l J) := by
  induction n with
  | zero =>
      rw [w677239]
      exact le_iSup₂ (f := fun m (_ : m ≤ 0) =>
        w191813 k (Ideal.span ({v724479 k ι S h} : Set S)) (0 - m)
          (w939437 k ι S h m J)) 0 le_rfl
  | succ n ih =>
      rw [w280806]
      refine le_trans (w458067 k ih) ?_
      refine le_trans (w804062 k _) ?_
      refine iSup_le fun l => ?_
      refine le_trans (w804062 k _) ?_
      refine iSup_le fun hl => ?_
      refine le_trans (w802589 k ι S h _) ?_
      refine sup_le ?_ ?_
      · rw [← w167359, show n - l + 1 = n + 1 - l from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          w191813 k (Ideal.span ({v724479 k ι S h} : Set S)) (n + 1 - m)
            (w939437 k ι S h m J)) l (by omega)
      · refine le_trans (w303508 k ι S h (n - l) _) ?_
        rw [← w446156, show n - l = n + 1 - (l + 1) from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          w191813 k (Ideal.span ({v724479 k ι S h} : Set S)) (n + 1 - m)
            (w939437 k ι S h m J)) (l + 1) (by omega)

theorem w680633 [Fintype ι] (h : ι) :
    w428697 k (Ideal.span ({v724479 k ι S h} : Set S)) =
      Submodule.span S
        (insert (v724479 k ι S h • w175951 k ι S h)
          ((fun i => w175951 k ι S i) '' {i : ι | i ≠ h})) := by
  refine le_antisymm ?_ ?_
  · intro D hD
    rw [w433476] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [w128283 k ι S D]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
  · rw [Submodule.span_le]
    rintro D (rfl | ⟨i, hi, rfl⟩)
    · exact w195503 k ι S h
    · exact w817651 k ι S hi

theorem w150729 [Fintype ι] (h : ι) (J K : Ideal S) :
    w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) J ≤ K ↔
      J ≤ K ∧ (∀ g ∈ J, v724479 k ι S h * w175951 k ι S h g ∈ K) ∧
        ∀ i : ι, i ≠ h → ∀ g ∈ J, w175951 k ι S i g ∈ K := by
  constructor
  · intro hle
    refine ⟨(w791376 k (Ideal.span ({v724479 k ι S h} : Set S)) J).trans hle, ?_, ?_⟩
    · intro g hg
      exact hle (w907994 k ι S h J hg)
    · intro i hi g hg
      exact hle (w306966 k ι S hi J hg)
  · rintro ⟨h1, h2, h3⟩
    rw [w644904]
    refine ⟨h1, ?_⟩
    intro D hD g hg
    rw [w433476] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [w723463 k ι S D g]
    refine Ideal.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (h2 g hg)
    · exact Ideal.mul_mem_left _ _ (h3 i hi g hg)

theorem w492014 [Fintype ι] (h : ι) (J : Ideal S) :
    w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, v724479 k ι S h * w175951 k ι S h g = x} ⊔
        ⨆ i : {i : ι // i ≠ h}, Ideal.span {x : S | ∃ g ∈ J, w175951 k ι S i.1 g = x} := by
  refine le_antisymm ?_ ?_
  · rw [w150729]
    refine ⟨?_, ?_, ?_⟩
    · exact le_sup_of_le_left le_sup_left
    · intro g hg
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩))
    · intro i hi g hg
      refine Submodule.mem_sup_right ?_
      exact le_iSup (fun j : {j : ι // j ≠ h} =>
          Ideal.span {x : S | ∃ g ∈ J, w175951 k ι S j.1 g = x}) ⟨i, hi⟩
        (Ideal.subset_span ⟨g, hg, rfl⟩)
  · refine sup_le (sup_le (w791376 k _ J) ?_) ?_
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact w907994 k ι S h J hg
    · refine iSup_le ?_
      rintro ⟨i, hi⟩
      rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact w306966 k ι S hi J hg

theorem w578361 [Fintype ι] (h : ι) (J : Ideal S) :
    w153257 k (Ideal.span ({v724479 k ι S h} : Set S)) J =
      Ideal.span ((J : Set S) ∪
        {x : S | ∃ g ∈ J, v724479 k ι S h * w175951 k ι S h g = x} ∪
        {x : S | ∃ i : ι, i ≠ h ∧ ∃ g ∈ J, w175951 k ι S i g = x}) := by
  refine le_antisymm ?_ ?_
  · rw [w150729]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inl hg))
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · intro i hi g hg
      exact Ideal.subset_span (Or.inr ⟨i, hi, g, hg, rfl⟩)
  · rw [Ideal.span_le]
    rintro x ((hx | ⟨g, hg, rfl⟩) | ⟨i, hi, g, hg, rfl⟩)
    · exact w791376 k (Ideal.span ({v724479 k ι S h} : Set S)) J hx
    · exact w907994 k ι S h J hg
    · exact w306966 k ι S hi J hg

end w165449

end w947660
