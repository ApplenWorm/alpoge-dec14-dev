module

public import P.M70893

@[expose] public section

noncomputable section

namespace w920300.v493898.w461703

open w357961 w357961.w080701 w357961.w080701.w063112

theorem w725498 (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (I : Finset v642603),
    ∃ J : Fin n → Finset v642603, (∀ i, Disjoint I (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i, Fintype.card (w934409 (J i)) = q
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, I => by
    obtain ⟨J₀, hJ₀, hc₀⟩ := w603041 I hq
    obtain ⟨J, w513829, hd, hc⟩ := w725498 q hq n (I ∪ J₀)
    refine ⟨Fin.cons (α := fun _ => Finset v642603) J₀ J, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJ₀
      · simpa using (Finset.disjoint_union_left.1 (w513829 i)).1
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (Finset.disjoint_union_left.1 (w513829 j)).2
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using ((Finset.disjoint_union_left.1 (w513829 i)).2).symm
        | succ j => simpa using hd i j (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hc₀
      · simpa using hc i

theorem w571545 (J : Finset v642603) : Fintype.card (w934409 J) = ∏ n ∈ J, w855532.size n := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort J]
  simp

def w928401 {Γ : Type} [Fintype Γ] (J : Finset v642603) (h : Fintype.card (w934409 J) = Fintype.card Γ) :
    w131897 → Γ :=
  fun ω => Fintype.equivOfCardEq h (w886509 J ω)

theorem w481995 {Γ : Type} [Fintype Γ] (J : Finset v642603)
    (h : Fintype.card (w934409 J) = Fintype.card Γ) (ω ω' : w131897) :
    w928401 J h ω = w928401 J h ω' ↔ ∀ n ∈ J, ω n = ω' n := by
  unfold w928401
  rw [(Fintype.equivOfCardEq h).injective.eq_iff]
  constructor
  · intro e n hn
    exact congrFun e ⟨n, hn⟩
  · intro e
    funext n
    exact e n n.2

theorem w716632 {Γ Δ : Type} {E : w131897 → Γ} {F : w131897 → Δ} {J K : Finset v642603}
    (hE : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) (hF : ∀ ω ω', F ω = F ω' ↔ ∀ n ∈ K, ω n = ω' n)
    (ω ω' : w131897) : v908891 E F ω = v908891 E F ω' ↔ ∀ n ∈ J ∪ K, ω n = ω' n := by
  simp only [v908891, Prod.mk.injEq, hE, hF, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ n (hn | hn)
    exacts [h1 n hn, h2 n hn]
  · intro H
    exact ⟨fun n hn => H n (Or.inl hn), fun n hn => H n (Or.inr hn)⟩

theorem w543077 {κ Γ : Type} [Fintype κ] {E : κ → w131897 → Γ} {J : κ → Finset v642603}
    (h : ∀ k ω ω', E k ω = E k ω' ↔ ∀ n ∈ J k, ω n = ω' n) (ω ω' : w131897) :
    (fun k => E k ω) = (fun k => E k ω') ↔ ∀ n ∈ Finset.univ.biUnion J, ω n = ω' n := by
  rw [funext_iff]
  simp only [h, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro H n ⟨k, hk⟩
    exact H k n hk
  · intro H k n hk
    exact H n ⟨k, hk⟩

theorem w224031 {Γ : Type} {E : w131897 → Γ} {J : Finset v642603}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : (w036615.v114596 J).Is E := by
  rw [w420725]
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, h]
  show _ ↔ Setoid.ker (fun (ω : w131897) (n : J) => ω n) ω ω'
  rw [Setoid.ker_def, funext_iff, Subtype.forall]

theorem w429249 {Γ : Type} {E : w131897 → Γ} {J : Finset v642603}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : DependsOn E (J : Set v642603) :=
  fun ω ω' h' => (h ω ω').2 fun n hn => h' n (Finset.mem_coe.2 hn)

end w920300.v493898.w461703

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w080701.w063112 w920300.v493898.w461703

theorem w712692 {r : ℕ} {ν Θ Γ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] [Nonempty Θ]
    [Fintype Γ] [Nonempty Γ] (I : Finset v642603) :
    ∃ (X : Fin (r + 1) × ν → w131897 → Γ) (T : w131897 → Θ) (B : Fin (r + 1) → w036615) (J : Finset v642603),
      Disjoint I J ∧ DependsOn (v908891 (fun o x => X x o) T) (J : Set v642603) ∧
      w369767 (v908891 (fun o x => X x o) T) ∧ (∀ l, (B l).I ⊆ J) ∧
      (∀ l, (B l).Is (v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)) ∧
      ∀ l, (B l).w490609 fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o := by
  classical
  obtain ⟨w718683, w153368, w251034⟩ := w603041 I (Fintype.card_pos (α := Θ))
  obtain ⟨w893730, w725057, w418463, hcF⟩ := w725498 (Fintype.card Γ) Fintype.card_pos
    (Fintype.card (Fin (r + 1) × ν)) (I ∪ w718683)
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) × ν ≃ Fin (Fintype.card (Fin (r + 1) × ν))) :=
    ⟨Fintype.equivFin _⟩
  set w611616 : Fin (r + 1) × ν → Finset v642603 := fun x => w893730 (e x) with hJx
  have hcx : ∀ x, Fintype.card (w934409 (w611616 x)) = Fintype.card Γ := fun x => hcF (e x)
  have w254762 : ∀ x, Disjoint w718683 (w611616 x) := fun x => (Finset.disjoint_union_left.1 (w725057 (e x))).2
  have hxI : ∀ x, Disjoint I (w611616 x) := fun x => (Finset.disjoint_union_left.1 (w725057 (e x))).1
  have hxx : ∀ x y, x ≠ y → Disjoint (w611616 x) (w611616 y) := fun x y h => w418463 _ _ (e.injective.ne h)
  let T : w131897 → Θ := w928401 w718683 w251034
  let X : Fin (r + 1) × ν → w131897 → Γ := fun x => w928401 (w611616 x) (hcx x)
  have hT : ∀ ω ω', T ω = T ω' ↔ ∀ n ∈ w718683, ω n = ω' n := w481995 w718683 w251034
  have hX : ∀ x ω ω', X x ω = X x ω' ↔ ∀ n ∈ w611616 x, ω n = ω' n := fun x => w481995 _ _
  have hP := w716632 (w543077 hX) hT
  have w683248 : ((Finset.univ : Finset (Fin (r + 1) × ν)) : Set (Fin (r + 1) × ν)).PairwiseDisjoint w611616 :=
    fun x _ y _ h => hxx x y h
  have hdU : Disjoint (Finset.univ.biUnion w611616) w718683 :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (w254762 x).symm
  refine ⟨X, T, fun l => w036615.v114596 (w718683 ∪ (Finset.univ : Finset {x : Fin (r + 1) × ν // x.1 < l}).biUnion
    fun x => w611616 x.1), Finset.univ.biUnion w611616 ∪ w718683, ?_, w429249 hP, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun x _ => hxI x, w153368⟩
  · refine w692800 (w224031 hP) ?_
    calc Fintype.card (w934409 (Finset.univ.biUnion w611616 ∪ w718683))
        = (∏ x, ∏ n ∈ w611616 x, w855532.size n) * ∏ n ∈ w718683, w855532.size n := by
          rw [w571545, Finset.prod_union hdU, Finset.prod_biUnion w683248]
      _ = (∏ _x : Fin (r + 1) × ν, Fintype.card Γ) * Fintype.card Θ := by
          simp only [← w571545, hcx, w251034]
      _ = Fintype.card ((Fin (r + 1) × ν → Γ) × Θ) := by
          rw [Fintype.card_prod, Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  · intro l
    refine Finset.union_subset Finset.subset_union_right ?_
    refine Finset.biUnion_subset.2 fun x _ => ?_
    exact (Finset.subset_biUnion_of_mem w611616 (Finset.mem_univ x.1)).trans Finset.subset_union_left
  · intro l
    exact w224031 (w716632 hT (w543077 fun x => hX x.1))
  · intro l
    refine w316895 (J := (Finset.univ : Finset {x : Fin (r + 1) × ν // l ≤ x.1}).biUnion
      fun x => w611616 x.1) ?_ (w429249 (w543077 fun x => hX x.1))
    refine Finset.disjoint_union_left.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun y _ => w254762 y.1, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (Finset.disjoint_biUnion_right _ _ _).2 fun y _ => ?_
    refine hxx _ _ fun h => ?_
    have hx := x.2
    rw [h] at hx
    exact absurd y.2 (not_le.2 hx)

end w920300.v493898
