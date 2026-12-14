module

public import P.M24248

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w920300.v850939.w987104
open w357961 w903466 w357961.w080701 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w314778 {β : Type} [Fintype β] [DecidableEq β] {Γ : β → Type} [∀ b, Fintype (Γ b)]
    (w672854 : ∀ b, (w131897 → Γ b) → w.W.M.F) (w913280 : ∀ b, Eqv (w672854 b)) (w608411 : ∀ b X, w369767 X → w521195 (w672854 b X))
    {R δ : ℝ} (D e : β → ℝ) (w220291 : ∀ b, w131897 → Γ b) (w815779 : ∀ b, w369767 (w220291 b))
    (hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ R (D b) ∧ dist y₀ (w672854 b (w220291 b)) ≤ e b ∧ w225675 (w962033 y₀) ≤ δ)
    (I : β → Finset v642603) (w660390 : ∀ b, DependsOn (w220291 b) (I b : Set v642603))
    (hId : Pairwise fun a c => Disjoint (I a) (I c)) :
    ∃ y : β → w.W.M.F, (∀ b, w.IsRat (y b) R (D b)) ∧
      dist (w381257 Finset.univ y) (w381257 Finset.univ fun b => w672854 b (w220291 b)) ≤
        √(∑ b, e b ^ 2) + Fintype.card β * δ := by
  classical
  choose w253539 w215119 w641669 w990258 using hy₀
  choose K hK using fun b => w605772.w122691 w.toExt (w215119 b).fin
  obtain ⟨g, J, w564648, w303204⟩ := w560950 Finset.univ (fun b => K b \ I b) (Finset.univ.biUnion I)
  have w293986 : ∀ b, I b ⊆ Finset.univ.biUnion I := fun b =>
    Finset.subset_biUnion_of_mem I (Finset.mem_univ b)
  have hJI : ∀ a c, Disjoint (J a) (I c) := fun a c =>
    ((Finset.disjoint_union_right.mp (w564648 a (Finset.mem_univ a)).2).2).mono_right (w293986 c)
  have w771924 : ∀ b, Disjoint (K b \ I b ∪ J b) (I b) := fun b =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI b b⟩
  have w994600 : ∀ b, Renaming (g b).1 (K b \ I b ∪ J b) := fun b =>
    (w564648 b (Finset.mem_univ b)).1.renaming.1
  have w851298 : ∀ b, w205776 (g b) (w220291 b) = w220291 b := fun b => Renaming.w238273 (w994600 b) (w771924 b) (w660390 b)
  have hBg : ∀ b, g b • w672854 b (w220291 b) = w672854 b (w220291 b) := fun b => by
    rw [w913280 b (g b) (w220291 b) (w815779 b), w851298 b]
  have hyL : ∀ b, w964890 (I b ∪ J b) (g b • w253539 b) := fun b =>
    w964890.w800454 ((hK b).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (w564648 b (Finset.mem_univ b)).1 (w771924 b).symm
  have w482950 : ∀ b, w964890 (I b ∪ J b) (w672854 b (w220291 b)) := fun b =>
    ((w913280 b).v062926 (w815779 b)).w658189 ((w660390 b).mono (by exact_mod_cast Finset.subset_union_left))
  have w257914 : Pairwise fun a c => Disjoint (I a ∪ J a) (I c ∪ J c) := fun a c hac =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hac, (hJI c a).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI a c, w303204 a (Finset.mem_univ a) c (Finset.mem_univ c) hac⟩⟩
  have w590547 : ∀ b, dist (g b • w253539 b) (w672854 b (w220291 b)) ≤ e b := fun b => by
    rw [← hBg b, _root_.dist_smul]; exact w641669 b
  have hyp : ∀ b, w962033 (g b • w253539 b) = w962033 (w253539 b) := fun b => (w406459 (g b) (w253539 b)).1
  have hB0 : ∀ b, w521195 (w672854 b (w220291 b)) := fun b => w608411 b _ (w815779 b)
  have w168498 : ∀ f : β → ℝ, ((Finset.univ.toList).map f).sum = ∑ b, f b := fun f =>
    Finset.sum_map_toList _ _
  refine ⟨fun b => g b • w253539 b, fun b => w178017.IsRat.g w (w215119 b) (g b), ?_⟩
  have h1 : dist (w381257 Finset.univ fun b => g b • w253539 b) (w381257 Finset.univ fun b => w.v708981 (g b • w253539 b)) ≤
      Fintype.card β * δ := by
    refine (w605772.w188270 _ _ _).trans ?_
    rw [w168498]
    have : ∀ b, dist (g b • w253539 b) (w.v708981 (g b • w253539 b)) ≤ δ := fun b => by
      rw [dist_comm, (w.w212095 (g b • w253539 b)).2.2, hyp b]; exact w990258 b
    calc ∑ b, dist (g b • w253539 b) (w.v708981 (g b • w253539 b)) ≤ ∑ _b : β, δ := Finset.sum_le_sum fun b _ => this b
      _ = Fintype.card β * δ := by simp
  have hsq := w540918 (h := w.tov166225) (fun b => I b ∪ J b) (fun b => w.v708981 (g b • w253539 b))
    (fun b => w672854 b (w220291 b)) (fun b => (w.w051416 (g b • w253539 b) (I b ∪ J b) (w220291 b)).1 (hyL b)) w482950
    (fun b => (w.w212095 (g b • w253539 b)).1) hB0 Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => w257914 hac)
  have hrd : ∀ b, dist (w.v708981 (g b • w253539 b)) (w672854 b (w220291 b)) ≤ e b := fun b => by
    calc dist (w.v708981 (g b • w253539 b)) (w672854 b (w220291 b)) = dist (w.v708981 (g b • w253539 b)) (w.v708981 (w672854 b (w220291 b))) := by
          rw [w.w601758 _ (hB0 b)]
      _ ≤ dist (g b • w253539 b) (w672854 b (w220291 b)) := w.w769565 _ _
      _ ≤ e b := w590547 b
  have hs : ∑ b, dist (w.v708981 (g b • w253539 b)) (w672854 b (w220291 b)) ^ 2 ≤ ∑ b, e b ^ 2 :=
    Finset.sum_le_sum fun b _ => pow_le_pow_left₀ dist_nonneg (hrd b) 2
  have w928367 : dist (w381257 Finset.univ fun b => w.v708981 (g b • w253539 b)) (w381257 Finset.univ fun b => w672854 b (w220291 b)) ^ 2 ≤
      ∑ b, e b ^ 2 := by
    have e1 : dist (w381257 Finset.univ fun b => w.v708981 (g b • w253539 b)) (w381257 Finset.univ fun b => w672854 b (w220291 b)) ^ 2 =
        ∑ b, dist (w.v708981 (g b • w253539 b)) (w672854 b (w220291 b)) ^ 2 := by
      rw [← w168498]; exact hsq
    rw [e1]; exact hs
  have h2 : dist (w381257 Finset.univ fun b => w.v708981 (g b • w253539 b)) (w381257 Finset.univ fun b => w672854 b (w220291 b)) ≤
      √(∑ b, e b ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt w928367
  linarith [dist_triangle (w381257 Finset.univ fun b => g b • w253539 b)
    (w381257 Finset.univ fun b => w.v708981 (g b • w253539 b)) (w381257 Finset.univ fun b => w672854 b (w220291 b))]

end w920300.v850939.w987104
