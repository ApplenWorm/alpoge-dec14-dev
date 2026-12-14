module
public import P.M71341
public import P.M92514
public import P.M19620
public import P.M73990
public import P.M42796
public import P.M80661
public import P.M50030
public import P.M52177
public import P.M05730

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w605772

theorem w290311 {R : Type} [CommRing R] {M : v747052 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : v747052.v968609 𝒰 ι S) : v747052.v968609 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem w122691 (h : Ext L) {y : h.W.M.F} (hy : h.w152852 y) : ∃ I : Finset v642603, w964890 I y := by
  classical
  let f : h.W.M.Sub Unit → Finset v642603 := fun S =>
    if hS : h.W.v968609 S then (w885144 (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, w494930 fun t => w322504.w684433 ?_⟩
  have hw : h.W.v968609 (y.step t) := hy.2 t
  have hf : v747052.v968609 (w127576 w142571.v818032 h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, dif_pos hw]; exact (w885144 (W := h.W) hw).choose_spec
  exact w290311 (w345894 (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem w015374 (h : Ext L) {a : h.W.M.F} (ha : w521195 a) (c : h.W.M.F) : w530770 (w962033 a) (w962033 c) = 0 := by
  rw [← h.w897943 a (w962033 c) (h.w021369 c c 0 1).1]
  exact (h.w999140 a).1 ha _ (h.w021369 c c 0 1).1

theorem w853133 (h : Ext L) {I J : Finset v642603} (hIJ : Disjoint I J) {x x' u u' : h.W.M.F} (hx : w964890 I x)
    (hx' : w964890 I x') (hu : w964890 J u) (hu' : w964890 J u') (hN : w521195 x) (hN' : w521195 x') :
    dist (x ⊞₂ u) (x' ⊞₂ u') ^ 2 = dist x x' ^ 2 + dist u u' ^ 2 := by
  have e1 := (h.v586606 I J hIJ x x u u hx hx hu hu).2.2
  have e2 := (h.v586606 I J hIJ x' x' u' u' hx' hx' hu' hu').2.2
  have w694113 := (h.v586606 I J hIJ x x' u u' hx hx' hu hu').2.2
  simp only [w015374 h hN, w015374 h hN', add_zero] at e1 e2 w694113
  rw [v758105 (x ⊞₂ u), v758105 x x', v758105 u u', ← w206583 (x ⊞₂ u), ← w206583 (x' ⊞₂ u'),
    ← w206583 x, ← w206583 x', ← w206583 u, ← w206583 u', e1, e2, w694113]
  ring

theorem w188270 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

end w605772

theorem w540918 {h : v166225 L} {σ : Type} [DecidableEq σ] (w433119 : σ → Finset v642603) (y b : σ → h.W.M.F)
    (hy : ∀ k, w964890 (w433119 k) (y k)) (hb : ∀ k, w964890 (w433119 k) (b k)) (hy0 : ∀ k, w521195 (y k))
    (w055743 : ∀ k, w521195 (b k)) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (w433119 a) (w433119 c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (w433119 j) (l.toFinset.biUnion w433119) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → h.W.M.F, (∀ k, w964890 (w433119 k) (u k)) →
        w964890 (l.toFinset.biUnion w433119) ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu =>
      w883580.w839177 (w070183 _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem w433119 (List.mem_toFinset.mpr hk))
    rw [← ih hp.2]
    exact w605772.w853133 h.toExt hjl (hy j) (hb j) (hon y hy) (hon b hb) (hy0 j) (w055743 j)

variable (w : w178017 L)

theorem w599260 {Γ w035071 : Type} [Fintype Γ] [Fintype w035071] (w672854 : (w131897 → Γ) → w.W.M.F) (w913280 : Eqv w672854)
    (w608411 : ∀ X, w369767 X → w521195 (w672854 X)) {R D ε' δ : ℝ}
    (hy₀ : ∀ X, w369767 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (w672854 X) ≤ ε' ∧ w225675 (w962033 y₀) ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) (w220291 : Fin N → w131897 → Γ) (w287636 : Fin N → w131897 → w035071)
    (hU : w369767 fun ω i => (w220291 i ω, w287636 i ω))
    (I : Fin N → Finset v642603) (hIn : ∀ i, DependsOn (v908891 (w220291 i) (w287636 i)) (I i : Set v642603))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.W.M.F, (∀ i, w.IsRat (y i) R D) ∧ (∀ i, dist (y i) (w672854 (w220291 i)) ≤ ε') ∧
      (∀ i, w225675 (w962033 (y i)) ≤ δ) ∧
      dist (w381257 Finset.univ y) (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ε' + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, w521195 u → v050344 (v908891 (w220291 j) (w287636 j)) u → w530770 (y i) u = 0 := by
  classical
  obtain ⟨w969483, -⟩ := (w834876 (E := fun i => v908891 (w220291 i) (w287636 i))).mp hU
  have w815779 : ∀ i, w369767 (w220291 i) := fun i => (w250976.mp (w969483 i)).1
  have w660390 : ∀ i, DependsOn (w220291 i) (I i : Set v642603) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose w253539 w215119 w641669 w990258 using fun i => hy₀ (w220291 i) (w815779 i)
  choose K hK using fun i => w605772.w122691 w.toExt (w215119 i).fin
  obtain ⟨g, J, w564648, w303204⟩ := w560950 Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have w293986 : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (w564648 i (Finset.mem_univ i)).2).2).mono_right (w293986 j)
  have w771924 : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have w994600 : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (w564648 i (Finset.mem_univ i)).1.renaming.1
  have w851298 : ∀ i, w205776 (g i) (w220291 i) = w220291 i := fun i => Renaming.w238273 (w994600 i) (w771924 i) (w660390 i)
  have hBg : ∀ i, g i • w672854 (w220291 i) = w672854 (w220291 i) := fun i => by rw [w913280 (g i) (w220291 i) (w815779 i), w851298 i]
  have hyL : ∀ i, w964890 (I i ∪ J i) (g i • w253539 i) := fun i =>
    w964890.w800454 ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (w564648 i (Finset.mem_univ i)).1 (w771924 i).symm
  have w482950 : ∀ i, w964890 (I i ∪ J i) (w672854 (w220291 i)) := fun i =>
    (w913280.v062926 (w815779 i)).w658189 ((w660390 i).mono (by exact_mod_cast Finset.subset_union_left))
  have w257914 : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, w303204 i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have w590547 : ∀ i, dist (g i • w253539 i) (w672854 (w220291 i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact w641669 i
  have hyp : ∀ i, w962033 (g i • w253539 i) = w962033 (w253539 i) := fun i => (w406459 (g i) (w253539 i)).1
  have hB0 : ∀ i, w521195 (w672854 (w220291 i)) := fun i => w608411 _ (w815779 i)
  have w168498 : ∀ f : Fin N → ℝ, ((Finset.univ.toList).map f).sum = ∑ i, f i := fun f => Finset.sum_map_toList _ _
  refine ⟨fun i => g i • w253539 i, fun i => w178017.IsRat.g w (w215119 i) (g i), w590547, fun i => (hyp i) ▸ w990258 i, ?_, ?_⟩
  · have h1 : dist (w381257 Finset.univ fun i => g i • w253539 i) (w381257 Finset.univ fun i => w.v708981 (g i • w253539 i)) ≤
        N * δ := by
      refine (w605772.w188270 _ _ _).trans ?_
      rw [w168498]
      have : ∀ i, dist (g i • w253539 i) (w.v708981 (g i • w253539 i)) ≤ δ := fun i => by
        rw [dist_comm, (w.w212095 (g i • w253539 i)).2.2, hyp i]; exact w990258 i
      calc ∑ i, dist (g i • w253539 i) (w.v708981 (g i • w253539 i)) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
        _ = N * δ := by simp
    have hsq := w540918 (h := w.tov166225) (fun i => I i ∪ J i) (fun i => w.v708981 (g i • w253539 i))
      (fun i => w672854 (w220291 i)) (fun i => (w.w051416 (g i • w253539 i) (I i ∪ J i) (w220291 i)).1 (hyL i)) w482950
      (fun i => (w.w212095 (g i • w253539 i)).1) hB0 Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => w257914 hac)
    have hrd : ∀ i, dist (w.v708981 (g i • w253539 i)) (w672854 (w220291 i)) ≤ ε' := fun i => by
      calc dist (w.v708981 (g i • w253539 i)) (w672854 (w220291 i)) = dist (w.v708981 (g i • w253539 i)) (w.v708981 (w672854 (w220291 i))) := by
            rw [w.w601758 _ (hB0 i)]
        _ ≤ dist (g i • w253539 i) (w672854 (w220291 i)) := w.w769565 _ _
        _ ≤ ε' := w590547 i
    have hs : (Finset.univ.toList.map fun k => dist (w.v708981 (g k • w253539 k)) (w672854 (w220291 k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [w168498]
      calc ∑ i, dist (w.v708981 (g i • w253539 i)) (w672854 (w220291 i)) ^ 2 ≤ ∑ _i : Fin N, ε' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hrd i) 2
        _ = N * ε' ^ 2 := by simp
    have hε : 0 ≤ ε' := le_trans dist_nonneg (w590547 ⟨0, hN⟩)
    have w928367 : dist (w381257 Finset.univ fun i => w.v708981 (g i • w253539 i)) (w381257 Finset.univ fun i => w672854 (w220291 i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (w381257 Finset.univ fun i => w.v708981 (g i • w253539 i)) (w381257 Finset.univ fun i => w672854 (w220291 i)) ^ 2 = _
        from hsq) ▸ hs
    have h2 := abs_le_of_sq_le_sq' w928367 (by positivity) |>.2
    linarith [dist_triangle (w381257 Finset.univ fun i => g i • w253539 i)
      (w381257 Finset.univ fun i => w.v708981 (g i • w253539 i)) (w381257 Finset.univ fun i => w672854 (w220291 i))]
  · intro i j hij u hu hfix
    have w625572 : w964890 (I j) u := hfix.w658189 (hIn j)
    have hd : Disjoint (I i ∪ J i) (I j) := (w257914 hij).mono_right Finset.subset_union_left
    rw [(w.v586606 (I i ∪ J i) (I j) hd (g i • w253539 i) 0 u 0 (hyL i) (w070183 _).1.zero w625572
      (w070183 _).1.zero).2.1, w044525 (w962033 (g i • w253539 i)) (w962033 u)]
    exact w605772.w015374 w.toExt hu _

end w883580.Field.v690086
