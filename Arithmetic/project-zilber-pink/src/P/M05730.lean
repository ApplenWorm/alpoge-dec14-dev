module

public import P.M08508
public import P.M11466
public import P.M80661
public import P.M50030
public import P.M52177

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

theorem w839177 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] {K : Set X} (hK : w848504 K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons j l ih => exact hK.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem w540918 {A : v746865} {σ : Type} [DecidableEq σ] (L : σ → Finset v642603) (y b : σ → A.M.F)
    (hy : ∀ k, w964890 (L k) (y k)) (hb : ∀ k, w964890 (L k) (b k)) (hy0 : ∀ k, (y k).v463997 = 0)
    (w055743 : ∀ k, (b k).v463997 = 0) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (L a) (L c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (L j) (l.toFinset.biUnion L) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → A.M.F, (∀ k, w964890 (L k) (u k)) →
        (w036615.v114596 (L j)).w932892 A.tow058570 ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu => by
      show w117804 _ (L j) ((1 : w328301)⁻¹ • (l.map u).foldr (· ⊞₂ ·) 0)
      rw [inv_one, one_smul]
      exact w964890.v187697 (w839177 (w070183 _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem L (List.mem_toFinset.mpr hk))) hjl
    have hK : w848504 {x : A.M.F | w964890 (L j) x ∧ x.v463997 = 0} :=
      ⟨⟨(w070183 _).1.zero, w560912.w745794⟩, fun c u hu => ⟨(w070183 _).1.smul c u hu.1, by
        rw [w560912.w064075, hu.2, mul_zero]⟩, fun u hu v w573381 => ⟨(w070183 _).1.box u hu.1 v w573381.1, by
        rw [w560912.w115079, hu.2, w573381.2, add_zero]⟩⟩
    have h := (w280000 (B := w036615.v114596 (L j)) hK (fun x hx => ⟨w518011 hx.2, w352282.w078698.mpr hx.1⟩)
      (x := y j) (x' := b j) ⟨hy j, hy0 j⟩ ⟨hb j, w055743 j⟩ (hon y hy) (hon b hb)).1
    rw [h, ih hp.2]

variable (w : w178017)

theorem w599260 {Γ w035071 : Type} [Fintype Γ] [Fintype w035071] (w672854 : (w131897 → Γ) → w.A.M.F) (w913280 : Eqv w672854)
    (w608411 : ∀ X, w369767 X → (w672854 X).v463997 = 0) {R D ε' : ℝ}
    (hy₀ : ∀ X, w369767 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w672854 X) ≤ ε')
    {N : ℕ} (hN : 1 ≤ N) (w220291 : Fin N → w131897 → Γ) (w287636 : Fin N → w131897 → w035071)
    (hU : w369767 fun ω i => (w220291 i ω, w287636 i ω))
    (I : Fin N → Finset v642603) (hIn : ∀ i, DependsOn (v908891 (w220291 i) (w287636 i)) (I i : Set v642603))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.A.M.F, (∀ i, IsRat w.d (y i) R D) ∧ (∀ i, dist (y i) (w672854 (w220291 i)) ≤ ε') ∧
      dist (w381257 Finset.univ y) (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ε' ∧
      ∀ i j, i ≠ j → ∀ u : w.A.M.F, v050344 (v908891 (w220291 j) (w287636 j)) u → w530770 (y i) u = 0 := by
  classical
  obtain ⟨w969483, -⟩ := (w834876 (E := fun i => v908891 (w220291 i) (w287636 i))).mp hU
  have w815779 : ∀ i, w369767 (w220291 i) := fun i => (w250976.mp (w969483 i)).1
  have w660390 : ∀ i, DependsOn (w220291 i) (I i : Set v642603) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose w253539 w215119 w641669 using fun i => hy₀ (w220291 i) (w815779 i)
  choose K hK using fun i => w122691 (w215119 i).fin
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
  refine ⟨fun i => g i • w253539 i, fun i => IsRat.g w.w727006 (w215119 i) (g i), w590547, ?_, ?_⟩
  · have hsq := w540918 (fun i => I i ∪ J i) (fun i => g i • w253539 i) (fun i => w672854 (w220291 i)) hyL w482950
      (fun i => (IsRat.g w.w727006 (w215119 i) (g i)).mean) (fun i => w608411 _ (w815779 i)) Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => w257914 hac)
    have hs : (Finset.univ.toList.map fun k => dist (g k • w253539 k) (w672854 (w220291 k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [Finset.sum_map_toList (s := Finset.univ) (f := fun k => dist (g k • w253539 k) (w672854 (w220291 k)) ^ 2)]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ dist_nonneg (w590547 i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hε : 0 ≤ ε' := le_trans dist_nonneg (w590547 ⟨0, hN⟩)
    have h2 : dist (w381257 Finset.univ fun i => g i • w253539 i) (w381257 Finset.univ fun i => w672854 (w220291 i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (w381257 Finset.univ fun i => g i • w253539 i) (w381257 Finset.univ fun i => w672854 (w220291 i)) ^ 2 = _
        from hsq) ▸ hs
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  · intro i j hij u hu
    exact w450247 ((w257914 hij).mono_right Finset.subset_union_left) (w518011 (IsRat.g w.w727006 (w215119 i) (g i)).mean)
      (hyL i) (hu.w658189 (hIn j))

end w883580
