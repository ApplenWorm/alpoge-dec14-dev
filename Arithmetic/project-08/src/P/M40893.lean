module

public import P.M68071
public import P.M47387
public import P.M18542
import P.M12953

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type}

theorem w183232 (A I : Finset v642603) : w253013 (A \ I) = w253013 A ⊔ v187697 I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (w359708.w581793 Finset.sdiff_subset) w359708.w009135)
  refine (w253013 A ⊔ v187697 I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := w253013 A) (w359708.w947243.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := v187697 I) (w359708.w741378.2 fun n hn => ?_))
  split_ifs with h
  exacts [w359708.w947243.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem w189136 (A I : Finset v642603) : v187697 (A \ I) = w253013 I ⊓ v187697 A := by
  refine le_antisymm (le_inf (fun a b e => w359708.w947243.2 fun n hn => w359708.w741378.1 e n (by simp [hn]))
    (w359708.w244883 Finset.sdiff_subset)) fun a b e => w359708.w741378.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [w359708.w947243.1 e.1 n hI, w359708.w741378.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem w318515 (I J : Finset v642603) : w253013 (I ∪ J) = w253013 I ⊓ w253013 J :=
  Setoid.ext fun _ _ => w359708.w947243.trans (Finset.forall_mem_union.trans (and_congr w359708.w947243 w359708.w947243).symm)
theorem w337676 (I J : Finset v642603) : v187697 (I ∪ J) = v187697 I ⊔ v187697 J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (w359708.w244883 Finset.subset_union_left) (w359708.w244883 Finset.subset_union_right))
  refine (v187697 I ⊔ v187697 J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := v187697 I) (w359708.w741378.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := v187697 J) (w359708.w741378.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, w359708.w741378.1 e n (by simp [h, hn])]
theorem w564245 {g : w328301} {I I' : Finset v642603} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (v187697 I).move g.1 = v187697 I := by
  have split : v187697 I = w253013 I' ⊓ v187697 (I ∪ I') := by
    rw [← w189136, Finset.union_sdiff_cancel_right hd]
  rw [split, v973332.w005936, hg.w901088.1, (hg.mono Finset.subset_union_right).w901088.2]

theorem w760627 (g : w328301) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem w119323 {g : w328301} {J J' : Finset v642603} (h₁ : (w253013 J).move g.1 = w253013 J')
    (h₂ : (v187697 J).move g.1 = v187697 J') {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F J) :
    (W.act.hom g).app Unit U ∈ w127576 w142571.v818032 W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.w844495 g x a hx⟩

theorem w345894 {I J : Finset v642603} (h : I ⊆ J) : w127576 w142571.v818032 W.F I ⊆ w127576 w142571.v818032 W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.v426630 h, e⟩

theorem w607968 {g : w328301} {I J : Finset v642603} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.w844495 g x a hx, on.w258253 hg hd]

theorem w788341.move {g : w328301} {I I' : Finset v642603} (h₁ : (w253013 I').move g.1 = w253013 I)
    (h₂ : (v187697 I').move g.1 = v187697 I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : w788341 W I' S) :
    w788341 W I ((W.act.hom g).app ι S) := by
  refine w322504.w197793 (W.w610832 g ι) (𝒰 := w516530 W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).w901088
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, w119323 (J := (A ∪ J) \ I') ?_ ?_
    (w345894 (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [w183232, w183232, v973332.w651894, keep.1, h₂]
  · rw [w189136, w189136, v973332.w005936, keep.2, h₁]

theorem w117804.move {g : w328301} {I I' : Finset v642603} (h₁ : (w253013 I').move g.1 = w253013 I)
    (h₂ : (v187697 I').move g.1 = v187697 I) {y : W.M.F} (h : w117804 W I' y) : w117804 W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem w808506 (𝒰 : Set (W.M.Sub Unit)) : w481926 (W.M.w056596 𝒰 Unit) :=
  ⟨w322504.w872098 (.top _), w322504.w872098 (.bot _), (w322504.w615023 𝒰).sup, (w322504.w615023 𝒰).inf,
    fun _ => w322504.w002112⟩

theorem w720760 (I : Finset v642603) : w848504 {y | w117804 W I y} ∧ IsClosed {y | w117804 W I y} :=
  have h := w808506 (w516530 W I)
  ⟨⟨h.w767154, fun c _ => h.w927538 c, fun _ hx _ hy => h.w823686 hx hy⟩, h.v468056⟩
theorem w117804.mono {I J : Finset v642603} {y : W.M.F} (h : w117804 W I y) (w513829 : J ⊆ I) : w117804 W J y :=
  fun t => w322504.w885135 (𝒰 := w516530 W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left w513829, hU.2⟩) (h t)
theorem w117804.g {I I' : Finset v642603} {y : W.M.F} (h : w117804 W I y) {g : w328301} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : w117804 W I (g • y) :=
  h.move (hg.w258253 hd.symm le_rfl) (w564245 hg hd)
theorem w494930 {I : Finset v642603} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.w056596 (w127576 w142571.v818032 W.F I) Unit) : w964890 I y := fun g _ hg hd =>
  w560912.ext (funext fun t =>
    w322504.w649977 (W.w610832 g Unit) (fun _ hU => w607968 hg hd.symm hU) (h t))
theorem w622954 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) : w964890 I (W.F x) := fun g _ hg hd => by
  rw [w515599 g ⟨I, h⟩, h.w258253 hg hd.symm]

theorem w885144 {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : v747052.v968609 W.v160903 ι S) :
    ∃ I, v747052.v968609 (w127576 w142571.v818032 W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset v642603}, I ⊆ J →
      v747052.v968609 (w127576 w142571.v818032 W.F I) ι S → v747052.v968609 (w127576 w142571.v818032 W.F J) ι S :=
    fun hIJ => v747052.v968609.mono fun _ hU => .gen (w345894 hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t

variable [W.IsDense]
theorem w335878 {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, v747052.v968609 W.v160903 ι T ∧ w919496.v560712 S T < ε :=
  (w058570.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem w631616 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset v642603) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, v747052.v968609 (w127576 w142571.v818032 W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, w395860⟩ := Metric.dense_iff.1 (w560912.w564720 (𝒟 := {S | v747052.v968609 W.v160903 Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => w335878 S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, v747052.v968609 (w127576 w142571.v818032 W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact w885144 (w395860 t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (w345894 (Finset.subset_biUnion_of_mem I mem) hU)
theorem w964890.v187697 {I I' : Finset v642603} {y : W.M.F} (h : w964890 I y) (hd : Disjoint I' I) :
    w117804 W I' y := by
  intro t ε hε
  obtain ⟨T, hT, w305471⟩ := w335878 (y.step t) hε
  obtain ⟨J, w513829⟩ := w885144 hT
  obtain ⟨σ, size, w236211, w215328, fix⟩ := v970255 I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := w820164 σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : w328301 := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, w215328.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 w215328 (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, w236211, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).v333374 (fun U hU => .gen ?_) w513829, ?_⟩
  · exact ⟨_, hJ', w119323 (move J).1 (move J).2 hU⟩
  · rw [← hy, w760627]
    exact (w322504.w050228 (W.w610832 γ Unit) _ _).trans_lt w305471

end w357961.w080701
