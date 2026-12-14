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

private theorem w648990 {r s : Setoid (v257026 v642603)} {ω μ ω' : v257026 v642603} (h₁ : r ω μ)
    (h₂ : s μ ω') : (r ⊔ s) ω ω' :=
  (r ⊔ s).iseqv.trans (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem w183232 (A I : Finset v642603) : w253013 (A \ I) = w253013 A ⊔ v187697 I := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (w359708.w581793 Finset.sdiff_subset) w359708.w009135)
  simp only [w359708.w947243, Finset.mem_sdiff] at h
  exact w648990 (μ := fun n => if n ∈ I then ω n else ω' n)
    (w359708.w947243.2 fun _ _ => by grind) (w359708.w741378.2 fun _ _ => by grind)

theorem w189136 (A I : Finset v642603) : v187697 (A \ I) = w253013 I ⊓ v187697 A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, w359708.w947243, w359708.w741378, Finset.mem_sdiff]; grind

theorem w318515 (I J : Finset v642603) : w253013 (I ∪ J) = w253013 I ⊓ w253013 J :=
  w063112.w318515 I J

theorem w337676 (I J : Finset v642603) : v187697 (I ∪ J) = v187697 I ⊔ v187697 J := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (w359708.w244883 Finset.subset_union_left) (w359708.w244883 Finset.subset_union_right))
  simp only [w359708.w741378, Finset.mem_union, not_or] at h
  exact w648990 (μ := fun n => if n ∈ I then ω' n else ω n)
    (w359708.w741378.2 fun _ _ => by grind) (w359708.w741378.2 fun _ _ => by grind)

theorem w564245 {g : w328301} {I I' : Finset v642603} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : (v187697 I).move g.1 = v187697 I := by
  rw [w063112.w499119 hd, v973332.w005936, hg.w901088.1,
    (hg.mono Finset.subset_union_right).w901088.2]

theorem w760627 (g : w328301) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem w119323 {g : w328301} {J J' : Finset v642603} (h₁ : (w253013 J).move g.1 = w253013 J')
    (h₂ : (v187697 J).move g.1 = v187697 J') {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F J) :
    (W.act.hom g).app Unit U ∈ w127576 w142571.v818032 W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  exact ⟨_, a, ⟨_, hx.move h₁ h₂⟩, hx.move h₁ h₂, W.w844495 g x a ⟨_, hx⟩⟩

theorem w345894 {I J : Finset v642603} (h : I ⊆ J) :
    w127576 w142571.v818032 W.F I ⊆ w127576 w142571.v818032 W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, w359708.w423538 hx h, e⟩

theorem w607968 {g : w328301} {I J : Finset v642603} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.w844495 g x a hx, hxJ.w258253 hg hd]

theorem w788341.move {g : w328301} {I I' : Finset v642603} (h₁ : (w253013 I').move g.1 = w253013 I)
    (h₂ : (v187697 I').move g.1 = v187697 I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : w788341 W I' S) :
    w788341 W I ((W.act.hom g).app ι S) := by
  refine w322504.w197793 (W.w610832 g ι) (fun U hU => ?_) h
  obtain ⟨J, w513829, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨hfB, w807075⟩ := (hA.mono (Finset.subset_union_right (s₁ := J ∪ I'))).w901088
  have hJ' : J ⊆ (J ∪ I' ∪ A) \ I' := Finset.subset_sdiff.2
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, w513829.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, Finset.disjoint_sdiff, w119323 ?_ ?_ (w345894 hJ' hU)⟩
  · rw [w183232, v973332.w651894, hfB, h₂, ← w183232]
  · rw [w189136, v973332.w005936, h₁, w807075, ← w189136]

theorem w117804.move {g : w328301} {I I' : Finset v642603} (h₁ : (w253013 I').move g.1 = w253013 I)
    (h₂ : (v187697 I').move g.1 = v187697 I) {y : W.M.F} (h : w117804 W I' y) :
    w117804 W I (g • y) := fun t => w788341.move h₁ h₂ (h t)

theorem w808506 (𝒰 : Set (W.M.Sub Unit)) : w481926 (W.M.w056596 𝒰 Unit) where
  top := by
    rw [← v747052.Sub.v306500 (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact w322504.w684433 (v747052.v968609.comap 0 (v747052.v968609.bot Unit))
  bot := w322504.w684433 (v747052.v968609.bot Unit)
  sup := (w322504.w615023 𝒰).sup
  inf := (w322504.w615023 𝒰).inf
  lim := fun _ => w322504.w002112

theorem w720760 (I : Finset v642603) :
    w848504 {y | w117804 W I y} ∧ IsClosed {y | w117804 W I y} :=
  have h := w808506 (W := W) (w516530 W I)
  ⟨⟨h.w767154, fun c _ => h.w927538 c, fun _ hx _ => h.w823686 hx⟩, h.v468056⟩

theorem w117804.mono {I J : Finset v642603} {y : W.M.F} (h : w117804 W I y)
    (w513829 : J ⊆ I) : w117804 W J y :=
  fun t => w322504.w885135 (𝒰 := w516530 W I) (𝒰' := w516530 W J)
    (fun _ ⟨I', hd, hU⟩ => ⟨I', hd.mono_left w513829, hU⟩) (h t)

theorem w117804.g {I I' : Finset v642603} {y : W.M.F} (h : w117804 W I y) {g : w328301}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : w117804 W I (g • y) := by
  refine h.move ?_ (w564245 hg hd)
  rw [← Finset.union_sdiff_cancel_right hd, w183232, v973332.w651894,
    (hg.mono Finset.subset_union_right).w901088.1, hg.w901088.2]

theorem w494930 {I : Finset v642603} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.w056596 (w127576 w142571.v818032 W.F I) Unit) : w964890 I y :=
  fun g _ hg hd => w560912.ext (funext fun t => by
    rw [w760627]
    exact w322504.w649977 (W.w610832 g Unit)
        (fun _ => w607968 hg hd.symm) (h t))

theorem w622954 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) : w964890 I (W.F x) :=
  w494930 fun t => w322504.w684433 (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

theorem w885144 {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : v747052.v968609 W.v160903 ι S) :
    ∃ I, v747052.v968609 (w127576 w142571.v818032 W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, w513829⟩ := And.intro hA hB
    exact ⟨I ∪ J, by
      constructor <;> [exact hI.mono fun _ hU => .gen (w345894 Finset.subset_union_left hU);
        exact w513829.mono fun _ hU => .gen (w345894 Finset.subset_union_right hU)]⟩
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

theorem w335878 {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, v747052.v968609 W.v160903 ι T ∧ w919496.v560712 S T < ε :=
  (show S ∈ W.M.w056596 W.v160903 ι by rw [w058570.IsDense.dense]; trivial) ε hε

theorem w631616 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset v642603) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, v747052.v968609 (w127576 w142571.v818032 W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, w395860⟩ := Metric.dense_iff.1
    (w560912.w564720 (𝒟 := {S | v747052.v968609 W.v160903 Unit S}) (.gen W.w558743) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a _ => w335878 a) y ε hε
  have := fin.fintype
  choose names w599502 using fun S : Set.range z.step => w885144 (S.2.choose_spec ▸ w395860 _)
  exact ⟨Finset.univ.sup names, z, (Metric.mem_ball'.1 hz).le, fin, fun t =>
    (w599502 ⟨_, t, rfl⟩).mono fun _ hU =>
      .gen (w345894 (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩)) hU)⟩

private theorem w453783 {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (w066047 τ))
    (A : Finset v642603) : v973332.move (w266480 τ) (w253013 (A.image (w066047 τ))) = w253013 A ∧
      v973332.move (w266480 τ) (v187697 (A.image (w066047 τ))) = v187697 A := by
  have point (ω : w131897) (m : v642603) : w266480 τ ω (w066047 τ m) = ω m := by
    simp only [w266480, w066047, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply]; rfl
  simp only [v973332.move, w063112.w419674 inv]
  refine ⟨Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩ <;>
    simp only [Setoid.comap_rel, w359708.w947243, w359708.w741378]
  · rw [Finset.forall_mem_image]; simp only [point]; rfl
  · rw [inv.surjective.forall]; simp only [inv.injective.mem_finset_image, point]; rfl

theorem w964890.v187697 {I I' : Finset v642603} {y : W.M.F} (h : w964890 I y) (hd : Disjoint I' I) :
    w117804 W I' y := by
  refine (w720760 I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, w395860⟩ := w631616 y (half_pos hε)
  obtain ⟨g, I'', w215328, ex⟩ := w070184 I' (I ∪ J)
  simp only [Finset.disjoint_union_right] at w215328
  have fix : g • y = y := h g _ (w617952.renaming ex).1
      (Finset.disjoint_union_right.2 ⟨hd.symm, w215328.2.1.symm⟩)
  obtain ⟨τ, hg, inv, w373349, -⟩ := ex
  obtain ⟨w976521, w666312⟩ := w453783 inv I'
  rw [← hg, w373349] at w976521 w666312
  refine ⟨g • z, w117804.move w976521 w666312 fun t => w322504.w684433
    (v747052.v968609.mono (𝒱 := w516530 W I'') (fun _ hU => .gen ⟨J, w215328.2.2, hU⟩) (w395860 t)),
    by rw [← fix, _root_.dist_smul]; linarith⟩

end w357961.w080701
