module
public import P.M99538

namespace w357961.w534253.w357961.w080701.w052702
export _root_.w357961.w080701.w052702 (w029412 w000454 w156536 w418773 w652058 w822224)
end w357961.w534253.w357961.w080701.w052702
namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w117881)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w921064
export _root_.w357961.w080701.w921064 (w911203)
end w357961.w534253.w357961.w080701.w921064
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (v107074 w875087 w871280 w446982 w787874 w963006)
export _root_.w357961.w080701 (w470654 w750216 w924615 w888454)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
namespace w191077
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {ι ι' : ℕ ↪ ℕ}

theorem w322277 {n : ℕ} {d : v954643 p} (hd : w509259 p n d) :
    v489398 p ι d = fun ω => ∑ α : Fin n, d α * v724479 p (ι α) ω := by
  funext ω
  exact (Finsupp.sum_of_support_subset d hd _ (by simp)).trans (Finset.sum_range _)
theorem w544547 (d : v954643 p) : ∀ᶠ n in atTop, w509259 p n d :=
  ((eventually_all_finset _).2 fun l _ => eventually_gt_atTop l).mono fun _ h l hl =>
    Finset.mem_range.2 (h l hl)
omit [Fact p.Prime] in
theorem w629075 {s : Finset ℕ} {I : Finset v642603} (h : ∀ l ∈ s, v558972 p (ι l) ∉ I) :
    Disjoint (v114596 p ι s) I :=
  by simpa [v114596, Finset.disjoint_left] using h
omit [Fact p.Prime] in
theorem w885452 (ι : ℕ ↪ ℕ) (I : Finset v642603) : ∀ᶠ l in atTop, v558972 p (ι l) ∉ I := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.eventually (f := fun l => v558972 p (ι l)) (Function.Injective.tendsto_cofinite
    ((Prod.mk_right_injective _).comp ι.injective)) I.eventually_cofinite_notMem
theorem w375809 (ι : ℕ ↪ ℕ) {n : ℕ} {B : w036615} {E : Fin n → w131897 → ZMod p}
    (hE : w369767 fun ω α => E α ω) (hB : B.Is fun ω α => E α ω) : ∃ g : w328301,
      (∀ d, w509259 p n d → w205776 g (v489398 p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • w457746 W (v114596 p ι (Finset.range n)) = B.v480196 W := by
  obtain ⟨g, hg, w511153⟩ := w036615.w117881 v847862 hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · rw [w322277 hd]
    funext ω
    exact Finset.sum_congr rfl fun α _ => congrArg (d α * ·) (congrFun (hg α) ω)
  · have : v114596 p ι (Finset.range n) =
        Finset.univ.image fun α : Fin n => v558972 p (Fin.valEmbedding.trans ι α) := by
      ext; simp [v114596, Fin.exists_iff]
    rw [this]
    exact w036615.w787614 w511153
theorem w720893 {d : v954643 p} (hd : d ≠ 0) : ∃ g : w921064 p, g.1 (e p 0) = d := by
  obtain ⟨φ, hφ, h⟩ := w871280 ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨g, hg⟩ := w921064.w911203 ![d] φ hφ h
  exact ⟨g, by simpa using (hg 0).1⟩
theorem w735187 : w485894 p 1 := w485894.const 1
variable [W.IsDense]
def w748276 (W : w630197 p) [W.IsDense] (ι : ℕ ↪ ℕ) : w052702 p W.M where
  M₀ := W.M
  mass := W.mass
  a := v089970 W ι
  X := w688782 W ι
  B := (w875087 W.mass (w688782 W ι)).some
  φ := v747052.Hom.v011996 _
  w553964 _ _ _ := rfl
theorem w883282 {d : v954643 p} (hd : d ≠ 0) : (w748276 W ι).F 1 d = w851296 W (v489398 p ι d) :=
  w052702.w029412 _ hd
theorem w616928 {φ : w042895 p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : v804745 s φ) :
    (w748276 W ι).H 1 φ = w878558 W ι s φ :=
  (w052702.w000454 _ (hs.w605775 h₀)).trans (w236776 hs)
variable {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ)
include hγ
theorem w975688 (g : w921064 p) {d : v954643 p} (hd : d ≠ 0) :
    w876644 ι g • (w748276 W ι).F γ d = (w748276 W ι).F γ (g.1 d) := by
  unfold w052702.F
  rw [dif_pos hγ, dif_pos hγ]
  exact ((w748276 W ι).B.w740982 ⟨γ, hγ⟩).w062493 g d hd
theorem w708093 {d₀ : v954643 p} (h₀ : d₀ ≠ 0) : v050344 (v489398 p ι d₀) ((w748276 W ι).F γ d₀) := by
  intro g hg
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, w278090⟩ :=
    ((w544547 d₀).and (eventually_forall_ge_atTop.2 (w885452 ι I))).exists
  refine w052702.w156536 _ (w747817 {g}) i d₀ h₀ hi (fun c d hd hd' => ?_)
    (fun φ hφ w096076 => ?_) hγ g (Set.mem_singleton g)
  · have ne : c • d₀ + d ≠ 0 := by
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h =>
        (Finset.mem_range.1 (hi h)).not_ge (hd' l hl)
      intro h
      exact Finsupp.mem_support_iff.1 hl (by simpa [h0] using DFunLike.congr_fun h l)
    rintro g rfl
    rw [w883282 ne, w700113 _ (w118172 _)]
    have w223204 : ∀ ω, v489398 p ι d (g.1.symm ω) = v489398 p ι d ω := fun ω =>
      w273362 fun l hl => w851228.2 (congrFun (hI.v308409.1 ω) ⟨_, w278090 l (hd' l hl)⟩)
    refine congrArg (w851296 W) (funext fun ω => ?_)
    have h₁ := congrFun hg ω
    simp only [w205776, Function.comp_apply, w964112, w246463] at h₁ ⊢
    rw [h₁, w223204]
  · obtain ⟨n, hn⟩ := (w081960 hφ).exists
    have hs : v804745 (Finset.Ico i n) φ := fun l hl => (lt_or_ge l i).elim (w096076 l) fun h =>
      hn l fun h' => hl (Finset.mem_Ico.2 ⟨h, Finset.mem_range.1 h'⟩)
    rintro g rfl
    rw [w616928 hφ.1 hs]
    exact w913850 _ φ g I hI
      (w629075 fun l hl => w278090 l (Finset.mem_Ico.1 hl).1)
omit hγ in
theorem v787995 (W : w630197 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → w328301,
    (∀ d, ∀ᶠ n in atTop, w205776 (g n) (v489398 p ι d) = v489398 p ι' d) ∧ ∀ γ, w485894 p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (w748276 W ι).F γ d) atTop (𝓝 ((w748276 W ι').F γ d)) := by
  have hB : ∀ n, (w036615.v114596 (v114596 p ι' (Finset.range n))).Is
      fun ω (α : Fin n) => v724479 p (ι' α) ω := fun n => by
      show Setoid.ker _ = w253013 (v114596 p ι' (Finset.range n))
      rw [← w787874]
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def, w538345, funext_iff]
      simp [Fin.forall_iff]
  choose g hg hneg using fun n => w375809 (W := W) (E := fun α ω => v724479 p (ι' α) ω) ι
    (w750216 v847862 (Fin.valEmbedding.trans ι')) (hB n)
  have lim : ∀ d, ∀ᶠ n in atTop, w205776 (g n) (v489398 p ι d) = v489398 p ι' d := fun d =>
    (w544547 d).mono fun n hn => (hg n d hn).trans (w322277 hn).symm
  refine ⟨g, lim, fun γ hγ d hd => ((w748276 W ι).w158826 (w748276 W ι') (w445385 g) 1 0
    (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1 d hd⟩
  · have hd : d ≠ 0 := fun h => hd (by simp [w509259, h])
    show Tendsto (fun n => g n • (w748276 W ι).F 1 d) atTop (𝓝 ((w748276 W ι').F 1 d))
    rw [w883282 hd, w883282 hd]
    refine tendsto_const_nhds.congr' ((lim d).mono fun n hn => ?_)
    beta_reduce
    rw [w700113 _ (w118172 d), hn]
  · show Tendsto (fun n => g n • (w748276 W ι).H 1 φ) atTop (𝓝 ((w748276 W ι').H 1 φ))
    refine tendsto_const_nhds.congr' ((w081960 hφ).mono fun n hn => ?_)
    beta_reduce
    rw [w616928 hφ.1 hn, w616928 hφ.1 hn, w687141, (hneg n).trans (one_smul _ _), w878558]
    congr 2
    funext ω d
    exact (congrFun ((hg n d.1 d.2.1).trans (w322277 d.2.1).symm) ω).symm
omit hγ in
theorem w387304 (W : w630197 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (w748276 W ι).m = (w748276 W ι').m := by
  obtain ⟨g, hg, -⟩ := v787995 W ι ι'
  obtain ⟨n, hn, h₀⟩ := ((eventually_all.2 fun v => hg (w924615 v)).and (hg (e p 0))).exists
  have move : ∀ x, x ≠ 0 → w205776 (g n) (v489398 p ι x) = v489398 p ι' x →
      (w748276 W ι').F 1 x = g n • (w748276 W ι).F 1 x := fun x h0 hx => by
    rw [w883282 h0, w883282 h0, w700113 _ (w118172 x), hx]
  have line : ∀ v, w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = w924615 v := fun v => by
    induction v using OnePoint.rec <;> rfl
  refine w052702.w652058 _ _ ?_ fun l => le_of_eq ?_
  · have h := (w748276 W ι').w418773 w735187 w735187 (v107074 0)
    rw [move _ (v107074 0) h₀, w446982, w052702.w418773 _ w735187 w735187 (v107074 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [Measure.real] using h)
  · simp only [w052702.w822224, line, w225675]
    rw [← _root_.dist_smul (g n) _ 0, w834850, w862898]
    simp only [move _ (w888454 _) (hn _), smul_comm (g n) l]
theorem w232464 (ι ι' : ℕ ↪ ℕ) {d : v954643 p} (hd : d ≠ 0) :
    (w748276 W ι').F γ d = w963006 (v489398 p ι (e p 0)) ((w748276 W ι).F γ (e p 0)) (v489398 p ι' d) := by
  obtain ⟨h, rfl⟩ := w720893 hd
  obtain ⟨g, hg, lim⟩ := v787995 W ι ι'
  have fix := w708093 (W := W) (ι := ι) hγ (v107074 0)
  obtain ⟨n, hn⟩ := (hg (e p 0)).exists
  have eq : (w748276 W ι').F γ (e p 0) = g n • (w748276 W ι).F γ (e p 0) := by
    refine tendsto_nhds_unique (lim γ hγ _ (v107074 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg (e p 0)] with m hm
    rw [← w470654 fix, ← w470654 fix, hm, hn]
  rw [← w556733 h (e p 0), ← hn, ← w975688 hγ h (v107074 0), eq, smul_smul]
  exact (w470654 fix _).symm
end w191077

end w357961.w534253.w357961.w080701
