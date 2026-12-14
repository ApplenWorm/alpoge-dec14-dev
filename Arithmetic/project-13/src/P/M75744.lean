module

public import P.M18189

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w080701
open w903466 v767560
namespace w191077
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {ι ι' : ℕ ↪ ℕ}

theorem w322277 {n : ℕ} {d : v954643 p} (hd : w509259 p n d) :
    v489398 p ι d = fun ω => ∑ α : Fin n, d α * v724479 p (ι α) ω := funext fun ω => by
  rw [v489398, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem w544547 (d : v954643 p) : ∀ᶠ n in atTop, w509259 p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem w629075 {s : Finset ℕ} {I : Finset v642603} (h : ∀ l ∈ s, v558972 p (ι l) ∉ I) :
    Disjoint (v114596 p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem w885452 (ι : ℕ ↪ ℕ) (I : Finset v642603) : ∀ᶠ l in atTop, v558972 p (ι l) ∉ I := by
  have inj : Function.Injective fun l => v558972 p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem w375809 (ι : ℕ ↪ ℕ) {n : ℕ} {B : w036615} {E : Fin n → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ g : w328301,
      (∀ d, w509259 p n d → w205776 g (v489398 p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • w457746 W (v114596 p ι (Finset.range n)) = B.v480196 W := by
  obtain ⟨g, hg, w511153⟩ := w036615.w117881 v847862 hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [w322277 hd, ← hg]
    rfl
  · rw [← w036615.w787614 w511153, w036615.v480196]
    congr 2
    ext m
    simp [v114596, Fin.exists_iff]

theorem w720893 {d : v954643 p} (hd : d ≠ 0) : ∃ g : w921064 p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : w042895 p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨w864331 p 0 + w864331 p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, w864331, this],
        by simpa [w864331, h] using hl⟩
      simp [e, w864331, hn.ne, hn.ne_zero.symm]
    · exact ⟨w864331 p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, w864331, hn.ne], by simp [e, w864331], h⟩
  let f : v954643 p →ₗ[ZMod p] v954643 p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : v954643 p →ₗ[ZMod p] v954643 p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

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
theorem w883282 {d : v954643 p} (hd : d ≠ 0) : (w748276 W ι).F 1 d = w851296 W (v489398 p ι d) := (w748276 W ι).w029412 hd
theorem w616928 {φ : w042895 p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : v804745 s φ) :
    (w748276 W ι).H 1 φ = w878558 W ι s φ := ((w748276 W ι).w000454 (hs.w605775 h₀)).trans (w236776 hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ)
include hγ
theorem w975688 (g : w921064 p) {d : v954643 p} (hd : d ≠ 0) : w876644 ι g • (w748276 W ι).F γ d = (w748276 W ι).F γ (g.1 d) := by
  rw [w052702.F, w052702.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((w748276 W ι).B.w740982 ⟨γ, hγ⟩).w062493 g d hd

theorem w708093 {d₀ : v954643 p} (h₀ : d₀ ≠ 0) : v050344 (v489398 p ι d₀) ((w748276 W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, w278090⟩ :=
    ((w544547 d₀).and (eventually_forall_ge_atTop.2 (w885452 (p := p) ι I))).exists
  refine (w748276 W ι).w156536 (w747817 {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ w096076 => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : w205776 g (v489398 p ι d) = v489398 p ι d :=
      Renaming.w238273 hI (w629075 fun l mem => w278090 l (hl l mem)).symm (w486403 subset_rfl)
    rw [w883282 ne]
    refine w866599 (w118172 _) g (funext fun ω => ?_)
    simp only [w964112, w246463]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (w081960 hφ).exists
    have w694196 : v804745 (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (w096076 l) fun h => hn l (by simpa [h] using hl)
    rw [w616928 hφ.1 w694196]
    exact w913850 _ φ g I hI (w629075 fun l hl => w278090 l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem v787995 (W : w630197 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → w328301,
    (∀ d, ∀ᶠ n in atTop, w205776 (g n) (v489398 p ι d) = v489398 p ι' d) ∧ ∀ γ, w485894 p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (w748276 W ι).F γ d) atTop (𝓝 ((w748276 W ι').F γ d)) := by
  choose g hg neg using fun n =>
    w375809 (W := W) ι (w750216 v847862 (Fin.valEmbedding.trans ι')) (w216583 ι' (v847862 (p := p)) n)
  have carry : ∀ n d, w509259 p n d → w205776 (g n) (v489398 p ι d) = v489398 p ι' d := fun n d hd =>
    (hg n d hd).trans (w322277 hd).symm
  refine ⟨g, fun d => (w544547 d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((w748276 W ι).w158826 (w748276 W ι') (w445385 g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, w509259])
    refine tendsto_const_nhds.congr' ((w544547 d).mono fun n hn => ?_)
    exact (w883282 h₀).trans (by simp only [w883282 h₀, w700113 _ (w118172 d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((w081960 hφ).mono fun n hn => ?_)
    refine (w616928 hφ.1 hn).trans ?_
    have : w205776 (g n) (w382262 ι (hyp (Finset.range n) φ)) = w382262 ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [w616928 hφ.1 hn, w687141, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem w387304 (W : w630197 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (w748276 W ι).m = (w748276 W ι').m := by
  obtain ⟨g, -, lim⟩ := v787995 W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have w740982 := (w735187 (p := p)).v371112 hI
  have w118672 := (w491093.tendsto _).comp ((lim _ w740982 _ h₀).prodMk_nhds (lim 1 w735187 _ h₀))
  have mass : ∀ ι, w530770 ((w748276 W ι).F (I.indicator 1) (e p 0)) ((w748276 W ι).F 1 (e p 0)) = (w748276 W ι).m.real I :=
    fun ι => by
      rw [w052702.w418773 _ w740982 w735187 h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, w446982, mass] at w118672
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds w118672)

theorem w232464 (ι ι' : ℕ ↪ ℕ) {d : v954643 p} (hd : d ≠ 0) :
    (w748276 W ι').F γ d = w963006 (v489398 p ι (e p 0)) ((w748276 W ι).F γ (e p 0)) (v489398 p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := w708093 (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := w720893 hd
  obtain ⟨g, carry, lim⟩ := v787995 W ι ι'
  rw [← w975688 hγ h h₀, ← w556733, ← (w621449 (w651216 h₀) fix).1 _ _ (w651216 h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, w470654 fix]
end w191077

end w357961.w080701
