module

public import P.M08107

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

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)

namespace v873289

variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, w485894 p (β α))
  {E : Option σ → w131897 → ZMod p} (hE : w369767 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def w449980 (β : σ → ℝ → ℝ≥0) (E : Option σ → w131897 → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  w560912.w848562 (D.w173384 γ (E none)) (D.w228578 β fun α => E (some α)) a

private lemma w237308 {E : Option σ → w131897 → ZMod p}
    (hE : w369767 fun ω o => E o ω) : w369767 fun ω α => E (some α) ω :=
  w369767.v182645 hE (Option.some_injective σ)

private lemma w467455 (D : v873289 W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, w485894 p (β α)) {E : Option σ → w131897 → ZMod p}
    (hE : w369767 fun ω o => E o ω) :
    v050344 (fun ω o => E o ω) (D.w228578 β fun α => E (some α)) :=
  v050344.mono (v873289.w298725 D hβ (w237308 hE))
    fun _ _ hω => funext fun α => congrFun hω (some α)

private lemma w885180 (D : v873289 W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, w485894 p (β α)) {E : Option σ → w131897 → ZMod p}
    (hE : w369767 fun ω o => E o ω) {γ γ' : ℝ → NNReal} (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    ∃ (ν : Measure (Option (Option σ) → ℝ)) (_ : IsFiniteMeasure ν)
      (Φ : w560912.Flat (W.M.Sub Unit) ν) (f f' g : (Option (Option σ) → ℝ) → ℝ),
      Φ.Rep f (D.w173384 γ (E none)) ∧ Φ.Rep f' (D.w173384 γ' (E none)) ∧
        Φ.Rep g (D.w228578 β fun α => E (some α)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := v873289.w079459 D hE
    (J := Option (Option σ))
    (fun j => j.elim none id) (fun j => j.elim γ' fun o => o.elim γ β)
    (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, hν, Φ, fun ω => ω (some none), fun ω => ω none, fun ω => ∑ α, ω (some (some α)),
    hΦ (some none), hΦ none, w464872 Finset.univ fun α => hΦ (some (some α))⟩

private lemma w178893 {I : Set ℝ} (hI : MeasurableSet I) : w485894 p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma w944852 (D : v873289 W)
    {e : w131897 → ZMod p} (he : w369767 e) {I : Set ℝ} (hI : MeasurableSet I) :
    w903466.w225675 (D.w173384 (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← w903466.w206583, v873289.w360990 D (w178893 hI)
    (w178893 hI) he]
  have hsq : ∀ μ, ((I.indicator 1 μ : NNReal) : ℝ) * (I.indicator 1 μ : NNReal) =
      I.indicator (1 : ℝ → ℝ) μ := by
    intro μ
    by_cases hμ : μ ∈ I <;> simp [hμ]
  simp_rw [hsq]
  exact integral_indicator_one hI

include hβ hE

omit [W.IsDense] in
theorem w123675 (hγ : w485894 p γ) {E' : Option σ → w131897 → ZMod p} (w745764 : w369767 fun ω o => E' o ω) :
    D.w449980 β E a γ = D.w449980 β E' a γ := by
  obtain ⟨g, hg⟩ := w369767.w855205 hE w745764
  have hb : g • D.w173384 γ (E none) = D.w173384 γ (E' none) := by
    rw [D.eqv γ hγ g _ (w369767.v122109 hE none), hg]
  have hr : g • D.w228578 β (fun α => E (some α)) = D.w228578 β fun α => E' (some α) := by
    rw [v873289.w979108 D g hβ (w237308 hE)]
    simp only [hg]
  show w560912.w848562 _ _ a = w560912.w848562 _ _ a
  rw [← hb, ← hr, w623208]

theorem w506215 (hγ : w485894 p γ) (c : ℝ≥0) : D.w449980 β E a (c • γ) = c ^ 2 * D.w449980 β E a γ := by
  obtain ⟨ν, hν, Φ, f, -, g, hf, -, hg⟩ := w885180 D hβ hE hγ hγ
  show w560912.w848562 _ _ a = _ * w560912.w848562 _ _ a
  rw [v873289.smul D hγ (w369767.v122109 hE none)]
  exact w560912.Flat.w981332 hf hg c a

theorem w413491 (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    |√(D.w449980 β E a γ) - √(D.w449980 β E a γ')| ≤ dist (D.w173384 γ (E none)) (D.w173384 γ' (E none)) := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := w885180 D hβ hE hγ hγ'
  exact w560912.Flat.w016690 hf hf' hg a

theorem w600804 (hγ : w485894 p γ) (hγ' : w485894 p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.w449980 β E a (γ + γ') = D.w449980 β E a γ + D.w449980 β E a γ' := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := w885180 D hβ hE hγ hγ'
  have he := w369767.v122109 hE none
  have hz := v873289.w298725 D hβ (w237308 hE)
  have hip : w903466.w530770 (D.w173384 γ (E none)) (D.w173384 γ' (E none)) = 0 := by
    rw [v873289.w360990 D hγ hγ' he]
    simp [← NNReal.coe_mul, h]
  have w808304 : w903466.w530770 (D.w173384 γ (E none)) (D.w228578 β fun α => E (some α)) = 0 :=
    v873289.w939551 D hγ hE (i := some) (fun t => Option.some_ne_none t) hz
  show w560912.w848562 _ _ a = w560912.w848562 _ _ a + w560912.w848562 _ _ a
  rw [v873289.add D hγ hγ' he]
  exact v873289.w093681 D hγ he hE.1
    (v873289.w858387 D hγ' hE none) (w467455 D hβ hE) hip w808304 hf hf' hg a

theorem w747680 : D.w449980 β E a 1 = val ((D.w228578 β fun α => E (some α)).step a) * Real.log p := by
  have he := w369767.v122109 hE none
  have hind := w369767.w589678 hE (a := none) (i := some)
    fun t => Option.some_ne_none t
  have hz := v873289.w298725 D hβ (w237308 hE)
  show w560912.w848562 _ _ a = _
  rw [D.one _ he, w560912.w670866 (w475391 hind hz) a,
    w761826 he.1, w369767.H he, ZMod.card]

private abbrev w890035 (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem w925894 (hγ : w485894 p γ) : D.w449980 β E a (γ ∘ w645499 p √2) = D.w449980 β E a γ := by
  let q : Option σ → ℕ := fun o => o.elim 2 fun _ => 1
  have hq : ∀ o, 0 < q o := by rintro (_ | _) <;> simp [q]
  obtain ⟨E', w745764⟩ := w229916 p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := v873289.v440608 D q hq hE w745764
  have h2 : (√2 : ℝ) = √((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  set w594109 := γ ∘ w645499 p √((2 : ℕ) : ℝ)
  have w632602 : w485894 p w594109 := w485894.w645499 hγ (Real.sqrt_pos.2 (by norm_num))
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o =>
    o.elim ⟨none, l⟩ fun α => ⟨some α, ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := by
    intro l
    rintro (_ | α) (_ | α') hh
    · rfl
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact congrArg some (Option.some.inj (congrArg Sigma.fst hh))
  let b : Fin 2 → W.M.F := fun l => D.w173384 w594109 (E' (i l none))
  let y : W.M.F := D.w228578 β fun α => E' (i 0 (some α))
  have w952469 : ∀ l, w369767 fun ω o => E' (i l o) ω := fun l => w369767.v182645 w745764 (hi l)
  have hbx : D.w173384 γ (E none) = w322504.w842033 φ hφ (x (none, ⟨γ, hγ⟩)) := (hx none ⟨γ, hγ⟩).1.symm
  have hrx : (D.w228578 β fun α => E (some α)) =
      w322504.w842033 φ hφ (w381257 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) := by
    rw [w297091]
    exact congrArg _ <| funext fun α => (hx (some α) ⟨β α, hβ α⟩).1.symm
  have w080484 : w322504.w842033 ψ hψ (x (none, ⟨γ, hγ⟩)) =
      (NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ • w381257 (Finset.univ : Finset (Fin 2)) b :=
    (hx none ⟨γ, hγ⟩).2
  have w583250 : w322504.w842033 ψ hψ (w381257 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [w297091]
    refine congrArg (w381257 Finset.univ) (funext fun α => ?_)
    have hs : NNReal.sqrt ((q (some α) : ℕ) : NNReal) = 1 := by simp [q]
    have w313712 : (Finset.univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun l _ => Fin.ext (by
        have := l.2
        simp only [q, Option.elim_some] at this
        simp only
        omega)⟩
    rw [(hx (some α) ⟨β α, hβ α⟩).2, hs, inv_one, one_smul, w313712]
    simp only [w381257, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [w661912, w305512]
    exact v873289.w969973 D (hβ α) (w369767.v122109 w745764 _) (q := q (some α)) (n := 0)
      (by simp [q])
  obtain ⟨ν, hν, Φ, hΦ⟩ := v873289.w079459 D w745764 (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l => i l none) fun α => i 0 (some α)) (Sum.elim (fun _ => w594109) β)
    (by rintro (_ | α); exacts [w632602, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω => ω (Sum.inl l)) (b l) := fun l => hΦ (Sum.inl l)
  have hy : Φ.Rep (fun ω => ∑ α, ω (Sum.inr α)) y := w464872 Finset.univ fun α => hΦ (Sum.inr α)
  have hB : w381257 Finset.univ b = w903466.box (b 0) (b 1) := by
    have := w464872 Finset.univ hb
    simp only [Fin.sum_univ_two] at this
    exact w560912.Flat.v633342 this (Φ.add (hb 0) (hb 1))
  have w736036 : v050344 (fun ω (_ : Unit) => E' (i 1 none) ω) (b 1) :=
    v050344.mono (Eqv.v062926 (D.eqv w594109 w632602) (w369767.v122109 w745764 _))
      fun _ _ hω => congrFun hω ()
  have w972530 : v050344 (fun ω α => E' (i 0 (some α)) ω) y :=
    v873289.w298725 D hβ (w369767.v182645 w745764 fun α α' hh => Option.some.inj (hi 0 hh))
  have hip : w903466.w530770 (b 0) (b 1) = 0 :=
    v873289.w939551 D w632602 w745764 (i := fun _ : Unit => i 1 none)
      (fun _ hh => absurd (congrArg (fun s => s.2.val) hh) (by simp [i])) w736036
  have w808304 : w903466.w530770 (b 0) y = 0 :=
    v873289.w939551 D w632602 w745764 (i := fun α => i 0 (some α))
      (fun _ hh => by have := congrArg Sigma.fst hh; simp [i] at this) w972530
  have hsplit : w560912.w848562 (w903466.box (b 0) (b 1)) y a = w560912.w848562 (b 0) y a + w560912.w848562 (b 1) y a :=
    v873289.w093681 D w632602 (w369767.v122109 w745764 _) w745764.1
      (v873289.w858387 D w632602 w745764 _)
      (v050344.mono w972530 fun _ _ hω => funext fun α => congrFun hω _)
      hip w808304 (hb 0) (hb 1) hy a
  have hconj : ∀ l, w560912.w848562 (b l) y a = D.w449980 β E a w594109 := by
    intro l
    rw [← w123675 D hβ (w952469 l) a w632602 hE]
    rfl
  show _ = w560912.w848562 _ _ a
  rw [hbx, hrx, w312190, ← w312190 ψ hψ, w080484, w583250, hB,
    w560912.Flat.w981332 (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj]
  have hc : (((NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ : NNReal) : ℝ) ^ 2 = 1 / 2 := by
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hc]
  ring

theorem w362801 (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.w449980 β E a (I.indicator 1) = val ((D.w228578 β fun α => E (some α)).step a) * D.m.real I := by
  have he := w369767.v122109 hE none
  have := v873289.w894893 D
  set s := val ((D.w228578 β fun α => E (some α)).step a)
  obtain ⟨ν, hν, w928787⟩ := w247268 D.m (fun J => D.w449980 β E a (J.indicator 1))
    (fun _ _ => w560912.w444812 _ _ _)
    (fun _ w513829 => (w560912.w928803 _ _ _).trans (w944852 D he w513829).le)
    (fun J J' w513829 hJ' hd => by
      rw [Set.indicator_union_of_disjoint hd]
      refine w600804 D hβ hE a (w178893 w513829) (w178893 hJ') fun μ => ?_
      by_cases hμ : μ ∈ J
      · simp [hμ, Set.disjoint_left.1 hd hμ]
      · simp [hμ])
  have huniv : ν.real Set.univ = s * Real.log p := by
    rw [w928787 _ MeasurableSet.univ, Set.indicator_univ]
    exact w747680 D hβ hE a
  rw [← w928787 I hI, v873289.w288990 D hp]
  have w463900 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, zero_mul] at huniv ⊢
    exact le_antisymm (huniv ▸ measureReal_mono (Set.subset_univ I)) measureReal_nonneg
  have hs : 0 < s := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
    · exact h1
  have hsupp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
    have w513829 : MeasurableSet (Set.Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hle := (w928787 _ w513829).trans_le ((w560912.w928803 _ _ _).trans (w944852 D he w513829).le)
    have hm0 : D.m.real (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
      simp [measureReal_def, v873289.w122488 D]
    rw [hm0] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm hle measureReal_nonneg)
  have w836948 : Measure.map (w645499 p √2) ν = ν := by
    refine Measure.ext fun J w513829 => ?_
    have hJ' : MeasurableSet (w645499 p √2 ⁻¹' J) := w119225 _ w513829
    rw [Measure.map_apply (w119225 (p := p) _) w513829, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ν _) (measure_ne_top ν _)]
    change ν.real _ = ν.real _
    rw [w928787 _ hJ', w928787 _ w513829]
    have hind : (w645499 p √2 ⁻¹' J).indicator (1 : ℝ → NNReal) = J.indicator 1 ∘ w645499 p √2 := by
      funext μ
      by_cases hμ : w645499 p √2 μ ∈ J <;> simp [hμ]
    rw [hind]
    exact w925894 D hβ hE a (w178893 w513829)
  set c : NNReal := (Real.toNNReal s)⁻¹
  have hc : (c : ℝ) = s⁻¹ := by simp [c, hs.le]
  have w688553 : ∀ J, (c • ν).real J = s⁻¹ * ν.real J := fun J => by
    simp [measureReal_def, hc]
  have w260099 := w810512 hp (c • ν)
    (by simp [hsupp])
    (by rw [w688553, huniv]; field_simp)
    (by rw [Measure.map_smul, w836948]; exact (w119225 (p := p) _).aemeasurable)
  rw [← w260099, w688553]
  field_simp

private lemma w539089 (hp : 3 ≤ p) (f : SimpleFunc ℝ NNReal) :
    D.w449980 β E a f =
      val ((D.w228578 β fun α => E (some α)).step a) * w903466.w225675 (D.w173384 f (E none)) ^ 2 := by
  have he := w369767.v122109 hE none
  refine SimpleFunc.induction (fun c {I} hI => ?_) (fun f g hdis hf hg => ?_) f
  · have hpc : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • I.indicator 1 := by
      funext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    rw [hpc, w506215 D hβ hE a (w178893 hI) c, w362801 D hβ hE a hp hI,
      v873289.smul D (w178893 hI) he, w903466.w889675, mul_pow,
      w944852 D he hI]
    ring
  · have hfg : ∀ μ, f μ * g μ = 0 := by
      intro μ
      by_cases hfμ : f μ = 0
      · simp [hfμ]
      · have w304165 := Set.disjoint_left.1 hdis (Function.mem_support.2 hfμ)
        simp only [Function.mem_support, not_not] at w304165
        simp [w304165]
    have hip : w903466.w530770 (D.w173384 f (E none)) (D.w173384 g (E none)) = 0 := by
      rw [v873289.w360990 D (w366025 f) (w366025 g) he]
      simp [← NNReal.coe_mul, hfg]
    rw [SimpleFunc.coe_add, w600804 D hβ hE a (w366025 f) (w366025 g) hfg,
      hf, hg, v873289.add D (w366025 f) (w366025 g) he,
      w903466.w909958, hip]
    ring

theorem w728205 (hp : 3 ≤ p) (hγ : w485894 p γ) :
    D.w449980 β E a γ = val ((D.w228578 β fun α => E (some α)).step a) * w225675 (D.w173384 γ (E none)) ^ 2 := by
  have he := w369767.v122109 hE none
  have := v873289.w894893 D
  set s := val ((D.w228578 β fun α => E (some α)).step a)
  have hs : 0 ≤ s := by
    have h1 := w747680 D hβ hE a
    have h2 : 0 ≤ D.w449980 β E a 1 := w560912.w444812 _ _ _
    have w463900 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 w463900
  obtain ⟨f, hf⟩ := w485894.w544966 hγ
    (v873289.w122488 D)
  set b := D.w173384 γ (E none)
  have hd : Filter.Tendsto (fun n => dist (D.w173384 (f n) (E none)) b) Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hf
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← v873289.w375710 D (w366025 (f n)) hγ he,
      Real.sqrt_sq dist_nonneg]
  have hu : Filter.Tendsto (fun n => √(D.w449980 β E a (f n))) Filter.atTop
      (nhds √(D.w449980 β E a γ)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hd)
    rw [Real.norm_eq_abs]
    exact w413491 D hβ hE a (w366025 (f n)) hγ
  have w573381 : Filter.Tendsto (fun n => √(D.w449980 β E a (f n))) Filter.atTop
      (nhds (√s * w903466.w225675 b)) := by
    have hmul := hd.const_mul √s
    rw [mul_zero] at hmul
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hmul)
    rw [w539089 D hβ hE a hp (f n), Real.sqrt_mul hs, Real.sqrt_sq (w903466.w603083 _),
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ 0) (Real.sqrt_nonneg s)
  have hlim := tendsto_nhds_unique hu w573381
  have h0 : 0 ≤ D.w449980 β E a γ := w560912.w444812 _ _ _
  rw [← Real.sq_sqrt h0, hlim, mul_pow, Real.sq_sqrt hs]

end v873289

end w357961.w534253.w357961.w080701
