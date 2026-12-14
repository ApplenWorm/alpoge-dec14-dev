module

public import P.M30314

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)
namespace v873289
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, w485894 p (β α))
  {E : Option σ → w131897 → ZMod p} (hE : w369767 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def w449980 (β : σ → ℝ → ℝ≥0) (E : Option σ → w131897 → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  w560912.w848562 (D.w173384 γ (E none)) (D.w228578 β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem w467455 : v050344 (fun ω α => E (some α) ω) (D.w228578 β fun α => E (some α)) :=
  D.w298725 hβ (hE.v182645 (Option.some_injective σ))

omit [W.IsDense] in
theorem w123675 (hγ : w485894 p γ) {E' : Option σ → w131897 → ZMod p} (w745764 : w369767 fun ω o => E' o ω) :
    D.w449980 β E a γ = D.w449980 β E' a γ := by
  obtain ⟨g, hg⟩ := hE.w855205 w745764
  rw [w449980, ← w623208 g, D.eqv γ hγ g _ (hE.v122109 none), D.w979108 g hβ (hE.v182645 (Option.some_injective σ))]
  simp only [hg, w449980]

private theorem w885180 (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : w560912.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.w173384 γ (E none)) ∧ Φ.Rep f' (D.w173384 γ' (E none)) ∧ Φ.Rep g (D.w228578 β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.w079459 hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), w464872 _ fun α => rep (.inr α)⟩

theorem w506215 (hγ : w485894 p γ) (c : ℝ≥0) : D.w449980 β E a (c • γ) = c ^ 2 * D.w449980 β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, w785338, -, w510753⟩ := D.w885180 hβ hE hγ hγ
  rw [w449980, D.smul hγ (hE.v122109 none), w560912.Flat.w981332 w785338 w510753, w449980]

theorem w413491 (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    |√(D.w449980 β E a γ) - √(D.w449980 β E a γ')| ≤ dist (D.w173384 γ (E none)) (D.w173384 γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, w785338, w404624, w510753⟩ := D.w885180 hβ hE hγ hγ'
  exact w560912.Flat.w016690 w785338 w404624 w510753 a

theorem w600804 (hγ : w485894 p γ) (hγ' : w485894 p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.w449980 β E a (γ + γ') = D.w449980 β E a γ + D.w449980 β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, w785338, w404624, w510753⟩ := D.w885180 hβ hE hγ hγ'
  have w433116 := D.w467455 hβ hE
  rw [w449980, D.add hγ hγ' (hE.v122109 none)]
  refine D.w093681 hγ (hE.v122109 none) hE.1 (D.w858387 hγ' hE none)
    (w433116.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.w939551 hγ hE (fun α => Option.some_ne_none α) w433116) w785338 w404624 w510753 a
  simp only [D.w360990 hγ hγ' (hE.v122109 none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem w747680 : D.w449980 β E a 1 = val ((D.w228578 β fun α => E (some α)).step a) * Real.log p := by
  rw [w449980, D.one _ (hE.v122109 none),
    w560912.w670866 (w475391 (hE.w589678 fun α => Option.some_ne_none α) (D.w467455 hβ hE)),
    w761826 (hE.v122109 none).1, (hE.v122109 none).H, ZMod.card]

private abbrev w890035 (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem w925894 (hγ : w485894 p γ) : D.w449980 β E a (γ ∘ w645499 p √2) = D.w449980 β E a γ := by
  have hr : w485894 p (γ ∘ w645499 p √2) := hγ.w645499 (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', w745764⟩ := w229916 p (Σ o, Fin (w890035 σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.v440608 (w890035 σ) (by rintro (_ | _) <;> simp) hE w745764
  let i : Fin 2 → Option σ → Σ o, Fin (w890035 σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have w405995 := fun l => w745764.v182645 (hi l)
  set y := D.w228578 β fun α => E' ⟨some α, 0⟩ with hy
  have w971534 : v050344 (fun ω α => E' ⟨some α, 0⟩ ω) y := D.w467455 hβ (w405995 0)
  have transfer : D.w449980 β E a γ = w560912.w848562 ((NNReal.sqrt 2)⁻¹ • w381257 Finset.univ fun l : Fin 2 =>
      D.w173384 (γ ∘ w645499 p √2) (E' ⟨none, l⟩)) y a := by
    have left : w322504.w842033 φ hφ (w381257 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.w228578 β fun α => E (some α) := by
      rw [w297091]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : w322504.w842033 ψ hψ (w381257 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [w297091]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [w381257] using D.w969973 (hβ α) (w745764.v122109 _) (q := 1) (n := 0) rfl
    rw [w449980, ← (hx none ⟨γ, hγ⟩).1, ← left, w312190, ← w312190 ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.w079459 w745764 id (fun j => j.1.elim (γ ∘ w645499 p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := w464872 _ fun α => rep ⟨some α, 0⟩
  have w949345 : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.w173384 (γ ∘ w645499 p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := w949345 0
  have r₁ := w949345 1
  have w841512 := w464872 Finset.univ w949345
  have two : (w381257 Finset.univ fun l : Fin 2 => D.w173384 (γ ∘ w645499 p √2) (E' ⟨none, l⟩)) =
      D.w173384 (γ ∘ w645499 p √2) (E' ⟨none, 0⟩) ⊞₂ D.w173384 (γ ∘ w645499 p √2) (E' ⟨none, 1⟩) :=
    w560912.Flat.v633342 (by simpa only [Fin.sum_univ_two] using w841512) (Φ.add r₀ r₁)
  have w775305 : w530770 (D.w173384 (γ ∘ w645499 p √2) (E' ⟨none, 0⟩)) (D.w173384 (γ ∘ w645499 p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.w939551 hr w745764 (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).v062926 (w745764.v122109 _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, w560912.Flat.w981332 (Φ.add r₀ r₁) ry, D.w093681 hr (w745764.v122109 _) w745764.1 (D.w858387 hr w745764 _)
    (w971534.mono fun _ _ e => funext fun α => congrFun e _) w775305 (D.w939551 hr w745764 (by simp) w971534) r₀ r₁ ry]
  have e₀ := D.w123675 hβ hE a hr (w405995 0)
  have e₁ := D.w123675 hβ hE a hr (w405995 1)
  change _ = _ * (D.w449980 β (fun o => E' (i 0 o)) a _ + D.w449980 β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem w944852 {I : Set ℝ} (hI : MeasurableSet I) :
    w225675 (D.w173384 (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have w740982 : w485894 p (I.indicator 1) := (w485894.const 1).v371112 hI
  rw [← w206583, D.w360990 w740982 w740982 (hE.v122109 none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem w362801 (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.w449980 β E a (I.indicator 1) = val ((D.w228578 β fun α => E (some α)).step a) * D.m.real I := by
  have := D.w894893
  have w740982 : ∀ {I : Set ℝ}, MeasurableSet I → w485894 p (I.indicator 1) := (w485894.const 1).v371112
  have le : ∀ I, MeasurableSet I → D.w449980 β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (w560912.w928803 _ _ _).trans_eq (D.w944852 hE hI)
  obtain ⟨ν, _, hν⟩ := w247268 D.m (fun I => D.w449980 β E a (I.indicator 1))
    (fun _ _ => w560912.w444812 _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.w600804 hβ hE a (w740982 hI) (w740982 hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.w747680 hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.w228578 β fun α => E (some α)).step a) = s := ⟨⟨_, w694147.w919790 _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.w122488)) measureReal_nonneg)
  have inv : ν.map (w645499 p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (w119225 _) hI, hν _ (w119225 _ hI), hν _ hI,
      ← D.w925894 hβ hE a (w740982 hI)]
    rfl)
  have eq := w810512 hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (w119225 _).aemeasurable, inv])
  rw [D.w288990 hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem w539089 (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.w449980 β E a f = val ((D.w228578 β fun α => E (some α)).step a) * w225675 (D.w173384 f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have w740982 : w485894 p (I.indicator 1) := (w485894.const 1).v371112 hI
    rw [e, D.w506215 hβ hE a w740982, D.smul w740982 (hE.v122109 none), w889675, mul_pow, D.w944852 hE hI,
      D.w362801 hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : w485894 p f := w366025 f
    have w605533 : w485894 p g := w366025 g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.w600804 hβ hE a pf w605533 zero, hf, hg, D.add pf w605533 (hE.v122109 none), w909958,
      D.w360990 pf w605533 (hE.v122109 none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem w728205 (hp : 3 ≤ p) (hγ : w485894 p γ) :
    D.w449980 β E a γ = val ((D.w228578 β fun α => E (some α)).step a) * w225675 (D.w173384 γ (E none)) ^ 2 := by
  have := D.w894893
  obtain ⟨f, hf⟩ := hγ.w544966 D.w122488
  have w305471 : Tendsto (fun n => dist (D.w173384 (f n) (E none)) (D.w173384 γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.w375710 (w366025 _) hγ (hE.v122109 none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have w578758 : Tendsto (fun n => √(D.w449980 β E a (f n))) atTop (𝓝 √(D.w449980 β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.w413491 hβ hE a (w366025 _) hγ) w305471)
  have w935229 := ((((tendsto_iff_dist_tendsto_zero.2 w305471).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.w228578 β fun α => E (some α)).step a))).sqrt
  simp only [D.w539089 hβ hE a hp] at w578758
  exact (Real.sqrt_inj (w560912.w444812 _ _ _) (mul_nonneg (w694147.w919790 _) (sq_nonneg _))).1
    (tendsto_nhds_unique w578758 w935229)
end v873289

end w357961.w080701
