import P.M55273

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w374723
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma w557297 (U : w166840 X n) : U.v372544 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma w568374 {d : ℕ} {y : X → v506607 d} (hy : Continuous y) : w738314 y (id : X → X) := by
  refine ⟨⟨v506607 d, id, 1, one_pos, fun ξ _ => ?_, fun ξ _ => by simp⟩, y, hy, fun _ => rfl,
    fun a b h => (Prod.ext_iff.1 h).1⟩
  have : Subsingleton (id ⁻¹' {ξ} : Set (v506607 d)) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ ξ, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨ξ, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma w105894 (U : w166840 X n) (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => w142498 (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma w402007 {ι : Type} [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (v728589 s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

private lemma w663163 {d : ℕ} (v : v506607 (d + 2)) (w573381 : v 1 = 1) : 1 ≤ w142498 v := by
  have h := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ (1 : Fin (d + 2)))
  show 1 ≤ ∑ i, ‖v i‖ ^ 2
  simpa [w573381] using h

private lemma w160305 (U : w166840 X n) {φ φ' : X → ℝ} (hφ : ∀ x ∈ U.Ω, φ x ≤ φ' x) {f : X → ℂ}
    (hf : f ∈ U.v832321 φ) : f ∈ U.v832321 φ' := by
  obtain ⟨w499379, zero, C, hC⟩ := hf
  refine ⟨w499379, zero, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (φ' x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hφ x hx)) (le_max_right _ _)

private lemma w481089 (U : w166840 X n) {φ φ' : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.v832321 φ) (hg : g ∈ U.v832321 φ') :
    f * g ∈ U.v832321 (φ + φ') := by
  obtain ⟨w499379, zero, C, hC⟩ := hf
  obtain ⟨w411020, zero', C', hC'⟩ := hg
  refine ⟨fun O σ hσ => (w499379 O σ hσ).mul (w411020 O σ hσ), fun x hx => by simp [zero x hx], C * C', fun x hx => ?_⟩
  have h₁ := hC x hx
  have h₂ := hC' x hx
  calc ‖(f * g) x‖ ^ 2 = ‖f x‖ ^ 2 * ‖g x‖ ^ 2 := by simp [mul_pow]
    _ ≤ (C * Real.exp (φ x)) * (C' * Real.exp (φ' x)) :=
      mul_le_mul h₁ h₂ (by positivity) ((sq_nonneg _).trans h₁)
    _ = C * C' * Real.exp ((φ + φ') x) := by simp only [Pi.add_apply, Real.exp_add]; ring

private lemma w502353 (U : w166840 X n) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.v832321 φ) :
    ∀ m : ℕ, 0 < m → f ^ m ∈ U.v832321 ((m : ℝ) • φ) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using hf
    · rw [pow_succ]
      refine w160305 U (fun x _ => le_of_eq ?_) (w481089 U (ih hm') hf)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

theorem w935046 : w127923 := by
  intro w727006 adjoint n d e X _ U y κ b hU hy hb hκ hpos hψ j
  have w793227 := w727006.w793227 n X U hU.1
  have w774950 : ∀ x, 0 ≤ v034202 y x := fun x => Real.log_nonneg (w663163 (y x) ((hy.2.1 x).2.2))
  have w363611 : Continuous (v034202 y) := by
    have : Continuous fun x => w142498 (y x) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2
    exact this.log fun x => (zero_lt_one.trans_le (w663163 (y x) ((hy.2.1 x).2.2))).ne'
  have w827205 : ContinuousOn κ U.Ω := by
    obtain ⟨c, r, W, hW, hWx⟩ := hκ.free
    have hsq : ContinuousOn (v728589 W) U.Ω := w402007 fun i => w793227.2.2.2.2.2.1 _ (hW i).1
    have h' : ContinuousOn (fun x => Real.log (v728589 W x) - (c : ℝ) * U.α x) U.Ω :=
      (hsq.log fun x hx => (hWx x hx).1.ne').sub (continuousOn_const.mul (w105894 U w793227.1))
    refine h'.congr fun x hx => ?_
    have := (hWx x hx).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set M : ℕ := j + n + 2 with hM
  set q : ℕ := M * (e + 1) with hq
  have w480655 : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, hh₁, w621076⟩ := hpos (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, hh₂, w914654⟩ := hψ
  set Λ : X → ℝ := (M : ℝ) • (κ - v034202 y) + v034202 y with hΛ
  have w646187 : ContinuousOn Λ U.Ω :=
    (continuousOn_const.smul (w827205.sub w363611.continuousOn)).add w363611.continuousOn
  have support : ∀ h : X → ℂ, (∀ x ∉ U.Ω, h x = 0) → h ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 := by
    intro h hz w713276
    obtain ⟨x, hx⟩ := Function.ne_iff.1 w713276
    exact ⟨x, by_contra fun w535796 => hx (hz x w535796), hx⟩
  obtain ⟨x₂, hx₂, w164736⟩ := support h₂ hh₂.2.1 w914654
  have dense := (w793227.2.2.2.2.2.2.1 hU.2.isPreconnected h₁ hh₁.1 (support h₁ hh₁.2.1 w621076)).1 hx₂
  have w305471 : ∀ᶠ x in 𝓝[U.Ω] x₂, h₂ x ≠ 0 :=
    (w793227.2.2.2.2.2.1 h₂ hh₂.1 x₂ hx₂).eventually_ne w164736
  have : (𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 dense
  have ev : ∀ᶠ x in 𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂, h₂ x ≠ 0 ∧ x ∈ {x ∈ U.Ω | h₁ x ≠ 0} :=
    (w305471.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ {x ∈ U.Ω | h₁ x ≠ 0}) => hx.1)).and self_mem_nhdsWithin
  obtain ⟨x₀, w968566, w123348, w216183⟩ := ev.exists
  have w916610 : U.w618655 Λ := by
    refine ⟨q * k₁ * k₂, by positivity, h₁ ^ (M * q * k₂) * h₂ ^ (M * k₁), ?_, ?_⟩
    · refine w160305 U (fun x hx => ?_) (w481089 U (w502353 U hh₁ _ (by positivity))
        (w502353 U hh₂ _ (by positivity)))
      simp only [hΛ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hP := w774950 x
      have w985840 : (q : ℝ) * (1 / q) = 1 := by field_simp
      have w780477 : (q : ℝ) = M * (e + 1) := by simp [hq]
      push_cast
      have key : ((q : ℝ) * k₁ * k₂) * (M * (κ x - v034202 y x) + v034202 y x) -
          ((M : ℝ) * q * k₂ * (k₁ * (κ x - v034202 y x + 1 / q * U.α x)) + (M : ℝ) * k₁ * (k₂ * (e * v034202 y x - U.α x))) =
          (k₁ : ℝ) * k₂ * M * v034202 y x := by
        have : (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x := by
          rw [show (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x * (q * (1 / q)) by ring, w985840,
            mul_one]
        linear_combination (-1 : ℝ) * this + (k₁ : ℝ) * k₂ * v034202 y x * w780477
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k₁ : (0:ℝ) ≤ k₁) (Nat.cast_nonneg k₂)) (Nat.cast_nonneg M)) hP]
    · intro h0
      have := congrFun h0 x₀
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
      exact mul_ne_zero (pow_ne_zero _ w216183) (pow_ne_zero _ w968566) this
  obtain ⟨g, hg, hg0⟩ := adjoint n d X U y b Λ hU hy hb w646187 w916610
  have w700477 : U.v179057 (U.v248192 y κ (0, -(j : ℤ), (M : ℤ))) ⊆ U.v832321 (κ + U.v248192 y κ (0, -(j : ℤ), (M : ℤ))) :=
    hκ.bounded (0, -(j : ℤ), (M : ℤ)) X id 1 (w557297 U) (w568374 hy.1)
  have e₁ : Λ + (n + 1 : ℝ) • v034202 y = U.v248192 y κ (0, -(j : ℤ), (M : ℤ)) := by
    funext x
    simp only [hΛ, hM, w166840.v248192, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have e₂ : κ + U.v248192 y κ (0, -(j : ℤ), (M : ℤ)) = (j + n + 3 : ℝ) • κ - (j : ℝ) • v034202 y := by
    funext x
    simp only [hM, w166840.v248192, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [e₁] at hg
  exact ⟨g, e₂ ▸ w700477 hg, hg0⟩

end w439130.w705092.w374723
