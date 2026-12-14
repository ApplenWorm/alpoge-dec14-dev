module
public import P.M68006
public import P.M26059
public import P.M34458
public import P.M28274
public import P.M98724
public import P.M30734
public import P.M88747
public import P.M74183
public import P.M70893
public import P.M67268
public import P.M68071
public import P.M25480
public import P.M33384
public import P.M51880

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w022412.w011548

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w113535 {K : Type} [Field K] {W : w058570 K} {Ξ w264715 : W.M.F} (w943557 : w560912.w880964 Ξ w264715) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, w560912.w746031 Ξ w264715 (u i)) : w560912.w746031 Ξ w264715 (w381257 s u) := by
  apply w560912.w880964.w943628 w943557
  have h₁ := w667358 Ξ s u
  have h₂ := w667358 w264715 s u
  have h₀ : ∑ i ∈ s, (w530770 Ξ (u i) + w530770 w264715 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [w044525 Ξ, w044525 w264715]; exact w560912.w880964.v477196 w943557 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [w044525 (w381257 s u) Ξ, w044525 (w381257 s u) w264715]
  linarith

theorem w006349 {K : Type} [Field K] {W : w058570 K} {Ξ w264715 : W.M.F} (w943557 : w560912.w880964 Ξ w264715) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, w560912.w746031 Ξ w264715 (u i)) :
    w530770 Ξ (w381257 s u) = ∑ i ∈ s, w530770 Ξ (u i) := by
  have h₁ := w667358 Ξ s u
  have h₂ := w667358 w264715 s u
  have h₀ : ∑ i ∈ s, (w530770 Ξ (u i) + w530770 w264715 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [w044525 Ξ, w044525 w264715]; exact w560912.w880964.v477196 w943557 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : w530770 (w381257 s u) Ξ + w530770 (w381257 s u) w264715 = 0 := w560912.w880964.v477196 w943557 (w113535 w943557 s h)
  rw [w044525 (w381257 s u) Ξ, w044525 (w381257 s u) w264715] at hb
  linarith

theorem w334781 (w : w178017 L) {sc : w816080} {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ}
    [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.w889322 sc ν w340002 a o)
    {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} (hU : ∀ γ, w369767 (X γ)) (z : ν) {B : w036615} (hB : B.Is (X z))
    (hoff : B.w490609 (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    w560912.w746031 (B.top w.W) (B.v480196 w.W) (Λ.v749107 X) ∧ w530770 (B.v480196 w.W) (Λ.v749107 X) = w530770 (B.v480196 w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.w175832
  have w339905 : w560912.w880964 (B.top w.W) (B.v480196 w.W) := w979953 w.tov166225 B
  have w998640 : ∀ γ, w560912.w746031 (B.top w.W) (B.v480196 w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → w530770 (B.v480196 w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨w392941 w.tov166225 B (w352282.w576648 hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : w080701.v050344 (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := w708877 w.tov166225 B (Λ.w252960 _ _ (hU _)) (hfix.v187697 hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : w560912.w746031 (B.top w.W) (B.v480196 w.W) (Λ.v749107 X) := w113535 w339905 _ fun γ _ => (w998640 γ).1
  refine ⟨hk, ?_⟩
  have hip := w006349 (w560912.w880964.symm w339905) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => w560912.w746031.symm (w998640 γ).1
  simp only [w178017.w889322.v749107]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (w998640 γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem w846600 (w : w178017 L) (p : v921748 L) {Γ : Type} {Z : w131897 → Γ} {B : w036615} (hB : B.Is Z) {y : w.W.M.F}
    (hk : w560912.w746031 (B.top w.W) (B.v480196 w.W) y) :
    w560912.w746031 (w.w420401 p (B.top w.W)) (w.w420401 p (B.v480196 w.W)) (w.w420401 p y) ∧
      w530770 (w.w420401 p y) (w.w420401 p (B.v480196 w.W)) = w530770 y (B.v480196 w.W) := by
  have w339905 : w560912.w880964 (B.top w.W) (B.v480196 w.W) := w979953 w.tov166225 B
  have htop : w851296 w.W Z = B.top w.W := by
    simp only [w851296, w036615.top]
    rw [show Setoid.ker Z = B.v910903 from hB]
  have hpu : w950391 w.tov166225 (B.top w.W) := htop ▸ w690848 (h := w.tov166225) (w036615.Is.v807956 hB)
  have hr := w122012 w.tov166225 p B 1
  simp only [one_smul] at hr
  refine ⟨(w965826 w.tov166225 p hpu (w242078 B) w339905 w339905 hk hr).1, ?_⟩
  exact (w965826 w.tov166225 p (w242078 B) hpu (w560912.w880964.symm w339905) (w560912.w880964.symm w339905) (w560912.w746031.symm hk)
    (w560912.w880964.symm hr)).2.1

theorem w997799 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, w131897 → Γ γ} (hX : w369767 (fun o γ => X γ o)) (z : ν) :
    ∃ B : w036615, B.Is (X z) ∧ B.w490609 (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : w369767 (v908891 (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    w063112.w523873 hX (Equiv.piSplitAt z Γ)
  obtain ⟨w648140, -, w903072⟩ := w250976.mp hu
  exact w369767.w503276 w648140 w903072

end w883580.Field.v690086.w993584.w022412.w011548

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w022412

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

theorem w968328 : ∃ B w554734 w227202 : w036615, (B.Is fun o => (w488775.D.w696289.X o, w488775.D.w696289.T₀ o, w488775.D.Y o)) ∧ w554734.Is w488775.D.w696289.X ∧
    w227202.Is w488775.D.Y ∧
    -w465045 ^ (-145 : ℤ) ≤ w530770 (w.w420401 p w488775.u') (w.w420401 p (w554734.v480196 w.W)) ∧
    -(w488775.D.w117776 + w465045 ^ (-145 : ℤ)) ≤ w530770 (w.w420401 p (w488775.v756376 w488775.D.c₀)) (w.w420401 p (w227202.v480196 w.W)) ∧
    w560912.w880964 (w.w420401 p (B.top w.W)) (w.w420401 p (B.v480196 w.W)) ∧
    w560912.w880964 (w.w420401 p (w554734.top w.W)) (w.w420401 p (w554734.v480196 w.W)) ∧
    w560912.w880964 (w.w420401 p (w227202.top w.W)) (w.w420401 p (w227202.v480196 w.W)) ∧
    w560912.w746031 (w.w420401 p (w227202.top w.W)) (w.w420401 p (w227202.v480196 w.W)) (w.w420401 p w488775.u') ∧
    w560912.w746031 (w.w420401 p (w554734.top w.W)) (w.w420401 p (w554734.v480196 w.W)) (w.w420401 p (w488775.v756376 w488775.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, hT₀, -, hUy, -, ha⟩ := w488775.hD
  have hY : w488775.D.Y = X y := hUy
  have hU : ∀ γ, w369767 (X γ) := (w834876.1 I.w405995).1
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith [K.w509209]
  have w404670 : (0 : ℝ) ≤ w465045 := by linarith
  obtain ⟨B, hB⟩ := w369767.w763413 I.w405995
  obtain ⟨w554734, hBX, w617189⟩ := w011548.w997799 I.w405995 x
  obtain ⟨w227202, w166854, w754414⟩ := w011548.w997799 I.w405995 y
  have hBt : B.Is fun o => (w488775.D.w696289.X o, w488775.D.w696289.T₀ o, w488775.D.Y o) := by
    rw [hY, hX, hT₀]
    show Setoid.ker _ = B.v910903
    rw [← show Setoid.ker (fun o γ => X γ o) = B.v910903 from hB]
    ext o o'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      have h1 : X x o = X x o' := congrArg (fun t => t.1) h
      have h2 : ∀ γ : w130799 x y, X γ.1 o = X γ.1 o' := fun γ => congrFun (congrArg (fun t => t.2.1) h) γ
      have h3 : X y o = X y o' := congrArg (fun t => t.2.2) h
      funext γ
      by_cases hγx : γ = x
      · subst hγx; exact h1
      · by_cases w584796 : γ = y
        · subst w584796; exact h3
        · exact h2 ⟨γ, hγx, w584796⟩
    · intro h
      rw [Prod.mk.injEq]
      refine ⟨congrFun h x, ?_⟩
      exact Prod.ext (funext fun γ => congrFun h γ.1) (congrFun h y)
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, hα⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at hα; exact I.hxy hα.symm
    · rw [Function.update_of_ne h] at hα
      exact h (I.w585944 (hα.trans I.w358937.symm))
  have hu' : w488775.u' = w488775.w457508.v749107 X := rfl
  obtain ⟨w616980, w304031⟩ := w011548.w334781 w w488775.w457508 hU x hBX w617189
  obtain ⟨w178661, -⟩ := w011548.w334781 w w488775.w457508 hU y w166854 w754414
  obtain ⟨w196396, -⟩ := w011548.w334781 w Λ hU x hBX w617189
  obtain ⟨w291141, w944075⟩ := w011548.w334781 w Λ hU y w166854 w754414
  have w489143 := w011548.w846600 w p hBX w616980
  have w950430 := w011548.w846600 w p w166854 w178661
  have w485064 := w011548.w846600 w p hBX w196396
  have w881470 := w011548.w846600 w p w166854 w291141
  have w339905 : ∀ B' : w036615, w560912.w880964 (w.w420401 p (B'.top w.W)) (w.w420401 p (B'.v480196 w.W)) := fun B' => by
    have hr := w122012 w.tov166225 p B' 1
    simp only [one_smul] at hr
    exact hr
  have w585771 : w257478 ≤ w465045 ^ (-145 : ℤ) := by
    have h1 : (sc.T ^ 5)⁻¹ = w465045 ^ (-150 : ℤ) := by
      rw [K.T_eq, ← pow_mul, zpow_neg]
      norm_cast
    have h2 : w465045 ^ (-150 : ℤ) ≤ w465045 ^ (-145 : ℤ) := zpow_le_zpow_right₀ w857782 (by norm_num)
    linarith [I.w884194]
  have w254702 : w225675 (w227202.top w.W) ^ 2 ≤ sc.T ^ 2 := by
    have htop : w851296 w.W (X y) = w227202.top w.W := by
      simp only [w851296, w036615.top]
      rw [show Setoid.ker (X y) = w227202.v910903 from w166854]
    rw [← htop, w761826 (W := w.W) (hU y).1, (hU y).H]
    have hcard : (Fintype.card (w778835 w.D (w340002 y)) : ℝ) = (w340002 y : ℝ) ^ Fintype.card w.D := by
      simp [w778835, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := I.w638066.2.2.2
    have w264636 : w465045 ≤ w465045 ^ (30 * 2) := le_self_pow₀ w857782 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith
  have w904298 : w488775.D.w117776 = w178017.w085601 sc a y := by
    simp only [w196957.w117776, w178017.w085601, ha]
    rfl
  have hx0 : w488775.w457508.part x (X x) = 0 := by rw [w488775.w573846 x hxr]; rfl
  refine ⟨B, w554734, w227202, hBt, hX ▸ hBX, hY ▸ w166854, ?_, ?_, w339905 B, w339905 w554734, w339905 w227202, ?_, ?_⟩
  · rw [hu', w489143.2, w044525, w304031, hx0, w087532]
    exact neg_nonpos.2 (zpow_nonneg w404670 _)
  · rw [w488775.w010023, w881470.2, w044525, w944075, w044525, w904298]
    have := Λ.neg_le y (X y) (hU y) w227202 w254702
    linarith
  · rw [hu']; exact w950430.1
  · rw [w488775.w010023]; exact w485064.1

end w022412

end w883580.Field.v690086.w993584
