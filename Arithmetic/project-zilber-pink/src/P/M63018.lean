module
public import P.M26059
public import P.M21887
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

namespace w883580.Field.v690086.w993584.w916805.w450418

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

theorem w082186 (sc : w816080) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (w032288 : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : w178017.w085601 sc (w178017.w140335 pos σ w032288) γ = w604244 sc.n (Function.extend pos w032288 0 γ) := by
  unfold w178017.w085601
  rw [Finset.sum_eq_single σ]
  · simp [w178017.w140335]
  · intro τ' _ h
    simp [w178017.w140335, h, w604244]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem w145205 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem w122314 {w465045 T : ℝ} (hT : T = w465045 ^ 30) (w857782 : 1 ≤ w465045) : (T ^ 5)⁻¹ ≤ w465045 ^ (-145 : ℤ) := by
  have h1 : (T ^ 5)⁻¹ = w465045 ^ (-150 : ℤ) := by
    rw [hT, ← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  exact zpow_le_zpow_right₀ w857782 (by norm_num)

end w883580.Field.v690086.w993584.w916805.w450418

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w916805

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

theorem w450418.w343848 (z : ν) (hz : K.v886155 (w340002 z)) (w510741 : w369767 (X z)) {B : w036615} (hB : B.Is (X z)) :
    w851296 (w.A.res p.1.P) (X z) = w.w420401 p (B.top w.W) ∧ w225675 (B.top w.W) ^ 2 ≤ sc.T ^ 2 := by
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith [K.w509209]
  have htop : w851296 w.W (X z) = B.top w.W := by
    simp only [w851296, w036615.top]
    rw [show Setoid.ker (X z) = B.v910903 from hB]
  refine ⟨?_, ?_⟩
  · rw [← htop]
    exact (w405871 w.tov166225 p (w036615.Is.v807956 hB)).symm
  · rw [← htop, w761826 (W := w.W) w510741.1, w510741.H]
    have hcard : (Fintype.card (w778835 w.D (w340002 z)) : ℝ) = (w340002 z : ℝ) ^ Fintype.card w.D := by
      simp [w778835, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := hz.2.2.2
    have w264636 : w465045 ≤ w465045 ^ (30 * 2) := le_self_pow₀ w857782 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith

theorem w692501 : w530770 (w.w420401 p (w488775.v756376 w488775.D.c₀)) (w488775.D.w664428 w488775.D.w696289.X) ≤ w488775.D.w340011 + w465045 ^ (-145 : ℤ) := by
  classical
  have hX : w488775.D.w696289.X = X x := w488775.hD.2.2.1
  have hU : ∀ γ, w369767 (X γ) := (w834876.1 I.w405995).1
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith [K.w509209]
  obtain ⟨w554734, hBX, w617189⟩ := w450418.w997799 I.w405995 x
  obtain ⟨kX, iX⟩ := w450418.w334781 w Λ hU x hBX w617189
  have w162929 := w450418.w846600 w p hBX kX
  have w339905 : w560912.w880964 (w.w420401 p (w554734.top w.W)) (w.w420401 p (w554734.v480196 w.W)) := by
    have hr := w122012 w.tov166225 p w554734 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨w172889, w254702⟩ := w450418.w343848 (K := K) x I.w201451 (hU x) hBX
  have w693535 : w488775.D.w664428 w488775.D.w696289.X = w.w420401 p (w554734.top w.W) := by
    show w851296 (w.A.res p.1.P) w488775.D.w696289.X = _
    rw [hX]
    exact w172889
  have hm : w488775.D.w340011 = w178017.w085601 sc a x := by
    simp only [w196957.w340011]
    exact w323032.w778820 w488775.hD
  have w585771 : w257478 ≤ w465045 ^ (-145 : ℤ) := I.w884194.trans (w450418.w122314 K.T_eq w857782)
  have w484628 : w530770 (w.w420401 p (Λ.v749107 X)) (w.w420401 p (w554734.top w.W)) + w530770 (w.w420401 p (Λ.v749107 X)) (w.w420401 p (w554734.v480196 w.W))
      = 0 := w560912.w880964.v477196 w339905 w162929.1
  have hneg := Λ.neg_le x (X x) (hU x) w554734 w254702
  have e1 : w530770 (w.w420401 p (Λ.v749107 X)) (w.w420401 p (w554734.v480196 w.W)) = w530770 (Λ.part x (X x)) (w554734.v480196 w.W) := by
    rw [w162929.2, w044525, iX, w044525]
  rw [w693535, w488775.w010023, hm]
  linarith

theorem w696791 : w530770 (w.w420401 p w488775.u') (w488775.D.w664428 w488775.D.Y) ≤ w488775.E.w340011 + w465045 ^ (-145 : ℤ) := by
  classical
  have hY : w488775.D.Y = X y := w488775.hD.2.2.2.2.2.1
  have hU : ∀ γ, w369767 (X γ) := (w834876.1 I.w405995).1
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith [K.w509209]
  obtain ⟨w227202, w166854, w754414⟩ := w450418.w997799 I.w405995 y
  obtain ⟨kY, iY⟩ := w450418.w334781 w w488775.w457508 hU y w166854 w754414
  have w962793 := w450418.w846600 w p w166854 kY
  have w339905 : w560912.w880964 (w.w420401 p (w227202.top w.W)) (w.w420401 p (w227202.v480196 w.W)) := by
    have hr := w122012 w.tov166225 p w227202 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨w172889, w254702⟩ := w450418.w343848 (K := K) y I.w638066 (hU y) w166854
  have w693535 : w488775.D.w664428 w488775.D.Y = w.w420401 p (w227202.top w.W) := by
    show w851296 (w.A.res p.1.P) w488775.D.Y = _
    rw [hY]
    exact w172889
  have hinj := w450418.w145205 I.w585944 α₀ I.w293381
  have w855606 := hinj.extend_apply (w178363 K) 0 α₀
  rw [Function.update_self] at w855606
  have w508645 : w178017.w085601 sc (w178017.w140335 (Function.update pos α₀ y) σ (w178363 K)) y =
      w604244 sc.n (w178363 K α₀) := by
    rw [w450418.w082186, w855606]
  have hE : w488775.E.w340011 = w604244 sc.n (w178363 K α₀) := by
    simp only [w196957.w340011]
    rw [w323032.w778820 w488775.hE, w450418.w082186, ← I.w358937, I.w585944.extend_apply]
  have w521152 : (sc.T ^ 5)⁻¹ ≤ w465045 ^ (-145 : ℤ) := w450418.w122314 K.T_eq w857782
  have hu' : w488775.u' = w488775.w457508.v749107 X := rfl
  have w484628 : w530770 (w.w420401 p (w488775.w457508.v749107 X)) (w.w420401 p (w227202.top w.W)) +
      w530770 (w.w420401 p (w488775.w457508.v749107 X)) (w.w420401 p (w227202.v480196 w.W)) = 0 := w560912.w880964.v477196 w339905 w962793.1
  have hneg := w488775.w457508.neg_le y (X y) (hU y) w227202 w254702
  rw [w508645] at hneg
  have e1 : w530770 (w.w420401 p (w488775.w457508.v749107 X)) (w.w420401 p (w227202.v480196 w.W)) = w530770 (w488775.w457508.part y (X y)) (w227202.v480196 w.W) := by
    rw [w962793.2, w044525, iY, w044525]
  rw [w693535, hu', hE]
  linarith

end w916805

end w883580.Field.v690086.w993584
