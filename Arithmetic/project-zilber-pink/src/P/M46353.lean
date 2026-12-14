module
public import P.M91243
public import P.M57806
public import P.M28274
public import P.M21605
public import P.M98724
public import P.M31825
public import P.M07711
public import P.M19369
public import P.M30734
public import P.M88747
public import P.M62551
public import P.M50030
public import P.M68071
public import P.M74183
public import P.M70893
public import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w472496
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584
open w357961.w080701.w063112 w357961.w080701.w352282 w883580.Field.v690086.w993584.w767748 w883580.Field.v690086.w993584.w728545

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w391906 (p : v921748 L) {w : w178017 L} {N : ℕ} (Z : w131897 → w778835 w.D N) {o o' : w131897} (h : Z o = Z o') :
    w487558 p Z o = w487558 p Z o' := by
  have e : w.w623945 1 Z o = w.w623945 1 Z o' := by
    show w136914 _ (Z o) = w136914 _ (Z o')
    rw [h]
  unfold w487558
  rw [e]

theorem w610550 {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Loc Z) (h : w704569 Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := w512847
  exact ⟨I, fun o o' w882716 => h o o' (hI w882716)⟩

theorem w492724 (w : w178017 L) (p : v921748 L) {sc : w816080} {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ}
    [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} (Λ : w.w889322 sc ν w340002 a w257478)
    (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : w369767 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (w595624 : w147085 p ∣ w340002 y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.v485645 p).b (Λ.v749107 X) ((w.v485645 p).v885041 (w392675 w.W (Function.update (fun α => w487558 p (X (pos α))) α₀
        (fun o => w487558 p (X x) o - w487558 p (X y) o)) s)) ≤
      (w.v485645 p).b (Λ.v749107 X) (w349882 w p X (Function.update pos α₀ y) s) := by
  classical
  haveI : w.W.IsDense := w883580.Field.Ext.w175832 w.toExt
  obtain ⟨w815779, -⟩ := w834876.1 hX
  have hcg : ∀ γ γ' : ν, γ = γ' → w487558 p (X γ) = w487558 p (X γ') := by rintro γ _ rfl; rfl
  have hpx : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hpy : ∀ α, pos α ≠ y := fun α h => hy ⟨α, h⟩
  have hsub : ∀ (S : Finset ν) (γ : ν) (hγ : γ ∈ S) {o o' : w131897},
      (fun (δ : S) => X δ o) = (fun (δ : S) => X δ o') → X γ o = X γ o' :=
    fun S γ hγ o o' h => congrFun h ⟨γ, hγ⟩
  set D : w131897 → w637941 p.1.P := fun o => w487558 p (X x) o - w487558 p (X y) o with hD
  set Z₁ : κ → w131897 → w637941 p.1.P := Function.update (fun α => w487558 p (X (pos α))) α₀ D with w641926
  set Z₂ : κ → w131897 → w637941 p.1.P := Function.update (fun α => w487558 p (X (pos α))) α₀ (w487558 p (X y)) with w369588
  set Z' : κ → w131897 → Option (w778835 w.D (w340002 x)) := fun α o => if α = α₀ then some (X x o) else none with hZ'
  let S : κ → Finset ν := fun α => if α = α₀ then {x, y} else {pos α}
  have hS : Pairwise fun α β => Disjoint (S α) (S β) := by
    intro α β hαβ
    by_cases hα : α = α₀
    · have hβ : β ≠ α₀ := fun h => hαβ (hα.trans h.symm)
      simp only [S, if_pos hα, if_neg hβ, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hpx β hβ, hpy β⟩
    · by_cases hβ : β = α₀
      · simp only [S, if_neg hα, if_pos hβ, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hpx α hα, hpy α⟩
      · simp only [S, if_neg hα, if_neg hβ, Finset.disjoint_singleton_left, Finset.mem_singleton]
        exact hpos.ne hαβ
  have hxS : x ∈ S α₀ := by simp [S]
  have hyS : y ∈ S α₀ := by simp [S]
  have hpS : ∀ α, α ≠ α₀ → pos α ∈ S α := fun α hα => by simp [S, hα]
  have hf₁ : ∀ α, w704569 (fun o => (Z₁ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [w641926, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, hD, w391906 p (X x) hx',
        w391906 p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [w641926, hZ', Function.update_of_ne hα, if_neg hα, w391906 p (X (pos α)) hp']
  have hf₂ : ∀ α, w704569 (fun o => (Z₂ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [w369588, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, w391906 p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [w369588, hZ', Function.update_of_ne hα, if_neg hα, w391906 p (X (pos α)) hp']
  have w794303 : ∀ α, w704569 (Z₁ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₁ α o o' h)
  have w313469 : ∀ α, w704569 (Z₂ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₂ α o o' h)
  have hP₁ : w380137 fun α => v908891 (Z₁ α) (Z' α) := w764265 hX _ S hS hf₁
  have hP₂ : w380137 fun α => v908891 (Z₂ α) (Z' α) := w764265 hX _ S hS hf₂
  have hxy' : Indep (X x) (X y) :=
    w549661 hX (S := {x}) (S' := {y}) (by simp [hxy]) (fun o o' h => hsub _ x (by simp) h)
      (fun o o' h => hsub _ y (by simp) h)
  have w689426 : w704569 (Z' α₀) (X x) := fun o o' h => by simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, h]
  have hi₁ : ∀ α, Indep (Z₁ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      have h0 : Indep D (X x) := w731188 w p (w250976.2 ⟨w815779 x, w815779 y, hxy'⟩) w595624
      refine h0.mono ?_ w689426
      intro o o' h
      simp only [w641926, Function.update_self]
      exact h
    · refine w549661 hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [w641926, Function.update_of_ne hα]
        exact w391906 p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  have hi₂ : ∀ α, Indep (Z₂ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      refine (hxy'.symm.mono ?_ w689426)
      intro o o' h
      simp only [w369588, Function.update_self]
      exact w391906 p _ h
    · refine w549661 hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [w369588, Function.update_of_ne hα]
        exact w391906 p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  obtain ⟨B, hB, w777230⟩ := w369767.w503276 (w815779 x)
    (w549661 hX (S := {x}) (S' := Finset.univ.erase x)
      (Z' := fun o (γ : (Finset.univ.erase x : Finset ν)) => X γ o) (by simp)
      (fun o o' h => hsub _ x (by simp) h) (fun o o' h => h))
  have htop : B.top w.W = w851296 w.W (X x) := by
    show w.W.F (w142571.F B.v910903) = w.W.F (w142571.F (Setoid.ker (X x)))
    rw [hB]
  have w395714 : w392675 w.W Z' s = s α₀ • B.top w.W := by
    rw [htop]
    unfold w392675
    rw [w191323 (Finset.mem_univ α₀) (fun i _ hi => by simp only [hZ', if_neg hi, w246748, w903466.v171606])]
    simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte]
    congr 1
    exact w715882 (fun o o' h => congrArg some h) (fun o o' h => Option.some_injective _ h)
  have he : w392675 w.W Z₁ s ⊞₂ s α₀ • B.top w.W = w392675 w.W Z₂ s ⊞₂ s α₀ • B.top w.W := by
    rw [← w395714, ← w883580.Field.v690086.w964176 (h := w.tov166225) Z₁ Z' hP₁ hi₁ s,
      ← w883580.Field.v690086.w964176 (h := w.tov166225) Z₂ Z' hP₂ hi₂ s]
    unfold w392675
    refine w352282.w660159 fun j _ => ?_
    by_cases hj : j = α₀
    · subst hj
      congr 1
      refine w715882 ?_ ?_
      · intro o o' h
        simp only [w641926, w369588, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, w391906 p (X x) h2, h1]
      · intro o o' h
        simp only [w641926, w369588, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, w391906 p (X x) h2] at h1
        exact sub_right_inj.1 h1
    · simp only [w641926, w369588, Function.update_of_ne hj]
  have hR : w349882 w p X (Function.update pos α₀ y) s = (w.v485645 p).v885041 (w392675 w.W Z₂ s) := by
    unfold w349882
    congr 2
    funext α
    by_cases hα : α = α₀
    · subst hα
      rw [hcg _ _ (Function.update_self _ y pos)]
      simp only [w369588, Function.update_self]
    · rw [hcg _ _ (Function.update_of_ne hα y pos)]
      simp only [w369588, Function.update_of_ne hα]
  rw [hR]
  rcases eq_or_ne (s α₀) 0 with hs0 | hs0
  · have h12 : w392675 w.W Z₁ s = w392675 w.W Z₂ s := by
      unfold w392675
      refine w352282.w660159 fun j _ => ?_
      by_cases hj : j = α₀
      · subst hj
        rw [hs0, w903466.v720974, w903466.v720974]
      · simp only [w641926, w369588, Function.update_of_ne hj]
    rw [h12]
  have w251188 : ∀ γ, γ ≠ x → B.w490609 (X γ) := by
    intro γ hγ
    refine ⟨(w815779 γ).1, le_trans w777230.2 (w032979 ?_)⟩
    exact fun o o' h => hsub _ γ (by simp [hγ]) h
  have w114994 : ∀ γ, γ ≠ x → B.w932892 w.W (w851296 w.W (w487558 p (X γ))) := by
    intro γ hγ
    have hf : w704569 (w487558 p (X γ)) (X γ) := fun o o' h => w391906 p _ h
    have hl : Loc (w487558 p (X γ)) := w610550 (w815779 γ).1 hf
    exact v050344.v187697 (w866599 hl) ⟨hl, le_trans (w251188 γ hγ).2 (w032979 hf)⟩
  have hcone : w848504 {u : w.W.M.F | B.w932892 w.W u} := (w036615.w980889 B).1
  have hkx : w560912.w746031 (B.top w.W) (B.v480196 w.W) (w392675 w.W Z₂ s) := by
    refine w036615.w043260 ?_
    show w381257 Finset.univ (fun j => s j • w851296 w.W (Z₂ j)) ∈ {u : w.W.M.F | B.w932892 w.W u}
    refine hcone.w381257 fun j _ => hcone.smul _ _ ?_
    by_cases hj : j = α₀
    · subst hj
      simp only [w369588, Function.update_self]
      exact w114994 y (Ne.symm hxy)
    · simp only [w369588, Function.update_of_ne hj]
      exact w114994 (pos j) (hpx j hj)
  have hkp : ∀ γ, w560912.w746031 (B.top w.W) (B.v480196 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ = x
    · subst hγ
      exact w036615.w626181 (w576648 hB (Λ.fix _ _ (w815779 _)))
    · exact w036615.w043260 (v050344.v187697 (Λ.fix γ (X γ) (w815779 γ)) (w251188 γ hγ))
  have w449924 : w560912.w746031 (B.top w.W) (B.v480196 w.W) (Λ.v749107 X) := by
    have w450000 : w560912.w746031 (B.top w.W) (B.v480196 w.W) (0 : w.W.M.F) := w036615.w043260 hcone.zero
    show w560912.w746031 _ _ (w381257 Finset.univ fun γ => Λ.part γ (X γ))
    unfold w381257
    generalize (Finset.univ : Finset ν).toList = l
    induction l with
    | nil => exact w450000
    | cons a l ih => exact w342815 w.tov166225 B (hkp a) ih
  have w437587 : (Λ.v749107 X).v463997 = 0 :=
    w521195.v463997 (w811067 (h := w.tov166225) (fun γ => Λ.part γ (X γ)) (fun γ => Λ.w252960 γ (X γ) (w815779 γ))
      (Finset.univ : Finset ν).toList)
  obtain ⟨w339905, w914142⟩ := w428151 w.tov166225 B hs0 hkx
  have w704304 := (w428151 w.tov166225 B hs0 w449924).2
  have hx : w883580.Field.v690086.w950391 w.tov166225 (w392675 w.W Z₁ s) :=
    w883580.Field.v690086.w326889 Z₁ (w764265 hX Z₁ S hS w794303) s
  have hx' : w883580.Field.v690086.w950391 w.tov166225 (w392675 w.W Z₂ s) :=
    w883580.Field.v690086.w326889 Z₂ (w764265 hX Z₂ S hS w313469) s
  have hT : w883580.Field.v690086.w950391 w.tov166225 (s α₀ • B.top w.W) := by
    rw [htop]
    exact (w883580.Field.v690086.w690848 (w815779 x).1).smul _
  have hT' : w883580.Field.v690086.w950391 w.tov166225 (s α₀ • B.v480196 w.W) := (w883580.Field.v690086.w242078 B).smul _
  exact w883580.Field.v690086.w065827 p hx hx' hT hT' w339905 he w914142 w704304 w437587

end w883580.Field.v690086.w993584.w472496
