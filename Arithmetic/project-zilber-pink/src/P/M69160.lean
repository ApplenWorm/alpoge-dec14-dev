module

public import P.M97227
public import P.M73159
public import P.M99695
public import P.M11483
public import P.M92488
public import P.M08145
public import P.M47067
public import P.M30268
public import P.M74183
public import P.M70893

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w883580.Field.v690086.w993584.w198344.w197309
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w163679 {K : Type} [Field K] (V : w058570 K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, w131897 → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (w392675 V Z t).v463997 = 0 := by
  have key : ∀ l : List V.M.F, (∀ x ∈ l, x.v463997 = 0) → (l.foldr (· ⊞₂ ·) 0).v463997 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using w560912.w745794
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, w560912.w115079, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold w392675 w381257
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [w560912.w064075, w883580.w538099 V (hL j), mul_zero]

theorem w465847 (w : w178017 L) (p : v921748 L) {κ : Type} [Fintype κ] [DecidableEq κ] {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (w300802 : w369767 (fun o => ((fun γ => X γ o), (fun α => W α o))))
    (hP : w147085 p ∣ ω) (s : (∀ γ, w778835 w.D (w340002 γ)) → κ → 𝓞 L) :
    Indep (fun o α => p.1.ι (s (fun γ => X γ o) α) + w487558 p (W α) o) (fun o γ => X γ o) ∧
      w380137 (fun α o => p.1.ι (s (fun γ => X γ o) α) + w487558 p (W α) o) := by
  obtain ⟨R, _, e, he⟩ := w883580.Field.w460478.w531099 (w.v072991 1) p.1.ι hP
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  obtain ⟨-, hW, w418712⟩ := w250976.1 w300802
  have hE : w369767 fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o) :=
    w357961.w080701.w063112.w523873 hW _
  have w669738 : Indep (fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) (fun o γ => X γ o) :=
    w418712.symm.mono (fun o o' h => by simp only [h]) (w357961.w080701.w063112.w656511 _)
  have hS := Indep.w381272 hE w669738 fun x => Equiv.piCongrRight fun α =>
    Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (s x α))) (Equiv.refl R)
  have key : ∀ o α, p.1.ι (s (fun γ => X γ o) α) + w487558 p (W α) o = RingHom.kerLift p.1.ι
      ((Equiv.piCongrRight fun α => Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι)
        (s (fun γ => X γ o) α))) (Equiv.refl R)) ((Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) α).1 := by
    intro o α
    show _ = RingHom.kerLift p.1.ι (Ideal.Quotient.mk _ (s (fun γ => X γ o) α) + (e (W α o)).1)
    rw [he, map_add, RingHom.kerLift_mk, RingHom.kerLift_mk]
    first | rfl | simp [w487558, w178017.w623945]
  refine ⟨hS.2.mono (fun o o' h => funext fun α => by
    rw [key o α, key o' α]
    exact congrArg (fun v => RingHom.kerLift p.1.ι (v α).1) h)
    (w357961.w080701.w063112.w656511 _), ?_⟩
  have hF := (w834876.1 hS.1).2
  have hc := w908958 hF fun _ z => RingHom.kerLift p.1.ι z.1
  convert hc using 1
  funext α o
  exact key o α

theorem w030482 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {w554734 : w036615} (hBX : w554734.Is (fun o α => X (pos α) o))
    (t : κ → ℝ≥0) (Y : κ → w131897 → w637941 p.1.P)
    (hY : Y = (fun α o => w487558 p (X (pos α)) o + w487558 p (W α) o) ∨ Y = fun α => w487558 p (W α)) :
    w.tov166225.w420401 p (w392675 w.W Y t ⊞₂ w554734.top w.W) = w392675 (w.A.res p.1.P) Y t ⊞₂ w554734.top (w.A.res p.1.P) := by
  have w384548 : Indep (fun o α => Y α o) (fun o γ => X γ o) ∧ w380137 Y := by
    rcases hY with rfl | rfl
    · have := w465847 w p hG.w650407 hG.dvd fun x α => w136914 (w.v072991 1) (x (pos α))
      simpa only [w487558, w178017.w623945] using this
    · have := w465847 w p hG.w650407 hG.dvd fun _ _ => 0
      simpa only [map_zero, zero_add] using this
  obtain ⟨hI, hF⟩ := w384548
  have w396579 : ∀ α, Loc (Y α) := hF.1
  have w178899 : Indep (fun o α => Y α o) (fun o α => X (pos α) o) :=
    hI.mono (w357961.w080701.w063112.w656511 _) fun o o' h => funext fun α => by
      simp only [congrFun h (pos α)]
  have htop : w554734.top w.W = w851296 w.W (fun o α => X (pos α) o) := by
    unfold w036615.top w851296
    rw [hBX]
  have w578022 : w554734.top (w.A.res p.1.P) = w851296 (w.A.res p.1.P) (fun o α => X (pos α) o) := by
    unfold w036615.top w851296
    rw [hBX]
  rw [htop, w578022, w131175.w794591 w p (w883580.Field.v690086.w456370.w703193 w.tov166225 Y t w396579)
    (w163679 w.W w396579 t) w178899 hBX.v807956, w883580.Field.v690086.w239031 (w := w) p hF w396579 t]

end w883580.Field.v690086.w993584.w198344.w197309

namespace w883580.Field.v690086.w993584.w198344.w468100
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w030482 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {w554734 : w036615} (hBX : w554734.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (Y : κ → w131897 → w637941 p.1.P)
    (hY : Y = (fun α o => w487558 p (X (pos α)) o + w487558 p (W α) o) ∨ Y = fun α => w487558 p (W α)) :
    w.tov166225.w420401 p (w392675 w.W Y t ⊞₂ w554734.top w.W) = w392675 (w.A.res p.1.P) Y t ⊞₂ w554734.top (w.A.res p.1.P) :=
  w197309.w030482 hG hBX t Y hY

end w883580.Field.v690086.w993584.w198344.w468100
