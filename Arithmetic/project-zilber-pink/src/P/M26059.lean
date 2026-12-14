module
public import P.M68006
public import P.M20273
public import P.M34304
public import P.M17786
public import P.M04088
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w022412

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

theorem w818345 (v : w488775.C) : w488775.D.w623087 (w488775.D.ul v) (w488775.v756376 v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := w488775.hD
  refine ⟨w.w623945 1 (w488775.D.w248530 v), w083308.w695527 w488775 v, ?_,
    w323032.w511693 K I.ok I.w405995 w488775.hD Λ (w488775.D.w248530 v) (w083308.w287994 w488775 v)⟩
  show v780494 (fun o => w.w623945 1 (w488775.D.w248530 v) o ≠ w.w623945 1 w488775.D.w696289.X o + w488775.D.ul v * w.w623945 1 (w488775.D.w696289.U (.inr ())) o) ≤ _
  rw [hXD, hUy]
  exact w500003.w752310 w488775 v

theorem w453755 (v : w488775.C) : w488775.E.w623087 (w488775.D.ul v) (w488775.v184954 v) := by
  obtain ⟨-, -, hXE, -, -, w998908, -, -⟩ := w488775.hE
  have hK := w197633.w098975 K w340002 I.ok.2 pos I.w585944
  refine ⟨w.w623945 1 (w488775.D.w248530 v), w083308.w695527 w488775 v, ?_,
    w323032.w511693 K hK I.w405995 w488775.hE w488775.w910697 (w488775.D.w248530 v) (w083308.w287994 w488775 v)⟩
  show v780494 (fun o => w.w623945 1 (w488775.D.w248530 v) o ≠ w.w623945 1 w488775.E.w696289.X o + w488775.D.ul v * w.w623945 1 (w488775.E.w696289.U (.inr ())) o) ≤ _
  rw [hXE, w998908]
  exact w500003.w752310 w488775 v

theorem w685760 : w488775.E.w060762 w488775.u' := by
  classical
  obtain ⟨hτ, -⟩ := w488775.hE
  have hK := w197633.w098975 K w340002 I.ok.2 pos I.w585944
  have ha' := w348559.w694687 pos I.w585944 α₀ x y I.w358937 I.w293381 σ (w178363 K)
  have ha'' : w178017.w140335 (Function.update pos α₀ y) σ (w178363 K) =
      w178017.w140335 pos σ (w178363 K) ∘ Equiv.swap (x, σ) (y, σ) := by
    convert ha'
  have h := w323032.w790380 K hK I.w405995 w488775.hE ha'' w488775.w457508
  unfold w196957.w060762
  rw [hτ]
  convert h
  rfl

theorem w632920 (v : w488775.C) : w225675 (w.w420401 p (w488775.v756376 v)) = w225675 (w.w420401 p (w488775.v756376 w488775.D.c₀)) := by
  obtain ⟨g, hx, -⟩ := w083308.w493381 w488775 v
  have h1 : w225675 (w.w420401 p (g • Λ.v749107 X)) = w225675 (g • Λ.v749107 X) := (v166225.w194888 _ _ _).2
  have h2 : w225675 (w.w420401 p (Λ.v749107 X)) = w225675 (Λ.v749107 X) := (v166225.w194888 _ _ _).2
  rw [hx, w083308.w165485 w488775, h1, h2, w336399.w358143]

theorem w977304 (v : w488775.C) : w225675 (w.w420401 p (w488775.v184954 v)) = w225675 (w.w420401 p (w488775.v184954 w488775.D.c₀)) := by
  obtain ⟨g, -, hu⟩ := w083308.w493381 w488775 v
  have h1 : w225675 (w.w420401 p (g • w488775.w910697.v749107 X)) = w225675 (g • w488775.w910697.v749107 X) := (v166225.w194888 _ _ _).2
  have h2 : w225675 (w.w420401 p (w488775.w910697.v749107 X)) = w225675 (w488775.w910697.v749107 X) := (v166225.w194888 _ _ _).2
  rw [hu, w083308.w759812 w488775, h1, h2, w336399.w358143]

theorem w360990 (v : w488775.C) :
    w530770 (w.w420401 p (w488775.v756376 v)) (w.w420401 p (w488775.v184954 v)) = w530770 (w.w420401 p (w488775.v756376 w488775.D.c₀)) (w.w420401 p (w488775.v184954 w488775.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := w083308.w493381 w488775 v
  have hr : ∀ z : w.W.M.F, w.w420401 p (g • z) = g • w.w420401 p z := fun z => v166225.w925127 _ _ g z
  rw [hx, hu, w083308.w165485 w488775, w083308.w759812 w488775, hr, hr, w446982]

theorem w010023 : w488775.v756376 w488775.D.c₀ = Λ.v749107 X := by
  exact w083308.w165485 w488775

theorem w902029 : w488775.v184954 w488775.D.c₀ =
    K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 fun α => I.ok.2 (pos α)) fun α => X (pos α) := by
  rw [w083308.w759812 w488775]
  exact w488775.w037473 X (w973670.w051669 w340002 pos I.w585944 X I.w405995)

theorem w554238 : w488775.u' = K.U.w978769 (fun α => w340002 (Function.update pos α₀ y α)) (K.w858108 fun α => I.ok.2 _)
    fun α => X (Function.update pos α₀ y α) := by
  exact w488775.w251760 X (w973670.w051669 w340002 _ (w083308.w218509 I.w585944 I.w293381) X I.w405995)

end w022412

end w883580.Field.v690086.w993584
