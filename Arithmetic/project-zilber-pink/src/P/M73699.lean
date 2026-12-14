module
public import P.M68006
public import P.M26059
public import P.M73529
public import P.M55294
public import P.M74792
public import P.M12049

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w209660

open w357961 w357961.w080701 w883580.Field

theorem w877953 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have w404670 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos w404670
  push_cast at h2
  nlinarith

theorem w764151 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Z : w131897 → (A × B) × C} (h : w369767 Z) :
    w369767 (fun o => ((Z o).2, (Z o).1.1, (Z o).1.2)) := by
  let e : (A × B) × C ≃ C × A × B :=
    { toFun := fun s => (s.2, s.1.1, s.1.2)
      invFun := fun s => ((s.2.1, s.2.2), s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact w063112.w523873 h e

theorem w573425 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : w131897 → (A × B) × C}
    (h : w369767 Z) (f : B → A) : w369767 (v908891 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : w369767 (v908891 (v908891 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    w063112.w523873 h e
  exact w063112.w812984 h2

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

def w816584 (pos : κ → ν) (α₀ : κ) (y : ν) : Option (Option {α // α ≠ α₀}) → ν :=
  fun β => β.elim y fun β' => β'.elim (pos α₀) fun α => pos α.1

theorem w538716 {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ} {y : ν} (hy : y ∉ Set.range pos) :
    Function.Injective (w816584 pos α₀ y) := by
  intro β β' h
  rcases β with _ | _ | a <;> rcases β' with _ | _ | b <;> (try simp only [w816584, Option.elim] at h)
  all_goals first
    | rfl
    | exact absurd (Set.mem_range.mpr ⟨_, h.symm⟩) hy
    | exact absurd (Set.mem_range.mpr ⟨_, h⟩) hy
    | exact absurd (hpos h) (Ne.symm b.2)
    | exact absurd (hpos h) a.2
    | exact congrArg (fun z => some (some z)) (Subtype.ext (hpos h))

theorem w044136 (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, w131897 → w778835 D (w340002 γ)) (h : w369767 (fun o γ => X γ o)) :
    w369767 (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := w883580.Field.v690086.w993584.w973670.w051669 w340002 (w816584 pos α₀ y) (w538716 hpos hy) X h
  let e : (∀ β, w778835 D (w340002 (w816584 pos α₀ y β))) ≃
      ((w778835 D (w340002 (pos α₀)) × w778835 D (w340002 y)) × ∀ α : {α // α ≠ α₀}, w778835 D (w340002 (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact w063112.w523873 h1 e

end w883580.Field.v690086.w993584.w209660

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w022412.w024472 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'),
    ∀ (w788604 : L ≃ₐ[ℚ] L) (w488775 : w022412 I w788604) (q : ℕ), 2 * w346046 sc g ≤ q →
      (w.res p).v166931 w488775.E.cur.D.v565840 OnePoint.infty q ≤ w488775.E.w624312 (6 * w488775.E.w165681 * √sc.T) := by
  obtain ⟨c₂, hc₂⟩ := w978891 hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF _ w sc g w465045 σ p κ w643137 w382465 K ν w151766 w232361 w340002 w529005 a w257478 Λ X x y lo hi pos α₀ lo' hi' I w788604 w488775 q hq
  have hx0 : pos α₀ = x := I.w358937
  subst hx0
  have w879478 : 100 ≤ sc.T := by
    rw [K.T_eq]
    have h := K.w509209
    calc (100 : ℝ) ≤ w465045 := h
      _ ≤ w465045 ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
  have w404670 : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card w488775.C := by
    have w713276 : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr w713276
    have hpos : 0 < Fintype.card w488775.C := Fintype.card_pos_iff.mpr ⟨w488775.D.c₀⟩
    have h1 := w488775.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC w488775.D.c₀
  have hu : p.1.ι (w488775.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : w488775.E.w696289.τ = σ := w488775.hE.1
    have key : p.1.ι (w488775.E.w696289.τ • w488775.E.ul w₀) = p.1.ι (w488775.E.w696289.τ • w488775.E.ul w488775.E.c₀) := by
      rw [hτ, K.frob, K.frob, w488775.E.w486850, w488775.w691220, h0, map_zero]
    have := w488775.E.inj key
    rw [w488775.w849215] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((w488775.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    w209660.w877953 w879478 (NumberField.house_nonneg _) (w488775.D.w671160 w₀)
  have hDX : w488775.D.w696289.X = X (pos α₀) := w488775.hD.2.2.1
  have w060523 : w488775.D.w696289.U (.inr ()) = X y := w488775.hD.2.2.2.2.2.1
  have w669738 : w488775.E.w696289.X = X (pos α₀) := w488775.hE.2.2.1
  have hT := w209660.w044136 w340002 I.w585944 (α₀ := α₀) I.w293381 X I.w405995
  have w015004 : w369767 (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (w488775.D.w248530 w₀) (pos α.1) o),
      w488775.D.w696289.X o, w488775.D.Y o)) := by
    have h := w209660.w764151 hT
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (w488775.D.w248530 w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.w585944.ne α.2) _ _
    simp only [e1, w196957.Y, hDX, w060523]
    exact h
  have w904117 : w369767 (fun t α => Function.update X (pos α₀) (w488775.D.w248530 w₀) (pos α) t) := by
    have hb := w209660.w573425 hT
      (fun b => w909024 (w.v072991 1) (w340002 (pos α₀)) (w488775.D.ul w₀ * w136914 (w.v072991 1) b))
    have w221785 : w488775.D.w248530 w₀ = fun o => X (pos α₀) o + w909024 (w.v072991 1) (w340002 (pos α₀)) (w488775.D.ul w₀ * w136914 (w.v072991 1) (X y o)) := by
      funext o
      simp only [w196957.w248530, w196957.Y, hDX, w060523]
      rfl
    have hb' : w369767 (v908891 (w488775.D.w248530 w₀) (w984843.v926624 (fun α => X (pos α)) α₀)) := by
      rw [w221785]; exact hb
    have h2 := w984843.w571633 (fun α => X (pos α)) α₀ hb'
    have w990265 := Function.update_comp_eq_of_injective' X I.w585944 α₀ (w488775.D.w248530 w₀)
    have he : (fun t α => Function.update X (pos α₀) (w488775.D.w248530 w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (w488775.D.w248530 w₀) α t := by
      funext t α; exact congrFun (congrFun w990265 α) t
    rw [he]; exact h2
  have hus : w488775.v184954 w₀ = K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (w488775.D.w248530 w₀) (pos α)) := w488775.w037473 _ w904117
  have hfo := hc₂ c ((le_max_left _ _).trans hc) cF w sc g w465045 σ p κ K α₀ (fun α => w340002 (pos α))
    (K.w858108 fun α => I.ok.2 (pos α)) I.w923272 (fun α => Function.update X (pos α₀) (w488775.D.w248530 w₀) (pos α))
    (w340002 y) w488775.D.w696289.X w488775.D.Y I.w638066 (by exact_mod_cast I.ratio) w015004 (w488775.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (w488775.D.w248530 w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : w530770 (w.w420401 p (w488775.v184954 w₀)) (w488775.E.w664428 w488775.E.w696289.X) ≤ 6 * w488775.E.w165681 * √sc.T := by
    rw [hus, w669738, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * w488775.E.w165681 * √sc.T := by
    have w004267 := zpow_nonneg w404670.le (-9 : ℤ)
    unfold w196957.w165681
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) w004267)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, w846249, hpr, hxn⟩ := w488775.w453755 w₀
  have w713911 : v780494 (fun o => V₀ o ≠ w488775.E.w696289.V none o + w488775.E.ul w₀ * w488775.E.w696289.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [w488775.w691220]; exact hpr
  exact w488775.E.w417618 w₀ V₀ w846249 w713911 (w488775.v184954 w₀) hxn _ hθ₀ hθ q hq

end w883580.Field.v690086.w993584
