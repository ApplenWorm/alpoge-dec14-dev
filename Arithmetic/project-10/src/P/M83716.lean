import P.M57609

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)
open w357961.w560388.w846893 (v973332)

section w533159
variable {L : Type} [w694147 L]

private theorem w725146 (a a' b b' : L) :
    w919496.v560712 (a ⊔ b) (a' ⊔ b') ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  have h := w919496.w886451 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [w919496.w654087 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), w919496.w886451 a a' b]

private theorem w191230 (a a' b b' : L) :
    w919496.v560712 (a ⊓ b) (a' ⊓ b') ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  have h := w919496.w899867 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [w919496.w654087 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), w919496.w899867 a a' b]

private theorem w385863 {a b : L} (h : b ≤ a) : w919496.v560712 a b = w919496.rel a b := by
  rw [w919496.w189959, w919496.w644840 h, add_zero]

end w533159

theorem w203591 : w805284 := by
  intro _ len w278090 w305471 p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, w174694, -⟩ := w278090 p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (v973332 dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.w938749.1
    refine lt_of_lt_of_le ?_ S.sizes.w865349
    have : (0 : ℝ) < Fintype.card (v973332 dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := v394629 (Fintype.card (v973332 dep)) n a e σ
  set b : ℝ := (Fintype.card (v973332 dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have w875988 : ∀ w715144 w886607, S.X.v129527 P ≤ w715144 → S.X.v129527 P ≤ w886607 → w715144 ≤ S.X.M P → w886607 ≤ S.X.M P →
      w919496.rel (S.Z.L.lift (w715144 ⊔ w886607)) (S.Z.L.lift w715144 ⊔ S.Z.L.lift w886607) ≤ 2 * η :=
    fun w715144 w886607 hx hy w755455 w167360 =>
    ((len p (v973332 dep) _ S.Ω S.Z.N _ η _ S.X.tow207321 P S.Z.G (w614340 p) S.Z.L w715144 w886607 w755455).1
      (hK0.trans hx) (hK0.trans hy) w167360).2
  have key : ∀ x : w689164 (w667447 ι (ι → ℤ)), x.v783589 v732368 →
      (S.X.v129527 P ≤ x.eval (w185648 S.X.tow207321 P) ∧ x.eval (w185648 S.X.tow207321 P) ≤ S.X.M P) ∧
      x.eval S.Z.v452872 ≤ S.Z.L.lift (x.eval (w185648 S.X.tow207321 P)) ∧
      w919496.v560712 (S.Z.L.lift (x.eval (w185648 S.X.tow207321 P))) (x.eval S.Z.v452872) + 2 * η ≤
        (e₀ + 2 * η) * w756867 x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.v129527 P ≤ w185648 S.X.tow207321 P l ∧ w185648 S.X.tow207321 P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left w174694⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := w305471 p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [w689164.eval, w756867, Nat.cast_one, mul_one]
        rw [w385863 hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [w689164.eval, w756867, Nat.cast_one, mul_one]
        rw [show S.Z.v452872 (.c ω γ) = S.Z.L.lift (w185648 S.X.tow207321 P (.c ω γ)) from rfl,
          w385863 le_rfl, w919496.w644840 le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨w267754, w755455⟩, w978027, w287158⟩ := ihx hx.1
      obtain ⟨⟨w890017, w167360⟩, w508645, w738747⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (w185648 S.X.tow207321 P)) ⊔
          S.Z.L.lift (y.eval (w185648 S.X.tow207321 P)) ≤
          S.Z.L.lift (x.eval (w185648 S.X.tow207321 P) ⊔ y.eval (w185648 S.X.tow207321 P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨w267754.trans le_sup_left, sup_le w755455 w167360⟩, (sup_le_sup w978027 w508645).trans hmono, ?_⟩
      have h₁ := w875988 _ _ w267754 w890017 w755455 w167360
      rw [← w385863 hmono] at h₁
      have h₂ := w725146 (S.Z.L.lift (x.eval (w185648 S.X.tow207321 P))) (x.eval S.Z.v452872)
        (S.Z.L.lift (y.eval (w185648 S.X.tow207321 P))) (y.eval S.Z.v452872)
      have h₃ := w919496.w654087
        (S.Z.L.lift (x.eval (w185648 S.X.tow207321 P) ⊔ y.eval (w185648 S.X.tow207321 P)))
        (S.Z.L.lift (x.eval (w185648 S.X.tow207321 P)) ⊔ S.Z.L.lift (y.eval (w185648 S.X.tow207321 P)))
        (x.eval S.Z.v452872 ⊔ y.eval S.Z.v452872)
      simp only [w689164.eval, w756867, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨w267754, w755455⟩, w978027, w287158⟩ := ihx hx.1
      obtain ⟨⟨w890017, w167360⟩, w508645, w738747⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (w185648 S.X.tow207321 P)) (y.eval (w185648 S.X.tow207321 P))
        (hK0.trans w890017)
      refine ⟨⟨le_inf w267754 w890017, inf_le_left.trans w755455⟩, ?_, ?_⟩
      · simp only [w689164.eval]
        rw [hinf]
        exact inf_le_inf w978027 w508645
      · have h₂ := w191230 (S.Z.L.lift (x.eval (w185648 S.X.tow207321 P))) (x.eval S.Z.v452872)
          (S.Z.L.lift (y.eval (w185648 S.X.tow207321 P))) (y.eval S.Z.v452872)
        simp only [w689164.eval, w756867, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw : (e₀ + 2 * η) * w756867 K ≤ w756867 K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← w385863 hle]
  linarith

end w439130.w873140
