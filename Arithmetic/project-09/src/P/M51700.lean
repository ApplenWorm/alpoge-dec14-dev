import P.M62012

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w497490
open w357961 w357961.w560388 w357961.w560388.w779380
open w322504 v747052

theorem w949944 : w030406 := by
  intro w153129 w555794 w481141
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := w602720.w430413 hT
  have wide : (Fintype.card (w846893.v973332 dep) : ℝ) * 1 ≤ Fintype.card (w846893.v973332 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ with w425588
  have below := S.w752206 h z T θ
  have w650123 := w602720.w172157 S t (w602720.w896499 S z T (show θ' ≤ θ by linarith))
  have w881442 := w919496.w654087 (S.w626286 t (S.w824822 z T θ)) (S.v804134 t (S.w421557 z T θ')) (S.v804134 t (S.w421557 z T θ))
  rw [w919496.w640794 _ (S.v804134 t (S.w421557 z T θ')), w919496.w217093 below, w919496.w217093 w650123] at w881442
  simp only [w230914, w602720.w357344, w602720.w338527] at w881442
  have len := (abs_le.1 (w153129 dep C₀ S hε t h _ (S.w064603 z T θ).1 (S.w064603 z T θ).2)).2
  have w185648 := S.w598321 z T θ
  have flat := (abs_le.1 (w602720.w100459 S (fun β => w344779 (v834982 dep T) β)
    (θ + Fintype.card (w846893.v973332 dep) * S.P.Δ))).2
  have cut := (w602720.w433690 S _ (c := θ + Fintype.card (w846893.v973332 dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (w555794 dep S _ θ' hτ)
  have low := w602720.w641486 h hτ θ'
  have high := w481141 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : w002476 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P = w353513 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P +
      20 * (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.ε * S.X.w702372 S.P + w022712 (o097893 dep) * S.P.ε * S.X.w702372 S.P +
      w752234 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P + 2 * (2 * |C₀| * S.P.ε * S.X.w702372 S.P) := by
    simp only [w002476, o097893]; ring
  show _ ≤ w002476 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P
  rw [split]
  linarith

theorem w324108 : w123480 := by
  intro w153129 w324757 w481141
  intro ι _ _ dep C₀ S hε t h ω γ hω w755921
  have hτ : w602720.w654877 fun β : w846893.v973332 dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, w755921.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (w846893.v973332 dep) : ℝ) * 1 ≤ Fintype.card (w846893.v973332 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨w755921.choose⟩)
  show _ ≤ w155441 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P
  rw [w919496.w640794, w919496.w217093 (S.w894821 h ω γ), w230914, w230914, w602720.w357344]
  have len := (abs_le.1 (w153129 dep C₀ S hε t h _ (S.w761950 ω γ).1 (S.w761950 ω γ).2)).2
  have w185648 := S.w718334 ω γ
  have flat := (abs_le.1 (w602720.w100459 S (fun β => ω β.1.1) (γ - 1))).1
  have w012600 := (abs_le.1 (w324757 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (w602720.w445104 S ω γ) (w694147.w919790 (S.v382616 t))
  have high := w481141 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [w230914] at dim
  have split : w155441 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P = w353513 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P +
      20 * (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.ε * S.X.w702372 S.P + w491053 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P +
      w752234 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P := by
    simp only [w155441, o097893]; ring
  rw [split]
  linarith

section w177096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w921515 (S : w342987 dep) :
    Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N) = Fintype.card (w529675 S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem w045215 (S : w342987 dep) : 0 < Fintype.card (w529675 S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [w846893.w935783] using S.w161285⟩⟩
theorem w651033 (S : w342987 dep) (b b' : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) :
    0 ≤ w850890 b b' ∧ w850890 b b' ≤ Fintype.card (w529675 S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (w646443 S.p) b' : ℝ) ≤ Module.finrank (w646443 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (w646443 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (w529675 S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (w921515 S))
  rw [w850890]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (w646443 S.p) b')]
theorem w920351 (S : w342987 dep) (t : w846893.v973332 dep → ℕ)
    (b b' : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P| ≤ e) :
    |w850890 b b' * w553964 (S.v382616 t) -
      S.X.w702372 S.P * (w850890 b b' / Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (w529675 S.p dep S.P.N) := Nat.cast_pos.2 (w045215 S)
  obtain ⟨low, high⟩ := w651033 S b b'
  have factor : w850890 b b' * w553964 (S.v382616 t) - S.X.w702372 S.P * (w850890 b b' / Fintype.card (w529675 S.p dep S.P.N)) =
      w850890 b b' / Fintype.card (w529675 S.p dep S.P.N) *
        (Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P) := by
    field_simp
  rw [w921515 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem w390677 (S : w342987 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.w702372 S.P ≤ C' * S.P.ε * S.X.w702372 S.P := by
  gcongr
  exacts [S.w309776.le, S.ok.ε_pos.le]

theorem w972060 (w793623 : w300378) (w588247 : w649467) (dep : ι → ℕ) (C₀ : ℝ) (S : w342987 dep) (hS : S.P.ε ≤ 1)
    (t : w846893.v973332 dep → ℕ) (ht : S.v893965 t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.v129527 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      w919496.v560712 (S.w626286 t Z) (S.v804134 t b) ≤ max (w002476 (o097893 dep) C₀) (w155441 (o097893 dep) C₀) * S.P.ε * S.X.w702372 S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.w064603 z T θ, (w793623 dep C₀ S hS t ht z T θ hT).trans (w390677 S (le_max_left _ _))⟩
  · exact ⟨S.w761950 ω γ, (w588247 dep C₀ S hS t ht ω γ h₁ h₂).trans (w390677 S (le_max_right _ _))⟩
end w177096

theorem w261792 : w405530 := by
  intro w467954 w793623 w588247 w153129 w324757
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : w981723 (o097893 dep) = 6 * max (max (max (w002476 (o097893 dep) (v130047 (o097893 dep))) (w155441 (o097893 dep) (v130047 (o097893 dep))))
      (w353513 (o097893 dep) (v130047 (o097893 dep)))) (w491053 (o097893 dep) (v130047 (o097893 dep))) := rfl
  show _ ≤ w981723 (o097893 dep) * (w756867 x + w756867 y) * S.P.ε * S.X.w702372 S.P
  rw [hD]
  set C := max (max (max (w002476 (o097893 dep) (v130047 (o097893 dep))) (w155441 (o097893 dep) (v130047 (o097893 dep))))
      (w353513 (o097893 dep) (v130047 (o097893 dep)))) (w491053 (o097893 dep) (v130047 (o097893 dep))) with hC
  obtain ⟨t, ht⟩ := w467954 dep S hS
  have w223371 : ∀ a, S.Pair (Z a) (b a) → (S.X.v129527 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      w919496.v560712 (S.w626286 t (Z a)) (S.v804134 t (b a)) ≤ C * S.P.ε * S.X.w702372 S.P := fun a pa =>
    have hp := w972060 w793623 w588247 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (w390677 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have w741925 : ∀ Z', S.X.v129527 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |w553964 (S.w626286 t Z') - (w553964 Z' - w553964 (S.X.v129527 S.P))| ≤ C * S.P.ε * S.X.w702372 S.P := fun Z' h₁ h₂ =>
    (w153129 dep _ S hS t ht Z' h₁ h₂).trans (w390677 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (w324757 dep _ S hS t ht).trans (w390677 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.w702372 S.P)
  have w395860 := w110972 (f := S.w626286 t) (b := fun a => S.v804134 t (b a)) (fun Z _ => S.w940497 t Z) w741925
    (hx.mono fun a => w223371 a) (hy.mono fun a => w223371 a)
  have w877941 := w920351 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.w702372 S.P := (abs_nonneg _).trans w877941
  have size : (1 : ℝ) ≤ w756867 x + w756867 y := by exact_mod_cast (w548518 x).trans (Nat.le_add_right ..)
  rw [S.w176825] at w395860
  calc _ ≤ _ := abs_sub_le _ (w850890 (x.eval b) (y.eval b) * w553964 (S.v382616 t)) _
    _ ≤ 5 * (w756867 x + w756867 y) * (C * S.P.ε * S.X.w702372 S.P) + (w756867 x + w756867 y) * (C * S.P.ε * S.X.w702372 S.P) :=
      add_le_add w395860 (w877941.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end w439130.E.w497490
