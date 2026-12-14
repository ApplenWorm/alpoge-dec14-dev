import P.M45589
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem w439676 (w475316 : w149117) {𝔫 𝔪 : Lie (g + r)} {T : w300491 (g + r)} (a : w228282.w496948 𝔫 T) (b : w228282.w496948 𝔪 T) (c : 𝔪 ≤ 𝔫.normalizer)
    (d : w228282.v460018 𝔫 T ⊆ w228282.v460018 𝔪 T) : w228282.v460018 (𝔫 ⊔ 𝔪) T ⊆ w228282.v460018 𝔪 T := by
  obtain ⟨-, -, -, e, f⟩ := (w475316 g r 𝔫 T a).2.2.2.1 𝔪 b
  refine ((w475316 g r _ T (f c).1).2.2.2.1 𝔪 b).2.2.2.1.2 ?_
  have := (f c).2
  have := e.1 d
  rw [inf_eq_right.2 le_sup_right]
  omega

theorem w007388 {𝔞 𝔟 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔟) {Y Z : v460876 g ℂ} (y : Y ∈ w228282.v015092 𝔞)
    (z : Z ∈ w228282.v015092 𝔟) : Y * Z - Z * Y ∈ w228282.v015092 𝔟 :=
  w593714 (U := 𝔞.toSubmodule) (V := 𝔟.toSubmodule) (W := 𝔟.toSubmodule) h Y y Z z
theorem w348362 {f : Fin g₀ → Fin g} (hf : Function.Injective f) (𝔩 : Lie g) :
    ∃ 𝔠 : Lie g₀, (∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩) ∧ ∀ x, x ∈ w228282.v015092 𝔠 ↔ up f x ∈ w228282.v015092 𝔩 := by
  obtain ⟨𝔠, hc⟩ : ∃ 𝔠 : Lie g₀, ∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩 :=
    ⟨w249103 (fun x => up f x ∈ 𝔩) (by rw [w972818]; exact zero_mem _) (fun x y a b => by rw [w759210]; exact add_mem a b)
      (fun c x a => by rw [w642625]; exact 𝔩.smul_mem c a)
      (fun x y a b => by rw [w548546, ← w347699 hf, ← w347699 hf]; exact w922871 a b), fun _ => Iff.rfl⟩
  exact ⟨𝔠, hc, fun x => by simp only [w971400, hc, w215593]⟩
theorem w351039 {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (nil : w146726 f 𝔫) {n : v460876 (g + r) ℂ} (h : n ∈ w228282.v015092 𝔫) (x y) :
    n (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) y = 0 ∧ n y (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨A, a, rfl⟩ := h
    obtain ⟨-, -, b, c⟩ := nil A a
    rw [w038780] at b
    rw [w049358] at c
    exact ⟨Rat.cast_eq_zero.2 (congrFun (congrFun b x) y), Rat.cast_eq_zero.2 (congrFun (congrFun c y) x)⟩
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem w742146 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, h a ≠ f b) (A : v460876 g₀ R)
    (x y) : up f A (Sum.map h h x) y = 0 ∧ up f A y (Sum.map h h x) = 0 := by
  have a : (v133105 R h)ᵀ * up f A = 0 := by simp [up, ← Matrix.mul_assoc, w418196 d]
  have b : up f A * v133105 R h = 0 := by simp [up, Matrix.mul_assoc, w418196 fun x y => (d y x).symm]
  rw [w038780] at a
  rw [w049358] at b
  exact ⟨congrFun (congrFun a x) y, congrFun (congrFun b y) x⟩
theorem w238708 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} {X : v460876 g R}
    (z : ∀ x y, X (Sum.map f f x) (Sum.map h h y) = 0) : up f 1 * X * up h 1 = 0 := by
  have : (v133105 R f)ᵀ * (X * v133105 R h) = 0 := by rw [w049358, w038780]; exact Matrix.ext z
  rw [up, up, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, Matrix.mul_assoc (v133105 R f), this,
    Matrix.mul_zero, Matrix.zero_mul]
theorem v816448 (E : Ext) {𝔫 : Lie ((g₀ + g₁) + r)} (nil : w146726 (Fin.castAdd g₁) 𝔫) {W : w300491 ((g₀ + g₁) + r)}
    (w487940 : W ∈ w982834 (g₀ + g₁) r) {A : v460876 (g₀ + r) ℂ} (n : w779923 W - up (ih r (Fin.castAdd g₁)) A ∈ w228282.v015092 𝔫) :
    w040329 (v918804 W) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * w040329 (v918804 W) := by
  obtain ⟨v, S, -, e, -⟩ := w651467 E w487940
  have pu : ∀ x y, w779923 W (Sum.map (Fin.castAdd r) (Fin.castAdd r) x) (Sum.map (Fin.castAdd r) (Fin.castAdd r) y) =
      w040329 (v918804 W) x y := fun x y => congrFun (congrFun
    ((congrArg w769232 e).trans ((E.w222759.1 _ r).1 ℂ I 0 0 _ 0 v 0 S 0).2.2.1) x) y
  have d := w742146 (w433845 (r := r) fun (x : Fin g₁) (y : Fin g₀) => (w134549 y x).symm) A
  have z : ∀ x y, w040329 (v918804 W) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) = 0 ∧
      w040329 (v918804 W) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) = 0 :=
    fun x y => by
      have := w351039 nil n x (Sum.map (Fin.castAdd r ∘ Fin.natAdd g₀) (Fin.castAdd r ∘ Fin.natAdd g₀) y)
      rw [Matrix.sub_apply, Matrix.sub_apply, (d y _).1, (d y _).2, sub_zero, sub_zero, ← Sum.map_map, ← Sum.map_map, pu,
        pu] at this
      exact_mod_cast this
  have w223984 := w238708 fun x y => (z x y).1
  have y2 := w238708 fun x y => (z y x).2
  have o := eq_sub_of_add_eq (w335025 (R := ℝ) g₀ g₁)
  rw [o] at w223984 y2
  linear_combination (norm := noncomm_ring) w223984 - y2

theorem w369127 : w152454 := by
  intro E w475316 w021248 _ hD g₀ g₁ r T₀ w284486 T₁ T₁' N Y 𝔨 B w395336 B' L 𝔲 t t' a a' hu ins ⟨𝔞, N₀, hN, ad, sz, fib⟩
  have hf := Fin.castAdd_injective g₀ g₁
  have hh := Fin.natAdd_injective g₁ g₀
  have hi := w510709 (r := r) hf
  have w743280 := E.w222759.2.2.2.2.1
  have w382937 := ((w021248 g₀ r g₀ r).1 w284486 T₀).1.1 ad.1
  have nil := w440148 E t.1 hh w134549
  have base : ∀ X₀ ∈ w982834 g₀ r, ∀ X₁ ∈ w982834 g₁ r, w779923 (w398810 X₀ X₁) - up (ih r (Fin.castAdd g₁)) (w779923 X₀) =
      up (ih r (Fin.natAdd g₀)) (w779923 X₁ - I • w228282.toC (v599993 g₁ r)) := fun X₀ x X₁ y => by
    rw [((hD g₀ g₁ r).1 X₀ x X₁ y).2.2.2.2.1, w548546, w642625, ← w474207, v599993, v599993, w865639, w972818, Matrix.mul_zero]
    abel
  have w173738 := (w737639 (w510709 hh)).2 ⟨_, w853302 E t.1 a, base _ w382937.2 _ a.1⟩
  have na' := (w737639 (w510709 hh)).2 ⟨_, w853302 E t'.1 a', base _ w382937.1 _ a'.1⟩
  have w845128 := ((hD g₀ g₁ r).1 _ w382937.2 _ a.1).1
  have ma' := ((hD g₀ g₁ r).1 _ w382937.1 _ a'.1).1
  have gb : ∀ {G : ℕ} {X X' : w300491 (G + r)}, X ∈ w982834 G r → X' ∈ w982834 G r →
      w228578 X X' ∈ w982834 _ _ ∧ w779923 (w228578 X X') = w496204 (w779923 X) (w779923 X') := fun x y =>
    ⟨((w021248 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((w021248 _ r _ r).1 _ _).2.2 (((w021248 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, w729349⟩ := w193539 hf nil (w440148 E t'.1 hh w134549) ad.2.1 (w622667 sz (Nat.le_add_left N₀ N))
    (w799569 (w635354 (w510709 hh) (w070587 E t)) (Nat.le_add_right N N₀))
    (w799569 (w635354 (w510709 hh) (w070587 E t')) (Nat.le_add_right N N₀))
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb ma' w845128).1, par, (gb ma' w845128).2 ▸ (w729349 _ _).2
    ⟨_, _, (gb w382937.1 w382937.2).2 ▸ ad.2.2, na', w173738⟩⟩, z, fun U ⟨mU, hU⟩ W w487940 w653472 => ?_⟩
  obtain ⟨A', A, hA, n', n⟩ := (w729349 _ _).1 ((gb mU w487940).2 ▸ w653472.2.2)
  have w419095 := w463892 hu t.1.2.1
  have w977210 : v482476 g₀ L ≤ v482476 g₀ (𝔲 ⊔ L) := fun _ x =>
    ((w933283 E).1 x).elim fun S s => (w933283 E).2 ⟨S, Submodule.mem_sup_right s.1, s.2⟩
  obtain ⟨X', mX', rfl, w543101⟩ : ∃ X' ∈ w982834 g₀ r, w779923 X' = A' ∧ w779923 X' - w779923 w284486 ∈ w228282.v015092 (v482476 g₀ (𝔲 ⊔ L)) := by
    obtain ⟨S, s, e⟩ := (w980790 E).1 hU
    have x : A' - w779923 w284486 ∈ w228282.v015092 (v482476 g₀ (𝔲 ⊔ L)) := by
      have := add_mem ((w980790 E (g := g₀)).2 ⟨S, w414560 le_sup_left s, rfl⟩)
        (w819045 w977210 (w842803 E t'.1 hh w134549 (sub_mem na' n')))
      have e' := congrArg (w807418 (ih r (Fin.castAdd g₁))) e
      rw [w716747, map_zero, Matrix.mul_zero] at e'
      rw [← e'] at this
      simp only [map_sub, w140957 hi] at this
      convert this using 1
      abel
    obtain ⟨S', s', e'⟩ := (w980790 E).1 x
    obtain ⟨X', y, w⟩ := w809121 E w382937.1 (w173464 w419095 s')
    have : w779923 X' = A' := by rw [w, ← e', add_sub_cancel]
    exact ⟨X', y, this, this ▸ x⟩
  obtain ⟨X, w125775, rfl⟩ : ∃ X ∈ w982834 g₀ r, w779923 X = A := by
    obtain ⟨X₀, x₀, X₁, x₁, rfl⟩ := (hD g₀ g₁ r).2 W w487940 (v816448 E nil w487940 n)
    obtain ⟨v₁, S₁, s₁, -, e₁⟩ := w651467 E x₁
    obtain ⟨S₂, s₂, e₂⟩ := (w980790 E).1 (w842803 E t.1 hh w134549 n)
    obtain ⟨X, x, w⟩ := w809121 E x₀ (s₁.sub (w173464 t.1.2.1 s₂))
    have w694113 := congrArg (w807418 (ih r (Fin.castAdd g₁))) (base _ x₀ _ x₁)
    rw [e₁, w040847 w134549] at w694113
    rw [map_sub, w140957 hi] at e₂ w694113
    refine ⟨X, x, w.trans ?_⟩
    have := w979114 (0 : ℂ) 0 0 0 (0 : w228282.w772616 g₀ r ℂ) 0 S₁ S₂ E.w222759.1
    simp only [sub_self] at this
    rw [← this, ← e₂, ← w694113]
    abel
  have w943191 := (fib X' ⟨mX', w543101⟩ X w125775 ⟨(gb mX' w125775).1, ad.2.1, (gb mX' w125775).2 ▸ hA⟩).2
  obtain ⟨p1, p2, -, -, -, w042049⟩ := (w743280 g₀ r).2.2 T₀ w382937.2
  obtain ⟨w087246, -, w105579, w358612, -, w862949⟩ := (w743280 _ r).2.2 _ w845128
  have w153357 : ∀ x ∈ w860810 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L), w155687 x := fun x y => w642562.G.w294847.2 ⟨0, (nil x y).1⟩
  have w831843 : w228282.w496948 (w860810 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) (w398810 T₀ T₁) := ⟨w845128, w153357, fun x y => by
    have := add_mem (w007388 (w543863 hf nil p1.2.1) ((w737639 hi).2 ⟨_, p1.2.2, rfl⟩) (w382815 y))
      (w007388 (fun _ a _ b => w922871 a b) w173738 (w382815 y))
    convert this using 1
    noncomm_ring⟩
  have w012213 : ∀ S : w599178 r ℚ, up (ih r (Fin.castAdd g₁)) (v602622 0 0 (0 : w228282.w772616 g₀ r ℚ) S) = v602622 0 0 0 S := fun S => by
    rw [w865639, w972818, Matrix.mul_zero]
  refine w439676 w475316 w831843 (w105579 _ (w862949 𝔲 hu).1).1 (sup_le ((w358612 _ w153357).1 w831843) fun x y => w960584.2 ?_)
    (fun x y => ⟨y.1, w819045 le_sup_left (ins y).2⟩) ⟨w487940, ?_⟩
  · obtain ⟨S, s, rfl⟩ := (w933283 E).1 y
    exact w543863 hf nil (w042049 𝔲 hu).2.1.2.1 _ ((w651348 hi).2 ⟨_, (w933283 E).2 ⟨S, s, rfl⟩, (w012213 S).symm⟩)
  obtain ⟨𝔠, hc, cc⟩ := w348362 hi (w860810 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ w240665 𝔲 (w398810 T₀ T₁))
  have l1 : w860810 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ≤ _ ⊔ w240665 𝔲 (w398810 T₀ T₁) := le_sup_left
  have w079641 : w240665 𝔲 (w398810 T₀ T₁) ≤ w860810 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ _ := le_sup_right
  have w166225 : v482476 (g₀ + g₁) 𝔲 ≤ w240665 𝔲 (w398810 T₀ T₁) := le_sup_right
  have le : w240665 (𝔲 ⊔ L) T₀ ≤ 𝔠 := sup_le (p2 _ ((cc _).2 (by
    simpa using sub_mem (w819045 w079641 (w862949 𝔲 hu).1.2.2) (w819045 l1 w173738)))) fun x y => by
    obtain ⟨_, s0, rfl⟩ := (w933283 E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    have := w659188 (0 : ℚ) 0 0 0 (0 : w228282.w772616 (g₀ + g₁) r ℚ) 0 S S' E.w222759.1
    simp only [add_zero] at this
    refine (hc _).2 ?_
    rw [w012213, ← this]
    exact add_mem (w079641 (w166225 ((w933283 E).2 ⟨S, s, rfl⟩))) (l1
      ((w651348 (w510709 hh)).2 ⟨_, (w048193 E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, S', s', rfl⟩, by
        rw [w865639, w972818, Matrix.mul_zero]⟩))
  have := add_mem ((cc _).1 (w819045 le w943191)) (w819045 l1 (sub_mem n w173738))
  convert this using 1
  rw [w548546]
  abel
end w228282.w580425
