import P.M80341

set_option autoImplicit false
noncomputable section
namespace w581521.Top.w348581
open MvPolynomial Module Matrix w581521.L w581521.w234091 w581521.w234091.w566471
open w810138 (w478944)
open w810138.F (w340002)

variable {D D' : w063846} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : w295602 D'.n ℝ}
theorem v076777 (fib : w811979) (w059456 : F.w406020) (pd : v499387) (lp : w689893) (w159225 : w628073) (sp : w792789) (w384715 : w356848) (C : D.v410370) (C' : D'.v410370)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (w481399 : ad D'.L ℝ z * w343542 α = 0 ∧ D'.w107538 (D'.v804134 z) = ⊥) (mem : ∀ y ∈ D.X, w343542 α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y ∈ D.X, ∀ (k : w559729) η, FiniteDimensional ℚ k → 0 ≤ η → w357067 k η (C.θ 3 y) → ∃ k' : w559729, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ w357067 k' (c * (η + 1)) (C'.θ 3 (w343542 α *ᵥ y + z)) := by
  obtain ⟨E, e, w855738⟩ := pd D D'
  obtain ⟨U, -, -, hU⟩ := (sp D).1
  obtain ⟨G, w779923⟩ := (w159225 D D' E e w855738).1 U α
  have w365639 := ((w159225 D D' E e w855738).2.2 U α G w779923).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (w059456 D).2.2 ⊤ D.y₀
    ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, w889875⟩⟩
  obtain ⟨w738687, w072722⟩ := w855274 lie w481399 cm (mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, w309973⟩ := w384715 D D' E e w855738 C C' 3 U α G y₁ _ three_pos dvd_rfl w072722 w779923
  replace w309973 := w309973 cm w738687
  have f1 := v288850 (z := z) e lp w855738 w365639 y₁
  have f2 : ∀ y ∈ D.X, v780494 e y (w343542 α *ᵥ y + z) ∈ w059429 (E.w499190 3) (E.v460018 G (v780494 e y₁ (w343542 α *ᵥ y₁ + z))) := fun y hy => by
    refine v286093.w828154 _ _ ⟨(w855738.2.1 _ _).2 ⟨hy, mem y hy⟩, ?_⟩
    rw [w131333, w365639, add_sub_add_right_eq_sub, mulVec_sub]
    exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
  generalize w059429 (E.w499190 3) (E.v460018 G (v780494 e y₁ (w343542 α *ᵥ y₁ + z))) = W at t2 w309973 f1 f2
  replace t2 : ∀ τ, τ ∈ W ↔ τ ∈ E.X ∧ ∀ f ∈ T, f τ = 0 := fun τ => by rw [t2]; rfl
  obtain ⟨π, π', p1, p2, w042049⟩ : ∃ (π : w295602 E.n ℝ → w295602 D.n ℝ) (π' : w295602 E.n ℝ → w295602 D'.n ℝ), (∀ x x', π (v780494 e x x') = x ∧
      π' (v780494 e x x') = x') ∧ (∀ w, v780494 e (π w) (π' w) = w) ∧
        w228768 e (C.θ 3) (C'.θ 3) = fun w => v458770 (C.θ 3 (π w)) (C'.θ 3 (π' w)) :=
    ⟨fun w i => w (e (.inl i)), fun w i => w (e (.inr i)), fun x x' => ⟨w556606 e x x', w682564 e x x'⟩, w942168 e, w273555 e _ _⟩
  rw [w042049] at w309973 t1
  have hW : ∀ τ ∈ W, π τ ∈ D.X ∧ π' τ ∈ D'.X := fun τ h => (w855738.2.1 _ _).1 (by rw [p2]; exact ((t2 τ).1 h).1)
  obtain ⟨c, hc⟩ := v537254 fib (C.base 3 three_pos dvd_rfl).1.model (C'.base 3 three_pos dvd_rfl).1.model hW w309973 fun x hx => by
    refine (f1 x).mono ?_
    rintro x' ⟨h1, h2⟩
    refine Set.mem_setOf.2 ((t2 (v780494 e x x')).2 ⟨(w855738.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩)
    have b := fun τ b => ((t2 τ).1 b).2 f hf
    obtain ⟨k, P, a, -, rfl⟩ := t1 hf
    simp only [p1]
    exact h2 k P a b
  refine ⟨c, fun y hy => ?_⟩
  simpa only [p1] using hc _ (f2 y hy)

open IntermediateField in
theorem w102650 (fib : w811979) (w059456 : F.w406020) (pd : v499387) (lp : w689893) (w159225 : w628073) (sp : w792789) (w384715 : w356848) (C : D.v410370) (C' : D'.v410370)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (w481399 : ad D'.L ℝ z * w343542 α = 0 ∧ D'.w107538 (D'.v804134 z) = ⊥) (mem : ∀ y ∈ D.X, w343542 α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y k η, C.w231743 k y → C.v489348 k y η → ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧
      C'.w231743 k' (w343542 α *ᵥ y + z) ∧ C'.v489348 k' (w343542 α *ᵥ y + z) (c * (η + 1)) := by
  obtain ⟨c, hc⟩ := v076777 fib w059456 pd lp w159225 sp w384715 C C' lie w481399 mem
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  refine ⟨c * finrank ℚ ℚ⟮C'.ζ 3⟯, fun y k η ⟨hy, w331580, _, _⟩ ⟨h0, s, s0, hs⟩ => ?_⟩
  have h1 := add_nonneg h0 zero_le_one
  obtain ⟨k', w747348, w583709, w462446, s', s1, w810668⟩ := hc y hy (ℚ⟮C'.ζ 3⟯ ⊔ k) η inferInstance h0 ⟨s, s0, fun i => ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩
  have l : c ≤ c * finrank ℚ ℚ⟮C'.ζ 3⟯ := Nat.le_mul_of_pos_right c finrank_pos
  refine ⟨k', le_sup_right.trans w747348, w462446.trans ((Nat.mul_le_mul_left c (finrank_sup_le _ _)).trans_eq (mul_assoc _ _ _).symm),
    ⟨mem y hy, w583709, w747348 (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i j => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h1, s', s1, fun i => ⟨(w810668 i).1, (w810668 i).2.1, fun σ => ((w810668 i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) h1))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (w810668 i).1 (w810668 j).1

theorem v201174 (fib : w811979) (w059456 : F.w406020) (pd : v499387) (lp : w689893) (w159225 : w628073) (sp : w792789) (w384715 : w356848) : w705812 :=
  fun _ _ C C' _ _ h => w102650 fib w059456 pd lp w159225 sp w384715 C C' h.lie h.w481399 h.mem

end w581521.Top.w348581
