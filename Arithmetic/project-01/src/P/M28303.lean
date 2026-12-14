import P.M21679
import P.M53587
import P.M49949

set_option autoImplicit false

noncomputable section
namespace w810138.w052580
open w439130.w611278 Matrix Complex MvPolynomial

variable {g : ℕ}

theorem w958366 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl

theorem w158689 (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩

theorem w714227 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _

theorem w228187 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← exp_int_mul]; congr 1; ring

theorem w416130 {M : ℕ} (τ : w300491 g) (y : w613553 g → ℚ) (c : w935068 g M) (p q : Fin g → ℤ)
    (ha : ∀ j, -(y (.inr j) : ℂ) = ((c.1 j : ℕ) : ℂ) / M + p j)
    (hb : ∀ j, (y (.inl j) : ℂ) = ((c.2 j : ℕ) : ℂ) / M + q j) :
    w456816 τ y = ex (∑ j, ((y (.inr j) : ℂ) * (y (.inl j) : ℂ) / 2 + ((c.1 j : ℕ) : ℂ) / M * q j)) *
      w667951 M τ c := by
  rw [w456816, w667951, w304546, ← tsum_mul_left, ← (Equiv.addRight p).tsum_eq
    (fun n : Fin g → ℤ => ex _ * _)]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) =
      fun j => (((Equiv.addRight p n) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    ext j
    rw [ha j]; simp only [Equiv.coe_addRight, Pi.add_apply]; push_cast; ring
  simp only []
  rw [← hu, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j + p j) * q j, ?_⟩
  have e1 : ((fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (y (.inl j) : ℂ)) -
      ((fun j => -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (y (.inl j) : ℂ)) / 2 =
      ∑ j, ((y (.inr j) : ℂ) * (y (.inl j) : ℂ) / 2 + ((c.1 j : ℕ) : ℂ) / M * q j) +
      ((fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) +
      ∑ j, ((n j : ℂ) + p j) * q j := by
    simp only [dotProduct, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.zero_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((n j : ℂ) - (y (.inr j) : ℂ)) * hb j + (q j : ℂ) * ha j
  push_cast
  linear_combination (2 * Real.pi * I) * e1

section Level
variable {M : ℕ} [NeZero M]

def v157470 : w529675 g M ≃ w935068 g M where
  toFun c := (fun j => -c (.inr j), fun j => c (.inl j))
  invFun c := Sum.elim c.2 fun j => -c.1 j
  left_inv c := by ext (j | j) <;> simp
  right_inv c := by ext j <;> simp

def v407895 (c : w529675 g M) : ℂ := ex ((∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ) / (2 * M ^ 2))

omit [NeZero M] in
theorem w472814 (c : w529675 g M) : v407895 c ≠ 0 := w714227 _

theorem w145105 (c : w529675 g M) : v407895 c ^ (8 * M ^ 2) = 1 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [v407895, ← zpow_natCast, ← w228187, ← w158689 (4 * (∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ))]
  congr 1
  generalize (∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ) = S
  push_cast; field_simp; ring

theorem w664587 (c : w529675 g M) : ‖v407895 c‖ = 1 :=
  norm_eq_one_of_pow_eq_one (w145105 c) (by have := NeZero.ne M; positivity)

theorem w920555 (a : Fin M) : ((a : ℕ) = 0 ∧ ((-a : Fin M) : ℕ) = 0) ∨ ((-a : Fin M) : ℕ) + a = M := by
  have h : ((-a : Fin M) : ℕ) = (M - a) % M := Fin.val_neg' a
  have := a.2
  rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
  · left; rw [h, h0]; simp
  · right; rw [h, Nat.mod_eq_of_lt (by omega)]; omega

theorem w243383 (τ : w300491 g) (c : w529675 g M) : w814753 M τ c = v407895 c * w667951 M τ (v157470 c) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [w814753, w416130 τ _ (v157470 c) (fun j => if (c (.inr j) : ℕ) = 0 then 0 else -1) 0]
  · congr 2
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    field_simp
  · intro j
    show _ = (((-c (.inr j) : Fin M) : ℕ) : ℂ) / M + _
    rcases w920555 (c (.inr j)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr j) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr j)).2; omega
      have h' : (((-c (.inr j) : Fin M) : ℕ) : ℂ) + (c (.inr j) : ℕ) = M := by exact_mod_cast h
      rw [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  · intro j
    show _ = ((c (.inl j) : ℕ) : ℂ) / M + _
    simp

theorem w377631 (a : Fin M) (h : M ∣ 4 * (a : ℕ)) :
    M ∣ 4 * ((-a : Fin M) : ℕ) ∧ 4 * ((-a : Fin M) : ℕ) / M % 2 = 4 * (a : ℕ) / M % 2 := by
  have hM := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases w920555 a with ⟨h1, h2⟩ | h1
  · simp [h1, h2]
  · obtain ⟨t, ht⟩ := h
    have w404545 : t < 4 := by
      have := a.2
      by_contra hc
      have : M * 4 ≤ M * t := Nat.mul_le_mul_left _ (by omega)
      omega
    have e : 4 * ((-a : Fin M) : ℕ) = M * (4 - t) := by
      rw [Nat.mul_sub]; omega
    rw [e, ht, Nat.mul_div_cancel_left _ hM, Nat.mul_div_cancel_left _ hM]
    exact ⟨⟨_, rfl⟩, by omega⟩

theorem w781143 {α α' β β' : Type} (e : α ≃ α') (w : β ≃ β') {f : α → β} {f' : α' → β'} {T : Set α}
    {S : Set β} {S' : Set β'} (h : ∀ c ∈ T, f' (e c) = w (f c)) (hS : ∀ x, w x ∈ S' ↔ x ∈ S) :
    Set.BijOn f T S ↔ Set.BijOn f' (e '' T) S' := by
  constructor
  · rintro ⟨m, i, s⟩
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      rw [h c hc, hS]; exact m hc
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
      rw [h c hc, h d hd] at hcd
      rw [i hc hd (w.injective hcd)]
    · obtain ⟨c, hc, e1⟩ := s ((hS (w.symm y)).1 (by simpa using hy))
      exact ⟨e c, ⟨c, hc, rfl⟩, by rw [h c hc, e1, w.apply_symm_apply]⟩
  · rintro ⟨m, i, s⟩
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_, fun y hy => ?_⟩
    · rw [← hS, ← h c hc]; exact m ⟨c, hc, rfl⟩
    · exact e.injective (i ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ (by rw [h c hc, h d hd, hcd]))
    · obtain ⟨_, ⟨c, hc, rfl⟩, e1⟩ := s ((hS y).2 hy)
      exact ⟨c, hc, w.injective (by rw [← h c hc, e1])⟩

theorem w418897 (T : Finset (w529675 g M)) : w293704 T ↔ w699993 M (T.map v157470.toEmbedding) := by
  have hq : (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ↔ ∀ c ∈ T.map v157470.toEmbedding, w451533 M c := by
    rw [Finset.forall_mem_map]
    refine forall₂_congr fun c _ => ⟨fun h j => ⟨(w377631 _ (h _)).1, h _⟩, fun h i => ?_⟩
    rcases i with j | j
    · exact (h j).2
    · have := (w377631 _ (h j).1).1
      rwa [show -(v157470.toEmbedding c).1 j = c (.inr j) from neg_neg _] at this
  rw [w293704, w699993, ← hq]
  refine and_congr_right fun h => ?_
  rw [Finset.coe_map]
  refine w781143 v157470 ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _)) (fun c hc => ?_)
    fun x => ⟨fun hx i => ?_, fun hx j => ⟨hx (.inr j), hx (.inl j)⟩⟩
  · exact Prod.ext (funext fun j => (w377631 _ (h c hc (.inr j))).2) rfl
  · rcases i with j | j
    · exact (hx j).2
    · exact (hx j).1

theorem w627563 (T : Finset (w935068 g M)) (h : w699993 M T) :
    w293704 (T.map v157470.symm.toEmbedding) ∧ (T.map v157470.symm.toEmbedding).map v157470.toEmbedding = T := by
  have e : (T.map (v157470 (g := g)).symm.toEmbedding).map v157470.toEmbedding = T := by ext c; simp
  exact ⟨(w418897 _).2 (by rwa [e]), e⟩

omit [NeZero M] in
theorem w394781 {T : Finset (w529675 g M)} (h : w293704 T) : T.card = 4 ^ g := by
  have h2 := h.2
  have e : {e : w613553 g → ℕ | ∀ i, e i < 2} = ↑(Fintype.piFinset fun _ : w613553 g => Finset.range 2) := by
    ext x; simp
  rw [e] at h2
  rw [Finset.card_nbij _ h2.1 h2.2.1 h2.2.2, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  rw [pow_add, ← mul_pow]; rfl

def tow151962 : (w529675 g M → ℂ) →ₗ[ℂ] w935068 g M → ℂ :=
  LinearMap.pi fun c => (v407895 (v157470.symm c))⁻¹ • LinearMap.proj (v157470.symm c)

theorem w495821 (x : w529675 g M → ℂ) (i : w529675 g M) : v407895 i * tow151962 x (v157470 i) = x i := by
  simp [tow151962, w472814]

theorem w498016 (τ : w300491 g) : tow151962 (w814753 M τ) = w667951 M τ := by
  ext c
  obtain ⟨i, rfl⟩ := v157470.surjective c
  exact mul_left_cancel₀ (w472814 i) (by rw [w495821, w243383])

theorem w276592 : Function.Injective (tow151962 : (w529675 g M → ℂ) → _) := fun x y h =>
  funext fun i => by rw [← w495821 x, ← w495821 y, h]

theorem prod_eq (x : w529675 g M → ℂ) (T : Finset (w529675 g M)) :
    ∏ i ∈ T, x i = (∏ i ∈ T, v407895 i) * eval (tow151962 x) (w787330 (T.map v157470.toEmbedding)) := by
  rw [w787330, map_prod, Finset.prod_map, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [eval_X]; exact (w495821 x i).symm

theorem w294847 (τ τ' : w300491 g) : w478944 (w814753 M τ) (w814753 M τ') ↔
    ∃ κ : ℂ, κ ≠ 0 ∧ w667951 M τ' = κ • w667951 M τ := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← w498016, ← w498016, ← map_smul, w276592.eq_iff]

end Level

theorem w747929 {ι : Type} (P : MvPolynomial ι ℂ) (v : ι → ℂ) (h : ∀ s : ℂ, eval (s • v) P = 0) (k : ℕ) :
    eval v (homogeneousComponent k P) = 0 := by
  by_cases hk : P.totalDegree < k
  · rw [homogeneousComponent_eq_zero _ _ hk, map_zero]
  have hq : (∑ j ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial j (eval v (homogeneousComponent j P))) = 0 := by
    refine Polynomial.funext fun s => ?_
    rw [Polynomial.eval_zero, ← h s, Polynomial.eval_finset_sum]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, v818778.w523647 (homogeneousComponent_isHomogeneous j P), mul_comm]
  have := congrArg (fun q => Polynomial.coeff q k) hq
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hk] using this

end w810138.w052580
