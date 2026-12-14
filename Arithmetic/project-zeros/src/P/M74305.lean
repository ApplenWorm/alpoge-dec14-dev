module

public import P.M66099

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

section Char
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  (e : w561867 Pl w776805 σ)

theorem w344052 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (wi : ℤ)
    (X' : Box (e.w342685 a q)) (π : Pl) :
    ((a : ℤ) * q (e.up π)) ∣ (a : ℤ) * (((e.ex a wi X' (e.up π)).val : ℤ) + wi * ((e.ex a wi X' (e.lo π)).val : ℤ)) +
      ((e.ex a wi X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ) := by
  have hX : (e.ex a wi X' (e.lo π)).val = e.w146183 a X' π := by
    rw [w018129, ZMod.val_natCast_of_lt (w505292 e ha X' π)]
  have hY : ((e.ex a wi X' (e.up π)).val : ZMod (q (e.up π))) = ((e.w779102 a wi X' π : ℤ) : ZMod (q (e.up π))) := by
    rw [w079485, ZMod.natCast_val, ZMod.cast_id]
  have hY' : (q (e.up π) : ℤ) ∣ ((e.ex a wi X' (e.up π)).val : ℤ) - e.w779102 a wi X' π := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using hY.symm
  obtain ⟨k, hk⟩ := hY'
  refine ⟨k, ?_⟩
  rw [hX]
  have hL := Nat.div_add_mod (X' (e.up π)).val a
  unfold w561867.w779102 at hk
  unfold w561867.w146183 at hk ⊢
  generalize (X' (e.up π)).val / a = u at hk hL
  generalize (X' (e.up π)).val % a = r at hk hL ⊢
  rw [← hL]
  push_cast at hk ⊢
  linear_combination (a : ℤ) * hk

end Char

section w384852
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  (e : w561867 Pl w776805 σ)

theorem w264332 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (wi : ℤ)
    (x : Box (e.w342685 a q)) (y : Box q)
    (w974735 : ∀ π, x (e.up π) = (((a : ℤ) * (((y (e.up π)).val : ℤ) + wi * ((y (e.lo π)).val : ℤ)) +
      ((y (e.lo π)).val : ℤ) : ℤ) : ZMod (e.w342685 a q (e.up π))))
    (hlo : ∀ π, (x (e.lo π)).val = (y (e.lo π)).val / a)
    (w759487 : ∀ j, (x (e (Sum.inr j))).val = (y (e (Sum.inr j))).val) : e.ex a wi x = y := by
  obtain ⟨x₀, rfl⟩ := (w470912 e ha wi).2 y
  congr 1
  have w350689 : 0 < a := ha.1
  have w107972 : ∀ α, (x α).val = (x₀ α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, j⟩ | j
    · fin_cases j
      · show (x (e.up π)).val = (x₀ (e.up π)).val
        congr 1
        rw [w974735 π]
        obtain ⟨k, hk⟩ := w344052 e ha wi x₀ π
        have hN : ((e.w342685 a q (e.up π) : ℕ) : ℤ) = (a : ℤ) * q (e.up π) := by rw [w770412]; push_cast; ring
        rw [← ZMod.natCast_zmod_val (x₀ (e.up π)),
          show (((x₀ (e.up π)).val : ℕ) : ZMod (e.w342685 a q (e.up π))) =
            ((((x₀ (e.up π)).val : ℕ) : ℤ) : ZMod (e.w342685 a q (e.up π))) by simp,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
        exact ⟨-k, by linarith⟩
      · show (x (e.lo π)).val = (x₀ (e.lo π)).val
        rw [hlo π, w018129, ZMod.val_natCast_of_lt (w505292 e ha x₀ π)]
        unfold w561867.w146183
        rw [Nat.mul_add_div w350689, Nat.div_eq_of_lt (Nat.mod_lt _ w350689), add_zero]
    · show (x (e (Sum.inr j))).val = (x₀ (e (Sum.inr j))).val
      rw [w759487 j, w734297]
      exact ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_eq (w458598 e a q j))
  funext α
  exact ZMod.val_injective _ (w107972 α)

end w384852

section Sum
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  (e : w561867 Pl w776805 σ)

theorem w585568 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (wi : ℤ)
    (c : Box (e.w342685 a q)) (π : Pl) :
    (a : ℤ) * q (e.up π) * e.w922134 a wi c π = (a : ℤ) * (((e.ex a wi c (e.up π)).val : ℤ) +
      wi * ((e.ex a wi c (e.lo π)).val : ℤ)) + ((e.ex a wi c (e.lo π)).val : ℤ) - ((c (e.up π)).val : ℤ) := by
  unfold w561867.w922134
  rw [mul_comm]
  exact Int.ediv_mul_cancel (w344052 e ha wi c π)

theorem w336001 {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)]
    [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a q) (w468052 : e.w077896 a Q) (w071167 : ∀ α, q α ≤ Q α) (wi : ℤ)
    (b : Box (e.w342685 a Q)) (c : Box (e.w342685 a q)) (hno : ∀ π, e.w146183 a b π + e.w146183 a c π < Q (e.lo π)) :
    e.ex (q := Q) a wi (w137891 e 0 (fun π => (a : ℤ) * q (e.up π) * e.w922134 a wi c π)
      (w137891 e 1 (w168088 e a b c) (w961946 b c))) = w961946 (e.ex a wi b) (e.ex a wi c) := by
  have w350689 : 0 < a := ha.1
  have w755456 : ∀ π, (e.ex (q := Q) a wi b (e.lo π)).val = e.w146183 a b π := fun π => by
    rw [w018129, ZMod.val_natCast_of_lt (w505292 e w468052 b π)]
  have w327966 : ∀ π, (e.ex (q := q) a wi c (e.lo π)).val = e.w146183 a c π := fun π => by
    rw [w018129, ZMod.val_natCast_of_lt (w505292 e ha c π)]
  have w921710 : ∀ π, (w961946 (e.ex (q := Q) a wi b) (e.ex (q := q) a wi c) (e.lo π)).val =
      e.w146183 a b π + e.w146183 a c π := fun π => by
    unfold w961946
    rw [ZMod.val_add, ZMod.val_natCast, w755456, w327966, Nat.mod_eq_of_lt ((w505292 e ha c π).trans_le (w071167 _)),
      Nat.mod_eq_of_lt (hno π)]
  apply w264332 e w468052 wi
  · intro π
    set N := e.w342685 a Q (e.up π) with w902749
    have hN : (N : ℤ) = (a : ℤ) * Q (e.up π) := by rw [w902749, w770412]; push_cast; ring
    rw [w121026, w121026, if_pos rfl, if_neg (by decide), w921710 π]
    unfold w961946
    have hvc : ((c (e.up π)).val : ZMod N) = ((((c (e.up π)).val : ℕ) : ℤ) : ZMod N) := by simp
    rw [← ZMod.natCast_zmod_val (b (e.up π)), hvc,
      show (((b (e.up π)).val : ℕ) : ZMod N) = ((((b (e.up π)).val : ℕ) : ℤ) : ZMod N) by simp,
      ← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt
      ((ZMod.val_lt (e.ex (q := q) a wi c (e.up π))).trans_le (w071167 _))]
    have w009678 := w585568 e ha wi c π
    obtain ⟨k₁, hk₁⟩ := w344052 e w468052 wi b π
    rw [w755456] at hk₁
    rw [w327966] at w009678
    rw [w009678]
    set w843625 := Q (e.up π)
    set w804648 := (e.ex (q := Q) a wi b (e.up π)).val
    set w765058 := (e.ex (q := q) a wi c (e.up π)).val
    have hm : (((w804648 + w765058) % w843625 : ℕ) : ℤ) = (w804648 : ℤ) + w765058 - w843625 * (((w804648 + w765058) / w843625 : ℕ) : ℤ) := by
      have := Nat.mod_add_div (w804648 + w765058) w843625
      push_cast
      linarith [show ((w804648 + w765058 : ℕ) : ℤ) = ((w804648 + w765058) % w843625 : ℕ) + w843625 * (((w804648 + w765058) / w843625 : ℕ) : ℤ) by
        exact_mod_cast this.symm]
    rw [hm]
    refine ⟨k₁ - (((w804648 + w765058) / w843625 : ℕ) : ℤ), ?_⟩
    push_cast at hk₁ ⊢
    linear_combination hk₁
  · intro π
    have h1 := hno π
    unfold w561867.w146183 at h1
    rw [w921710 π, w258211, w258211, if_neg (by decide), if_pos rfl]
    unfold w961946 w168088 w561867.w146183
    set M := e.w342685 a Q (e.lo π) with w357003
    have hM : Q (e.lo π) = a * M := by
      obtain ⟨m, hm⟩ := w468052.2 π
      rw [w357003, w130279, hm, Nat.mul_div_cancel_left _ w350689]
    have w780477 : e.w342685 a q (e.lo π) ≤ M := by
      rw [w357003, w130279, w130279]
      exact Nat.div_le_div_right (w071167 _)
    set w617146 := (b (e.lo π)).val
    set w811915 := (c (e.lo π)).val
    set w769371 := (b (e.up π)).val % a
    set w373212 := (c (e.up π)).val % a
    have w402475 : w811915 < M := (ZMod.val_lt _).trans_le w780477
    have hsum := Nat.div_add_mod (w769371 + w373212) a
    have hlt : w617146 + w811915 + (w769371 + w373212) / a < M := by
      rw [hM] at h1
      by_contra hcon
      push_neg at hcon
      have h2 : a * M ≤ a * (w617146 + w811915 + (w769371 + w373212) / a) := Nat.mul_le_mul_left _ hcon
      have e1 : a * (w617146 + w811915 + (w769371 + w373212) / a) + (w769371 + w373212) % a = a * w617146 + w769371 + (a * w811915 + w373212) := by
        rw [Nat.mul_add, Nat.mul_add, add_assoc, hsum]
        ring
      omega
    rw [Int.cast_natCast]
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt w402475,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hlt),
      Nat.mod_eq_of_lt hlt]
    have hr : a * w617146 + w769371 + (a * w811915 + w373212) = a * (w617146 + w811915 + (w769371 + w373212) / a) + (w769371 + w373212) % a := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hr, Nat.mul_add_div w350689, Nat.div_eq_of_lt (Nat.mod_lt _ w350689), add_zero]
  · intro j
    rw [w880271, w880271]
    unfold w961946
    rw [w734297, w734297, ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
      ZMod.val_natCast]
    have hb := (ZMod.val_lt (b (e (Sum.inr j)))).trans_eq (w458598 e a Q j)
    have hc := (ZMod.val_lt (c (e (Sum.inr j)))).trans_eq (w458598 e a q j)
    generalize (b (e (Sum.inr j))).val = vb at hb ⊢
    generalize (c (e (Sum.inr j))).val = w427383 at hc ⊢
    rw [w458598 e a Q j, Nat.mod_eq_of_lt (hc.trans_le (w071167 _)), Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (hc.trans_le (w071167 _))]

end Sum

end w920300.w502244.w894803
