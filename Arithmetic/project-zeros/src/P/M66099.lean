module

public import P.M13121

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

section Change
variable {σ Pl w776805 : Type} (e : w561867 Pl w776805 σ)

theorem w770412 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.w342685 a q (e.up π) = a * q (e.up π) := by
  simp [w561867.w342685, w561867.up]

theorem w130279 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.w342685 a q (e.lo π) = q (e.lo π) / a := by
  simp [w561867.w342685, w561867.lo]

theorem w458598 (a : ℕ) (q : σ → ℕ) (i : w776805) : e.w342685 a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp [w561867.w342685]

theorem w079485 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.w779102 a w X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [w561867.ex, w561867.up]

theorem w018129 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.w146183 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [w561867.ex, w561867.lo]

theorem w734297 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) (i : w776805) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp [w561867.ex]

end Change

section w930933
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  (e : w561867 Pl w776805 σ)

theorem w505292 {q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (X' : Box (e.w342685 a q)) (π : Pl) :
    e.w146183 a X' π < q (e.lo π) := by
  obtain ⟨w350689, w157548⟩ := ha
  obtain ⟨m, hm⟩ := w157548 π
  have h1 := (ZMod.val_lt (X' (e.lo π))).trans_eq (w130279 e a q π)
  rw [hm, Nat.mul_div_cancel_left _ (by omega)] at h1
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by omega)
  unfold w561867.w146183
  rw [hm]
  nlinarith

theorem w488937 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q)
    (wi : ℤ) : Function.Injective (e.ex (q := q) a wi) := by
  intro X' X'' h
  have hlo : ∀ π, e.w146183 a X' π = e.w146183 a X'' π := by
    intro π
    have h1 := congrFun h (e.lo π)
    rw [w018129, w018129] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (w505292 e ha X' π), ZMod.val_natCast_of_lt (w505292 e ha X'' π)] at h2
  have w350689 : 0 < a := ha.1
  have hsplit : ∀ π, (X' (e.lo π)).val = (X'' (e.lo π)).val ∧
      (X' (e.up π)).val % a = (X'' (e.up π)).val % a := by
    intro π
    have h1 := hlo π
    unfold w561867.w146183 at h1
    have r1 : (X' (e.up π)).val % a < a := Nat.mod_lt _ w350689
    have r2 : (X'' (e.up π)).val % a < a := Nat.mod_lt _ w350689
    have d1 := congrArg (· / a) h1
    have m1 := congrArg (· % a) h1
    rw [Nat.mul_add_div w350689, Nat.mul_add_div w350689, Nat.div_eq_of_lt r1, Nat.div_eq_of_lt r2] at d1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod] at m1
    exact ⟨by simpa using d1, m1⟩
  have w107972 : ∀ α, (X' α).val = (X'' α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, i⟩ | i
    · fin_cases i
      ·
        have hu : e (Sum.inl (π, 0)) = e.up π := rfl
        have h1 := congrFun h (e.up π)
        rw [w079485, w079485] at h1
        have h2 := (ZMod.intCast_eq_intCast_iff' _ _ _).mp h1
        have hlt : ∀ X : Box (e.w342685 a q), (X (e.up π)).val / a < q (e.up π) := by
          intro X
          have := (ZMod.val_lt (X (e.up π))).trans_eq (w770412 e a q π)
          exact Nat.div_lt_of_lt_mul this
        have hq : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        unfold w561867.w779102 at h2
        rw [(hsplit π).1, hlo π] at h2
        have h3 : (((X' (e.up π)).val / a : ℕ) : ℤ) = (((X'' (e.up π)).val / a : ℕ) : ℤ) := by
          rw [sub_sub, sub_sub] at h2
          have h5 := (show Int.ModEq _ _ _ from h2).add_right (((X'' (e.lo π)).val : ℤ) + wi * ((e.w146183 a X'' π : ℕ) : ℤ))
          rw [sub_add_cancel, sub_add_cancel] at h5
          unfold Int.ModEq at h5
          have l1 := hlt X'
          have w079641 := hlt X''
          rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast w079641)] at h5
        have h4 : (X' (e.up π)).val / a = (X'' (e.up π)).val / a := by exact_mod_cast h3
        show (X' (e.up π)).val = (X'' (e.up π)).val
        rw [← Nat.div_add_mod (X' (e.up π)).val a, ← Nat.div_add_mod (X'' (e.up π)).val a, h4, (hsplit π).2]
      · exact (hsplit π).1
    · have h1 := congrFun h (e (Sum.inr i))
      rw [w734297, w734297] at h1
      have h2 := congrArg ZMod.val h1
      have l1 := (ZMod.val_lt (X' (e (Sum.inr i)))).trans_eq (w458598 e a q i)
      have w079641 := (ZMod.val_lt (X'' (e (Sum.inr i)))).trans_eq (w458598 e a q i)
      rwa [ZMod.val_natCast_of_lt l1, ZMod.val_natCast_of_lt w079641] at h2
  funext α
  exact ZMod.val_injective _ (w107972 α)

end w930933

section w508745
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  (e : w561867 Pl w776805 σ)

theorem w186418 {q : σ → ℕ} {a : ℕ} (ha : e.w077896 a q) : ∏ α, e.w342685 a q α = ∏ α, q α := by
  rw [← e.prod_comp (e.w342685 a q), ← e.prod_comp q]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 : e (Sum.inl (π, 0)) = e.up π := rfl
    have h1 : e (Sum.inl (π, 1)) = e.lo π := rfl
    rw [h0, h1, w770412, w130279]
    obtain ⟨m, hm⟩ := ha.2 π
    rw [hm, Nat.mul_div_cancel_left _ (by have := ha.1; omega)]
    ring
  · exact Finset.prod_congr rfl fun i _ => w458598 e a q i

theorem w470912 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q)
    (wi : ℤ) : Function.Bijective (e.ex (q := q) a wi) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨w488937 e ha wi, ?_⟩
  simp only [Fintype.card_pi, ZMod.card]
  exact w186418 e ha

end w508745

section w085798
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  (e : w561867 Pl w776805 σ)

theorem w121026 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    w137891 e i c b (e.up π) = if (0 : Fin 2) = i then b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) else b (e.up π) := by
  simp [w137891, w561867.up]

theorem w258211 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    w137891 e i c b (e.lo π) = if (1 : Fin 2) = i then b (e.lo π) + ((c π : ℤ) : ZMod (Q' (e.lo π))) else b (e.lo π) := by
  simp [w137891, w561867.lo]

theorem w880271 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (j : w776805) :
    w137891 e i c b (e (Sum.inr j)) = b (e (Sum.inr j)) := by
  simp [w137891]

theorem w451117 {Q' : σ → ℕ} (i : Fin 2) (c c' : Pl → ℤ) (b : Box Q') :
    w137891 e i c' (w137891 e i c b) = w137891 e i (c + c') b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [w137891, Equiv.symm_apply_apply]
    split_ifs <;> simp [add_assoc]
  · simp [w137891]

theorem w370426 {Q' : σ → ℕ} (i : Fin 2) (b : Box Q') : w137891 e i 0 b = b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [w137891, Equiv.symm_apply_apply]
    split_ifs <;> simp
  · simp [w137891]

theorem w411924 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) : Function.Injective (w137891 e (Q' := Q') i c) := by
  intro b b' h
  have := congrArg (w137891 e i (-c)) h
  rwa [w451117, w451117, add_neg_cancel, w370426, w370426] at this

theorem w906628 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] [∀ α, NeZero (e.w342685 a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.w342685 a Q)) (c : Box (e.w342685 a q)) (π : Pl) :
    w563677 e a (w137891 e 1 (w168088 e a b c) (w961946 b c)) c π = w168088 e a b c π := by
  unfold w563677 w168088
  rw [w121026]
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
  unfold w961946
  have hN : e.w342685 a Q (e.up π) = a * Q (e.up π) := w770412 e a Q π
  have hc : (c (e.up π)).val < e.w342685 a Q (e.up π) := by
    have := (ZMod.val_lt (c (e.up π))).trans_eq (w770412 e a q π)
    rw [hN]
    exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ (hq π))
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  have hdvd : (a : ℤ) ∣ (e.w342685 a Q (e.up π) : ℤ) := by rw [hN]; exact_mod_cast Dvd.intro _ rfl
  have key : ((((((b (e.up π)).val + (c (e.up π)).val) % e.w342685 a Q (e.up π) : ℕ) : ℤ) -
      ((c (e.up π)).val : ℤ)) % (a : ℤ)) = (((b (e.up π)).val % a : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.sub_emod, Int.emod_emod_of_dvd _ hdvd, ← Int.sub_emod]
    push_cast
    ring_nf
  rw [key, ← Nat.cast_add, ← Int.natCast_div]

end w085798

section w756701
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  (e : w561867 Pl w776805 σ)

theorem w238646 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] [∀ α, NeZero (e.w342685 a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.w342685 a Q)) (c : Box (e.w342685 a q)) :
    w137891 e 1 (fun π => -w563677 e a (w137891 e 1 (w168088 e a b c) (w961946 b c)) c π)
      (w137891 e 1 (w168088 e a b c) (w961946 b c)) = w961946 b c := by
  have h : (fun π => -w563677 e a (w137891 e 1 (w168088 e a b c) (w961946 b c)) c π) = -w168088 e a b c := by
    funext π
    rw [w906628 e ha hq]
    rfl
  rw [h, w451117, add_neg_cancel, w370426]

theorem w126060 {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (c : Box q) :
    Function.Bijective fun b : Box Q => w961946 b c := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [w961946] using this

theorem w841248 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (c : Box (e.w342685 a q)) :
    Function.Bijective fun b : Box (e.w342685 a Q) => w137891 e 1 (w168088 e a b c) (w961946 b c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  dsimp only at h
  have w974735 : ∀ π, b (e.up π) = b' (e.up π) := by
    intro π
    have := congrFun h (e.up π)
    rw [w121026, w121026] at this
    simpa [w961946] using this
  have hκ : w168088 e a b c = w168088 e a b' c := by
    funext π
    simp [w168088, w974735 π]
  rw [hκ] at h
  exact (w126060 c).1 (w411924 e 1 _ h)

theorem w126148 {Q q : σ → ℕ} {a : ℕ} (b : Box (e.w342685 a Q)) (c : Box (e.w342685 a q)) :
    e.w011110 (w137891 e 1 (w168088 e a b c) (w961946 b c)) = w961946 (e.w011110 b) (e.w011110 c) := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · fin_cases j
    · have hn : ¬ e.w417928 (e.up π) := by
        rintro ⟨π', h'⟩
        have := e.injective h'
        simp at this
      show e.w011110 (w137891 e 1 (w168088 e a b c) (w961946 b c)) (e.up π) =
        w961946 (e.w011110 b) (e.w011110 c) (e.up π)
      simp only [w561867.w011110, hn, if_false, w121026, w961946]
      simp
    · have hl : e.w417928 (e.lo π) := ⟨π, rfl⟩
      show e.w011110 (w137891 e 1 (w168088 e a b c) (w961946 b c)) (e.lo π) =
        w961946 (e.w011110 b) (e.w011110 c) (e.lo π)
      simp [w561867.w011110, hl, w961946]
  · have hn : ¬ e.w417928 (e (Sum.inr j)) := by
      rintro ⟨π', h'⟩
      have := e.injective h'
      simp at this
    simp [w561867.w011110, hn, w880271, w961946]

theorem w045165 {Q q : σ → ℕ} (b : Box Q) (c : Box q) :
    e.w130215 (w961946 b c) = w961946 (e.w130215 b) (e.w130215 c) := by
  funext α
  by_cases h : e.w417928 α <;> simp [w561867.w130215, h, w961946]

end w756701

end w920300.w502244.w894803
