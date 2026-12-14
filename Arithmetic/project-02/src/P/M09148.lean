import P.M30414

noncomputable section

namespace w439130.w893729.Val

open Polynomial IntermediateField
open scoped NNReal

namespace w238954

variable {E : Type} [Field E]

theorem w805026 (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem w398104 (hR : v716786) (hI : w428741) [IsAlgClosed E] [CharZero E]
    (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (k : Subfield E) (γ : ℝ≥0) (N : ℕ)
    (hk : ∀ a ∈ k, γ * w (D a) ≤ w a) (d : ℕ) : d ≤ N → ∀ α : E, IsIntegral k α →
      (minpoly k α).natDegree = d → γ * w (N.factorial : E) ^ d ^ 2 * w (D α) ≤ w α := by
  classical
  set l := w (N.factorial : E)
  have w239942 : l ≤ 1 := w805026 w _
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro w490760 α hα w795580
  set p := minpoly k α
  set f := p.map (algebraMap k E) with hf
  have hfm : f.Monic := (minpoly.monic hα).map _
  have w029106 : f ≠ 0 := hfm.ne_zero
  have hfd : f.natDegree = d := by rw [hf, natDegree_map, w795580]
  have w596599 : f = (f.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hfm
  have hcard : f.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hfd]
  have w432456 : ∀ b, b ∈ f.roots ↔ aeval b p = 0 := by
    intro b
    rw [mem_roots w029106, IsRoot.def, hf, eval_map, ← aeval_def]
  have w999269 : α ∈ f.roots := (w432456 α).2 (minpoly.aeval _ _)
  have hnd : f.roots.Nodup := nodup_roots ((minpoly.irreducible hα).separable.map)
  have w110546 : 1 ≤ d := w795580 ▸ minpoly.natDegree_pos hα
  by_cases w869464 : ∀ b ∈ f.roots.erase α, l * w α ≤ w (α - b)
  · by_cases hα0 : α = 0
    · simp [hα0]
    have hcons : α ::ₘ f.roots.erase α = f.roots := Multiset.cons_erase w999269
    have key := hI E w D α (f.roots.erase α) l γ ?_ hα0 ?_
    · rw [Multiset.card_erase_of_mem w999269, hcard] at key
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) key
      exact pow_le_pow_of_le_one zero_le w239942 (by rw [Nat.pred_eq_sub_one]; exact (Nat.sub_le d 1).trans (Nat.le_self_pow two_ne_zero d))
    · intro b hb
      rcases le_or_gt (w b) (w α) with h | h
      · rw [max_eq_left h]
        exact w869464 b hb
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
        exact mul_le_of_le_one_left zero_le w239942
    · intro j
      rw [hcons, ← w596599, hf, coeff_map]
      exact hk _ (p.coeff j).2
  · push Not at w869464
    obtain ⟨b₀, hb₀, w038402⟩ := w869464
    obtain ⟨α', w937968, w159613⟩ := (f.roots.erase α).toFinset.exists_min_image (fun b => w (α - b))
      ⟨b₀, Multiset.mem_toFinset.2 hb₀⟩
    rw [Multiset.mem_toFinset] at w937968
    have w578934 : α' ≠ α := ((Multiset.Nodup.mem_erase_iff hnd).1 w937968).1
    have w718144 : α' ∈ f.roots := Multiset.mem_of_mem_erase w937968
    have w581739 : w (α - α') < l * w α := (w159613 b₀ (Multiset.mem_toFinset.2 hb₀)).trans_lt w038402
    obtain ⟨a, ha, w789970⟩ := hR E w f N α α' w029106 (hfd ▸ w490760) ((mem_roots w029106).1 w999269)
      ((mem_roots w029106).1 w718144) w578934.symm
    have w543900 : derivative p ≠ 0 := by
      rw [Ne, derivative_eq_zero]
      omega
    have hpa : aeval a (derivative p) = 0 := by
      rw [aeval_def, ← eval_map, ← derivative_map, ← hf]
      exact ha
    have w952765 : IsIntegral k a := IsAlgebraic.isIntegral ⟨_, w543900, hpa⟩
    have w246921 : (minpoly k a).natDegree ≤ d - 1 :=
      (natDegree_le_of_dvd (minpoly.dvd k a hpa) w543900).trans
        ((natDegree_derivative_le p).trans (by rw [w795580]))
    have : FiniteDimensional k k⟮a⟯ := adjoin.finiteDimensional w952765
    have : Module.Free k k⟮a⟯ := Module.Free.of_divisionRing _ _
    have hK : ∀ b : k⟮a⟯, γ * l ^ (d - 1) ^ 2 * w (D b) ≤ w b := by
      intro b
      have w741401 : IsIntegral k (b : E) :=
        (IsIntegral.of_finite k b).map (IsScalarTower.toAlgHom k k⟮a⟯ E)
      have w303083 : (minpoly k (b : E)).natDegree ≤ d - 1 := by
        rw [← IntermediateField.minpoly_eq]
        exact (minpoly.natDegree_le b).trans ((adjoin.finrank w952765).le.trans w246921)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)
        (ih _ (by omega) (by omega) (b : E) w741401 rfl)
      exact pow_le_pow_of_le_one zero_le w239942 (Nat.pow_le_pow_left w303083 2)
    set g : (k⟮a⟯)[X] := (p.map (algebraMap k k⟮a⟯)).taylor (AdjoinSimple.gen k a) with hg
    have w090448 : g.map (algebraMap k⟮a⟯ E) = ((f.roots.map (· - a)).map (X - C ·)).prod := by
      rw [hg, map_taylor, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        AdjoinSimple.algebraMap_gen, ← hf]
      conv_lhs => rw [w596599]
      rw [taylor_apply, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro b _
      simp only [Function.comp, sub_comp, X_comp, C_comp, map_sub]
      ring
    set β := α - a with hβ
    have w159375 : γ * l ^ (d - 1) ^ 2 * l ^ (d - 1) * w (D β) ≤ w β := by
      by_cases w814361 : β = 0
      · simp [w814361]
      have key := hI E w D β ((f.roots.erase α).map (· - a)) l (γ * l ^ (d - 1) ^ 2) ?_ w814361 ?_
      · rwa [Multiset.card_map, Multiset.card_erase_of_mem w999269, hcard, Nat.pred_eq_sub_one] at key
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
        have w986866 : w (α - α') ≤ w (α - b) := w159613 b (Multiset.mem_toFinset.2 hb)
        have h1 : β - (b - a) = α - b := by rw [hβ]; ring
        rw [h1, mul_max_of_nonneg _ _ zero_le]
        refine max_le (w789970.trans w986866) ?_
        have h2 : b - a = (b - α) + β := by rw [hβ]; ring
        rw [h2]
        calc l * w (b - α + β) ≤ l * max (w (b - α)) (w β) :=
              mul_le_mul_of_nonneg_left (w.map_add _ _) zero_le
          _ = max (l * w (b - α)) (l * w β) := mul_max_of_nonneg _ _ zero_le
          _ ≤ w (α - b) := max_le (by
                rw [Valuation.map_sub_swap]
                exact mul_le_of_le_one_left zero_le w239942) (w789970.trans w986866)
      · intro j
        have w728137 : ((β ::ₘ (f.roots.erase α).map (· - a)).map (X - C ·)).prod =
            g.map (algebraMap k⟮a⟯ E) := by
          rw [w090448, hβ, ← Multiset.cons_erase w999269, Multiset.map_cons, Multiset.erase_cons_head]
          simp only [Multiset.map_cons]
        rw [w728137, coeff_map]
        exact hK _
    have w885866 : w β < w α := lt_of_mul_lt_mul_left (w789970.trans_lt w581739) zero_le
    have hwa : w a = w α := by
      have h3 : a = α - β := by rw [hβ]; ring
      rw [h3, Valuation.map_sub_eq_of_lt_left _ w885866]
    have w838079 : γ * l ^ (d - 1) ^ 2 * w (D a) ≤ w a := hK ⟨a, mem_adjoin_simple_self k a⟩
    have w202556 : D α = D β + D a := by
      rw [← map_add]
      congr 1
      rw [hβ]
      ring
    have hsq : ∀ e : ℕ, e ^ 2 + e ≤ (e + 1) ^ 2 := fun e => by nlinarith
    have w354342 : l ^ d ^ 2 ≤ l ^ (d - 1) ^ 2 * l ^ (d - 1) := by
      rw [← pow_add]
      refine pow_le_pow_of_le_one zero_le w239942 ?_
      have := hsq (d - 1)
      rwa [Nat.sub_add_cancel w110546] at this
    calc γ * l ^ d ^ 2 * w (D α)
        ≤ γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * max (w (D β)) (w (D a)) := by
          rw [w202556]
          exact mul_le_mul (mul_le_mul_of_nonneg_left w354342 zero_le) (w.map_add _ _) zero_le zero_le
      _ = max (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D β))
            (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D a)) := mul_max_of_nonneg _ _ zero_le
      _ ≤ max (w β) (w a) := by
          refine max_le_max (by rw [← mul_assoc]; exact w159375) ?_
          rw [← mul_assoc]
          refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) w838079
          exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le w239942)
      _ = w α := by rw [hwa]; exact max_eq_right w885866.le

end w238954

theorem w203616 : w212107 := by
  intro hR hI E _ _ _ w D k γ N hk α hα hN
  have w239942 : w (N.factorial : E) ≤ 1 := w238954.w805026 w _
  calc γ * w (N.factorial : E) ^ N ^ 2 * w (D α)
      ≤ γ * w (N.factorial : E) ^ (minpoly k α).natDegree ^ 2 * w (D α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one zero_le w239942 (Nat.pow_le_pow_left hN 2)) zero_le) zero_le
    _ ≤ w α := w238954.w398104 hR hI w D k γ N hk _ hN α hα rfl

end w439130.w893729.Val
