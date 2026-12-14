module

public import P.M65761
public import P.M95856
public import P.M77663
public import P.M23469
public import P.M42796
public import P.M92070

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w614937
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]



open Classical in
def w537011 (E : w541013 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : w556548 L :=
  fun τ j k => if (τ, j) = V then 0 else E.w409180 σ r τ j k

open Classical in
def w598260 (E : w541013 L) (F : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : w263970 L :=
  fun τ j => if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ (τ, j) ≠ V then F else 0

theorem w511488 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → w263970 L} {n m F : ℕ} {Λ : ℝ}
    {q : ℕ} [NeZero q] {a : ι} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hI : E.w745515 f n m F Λ) (w741467 : f a τ i ≠ 0)
    (hq : w668408 E.w E.sc m q) :
    E.w740982 (E.w409180 (E.w784329 (w755153 f)) F) =
        E.w740982 (E.w807316 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F (E.w889942 (τ, i))) +
          E.w740982 (w537011 E (E.w784329 (w755153 f)) F (E.w889942 (τ, i))) ∧
      E.w323743 m (E.w740982 (E.w807316 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F (E.w889942 (τ, i)))) q ∧
      E.w323743 m (E.w740982 (w537011 E (E.w784329 (w755153 f)) F (E.w889942 (τ, i)))) q ∧
      E.w323743 m (E.w740982 (E.w409180 (E.w784329 (w755153 f)) F)) q ∧
      E.w323743 m (E.v500975 (w637528 τ i (f a τ i))) q ∧
      (∀ τ' j μ, E.w740982 (E.w807316 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F (E.w889942 (τ, i))) τ' j μ ≤
        E.v500975 (w637528 (E.w889942 (τ, i)).1 (E.w889942 (τ, i)).2 F) τ' j μ) ∧
      (∀ τ' j μ, E.w740982 (w537011 E (E.w784329 (w755153 f)) F (E.w889942 (τ, i))) τ' j μ ≤
        E.v500975 (w598260 E F (E.w889942 (τ, i))) τ' j μ) ∧
      (∀ τ' j, w637528 (E.w889942 (τ, i)).1 (E.w889942 (τ, i)).2 F τ' j ≤ m) ∧
      (∀ τ' j, w598260 E F (E.w889942 (τ, i)) τ' j ≤ m) ∧
      E.w431501 (w637528 (E.w889942 (τ, i)).1 (E.w889942 (τ, i)).2 F) (w598260 E F (E.w889942 (τ, i))) ∧
      ((E.v333875 (w637528 (E.w889942 (τ, i)).1 (E.w889942 (τ, i)).2 F) +
          E.v333875 (w598260 E F (E.w889942 (τ, i))) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧
      (∀ W, E.w454603 (w637528 (E.w889942 (τ, i)).1 (E.w889942 (τ, i)).2 F) W ≤ F) ∧
      (∀ W, E.w454603 (w598260 E F (E.w889942 (τ, i))) W ≤ F) := by
  classical
  set V := E.w889942 (τ, i) with w885043
  set σ := E.w784329 (w755153 f) with w978826
  have w838541 : i < E.w646443 := by have := hI.w882822 a τ i w741467; omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.w646443 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 w838541⟩
  have w920028 : ∀ {τ' : L ≃ₐ[ℚ] L} {j : ℕ}, j < E.w646443 → E.w889942 (τ', j) = (τ', j) → (τ', j) ∈ E.v908082 := by
    intro τ' j hj ht
    unfold w541013.v908082
    exact Finset.mem_image.2 ⟨(τ', j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, ht⟩
  have w528567 : E.w889942 V = V := w071471.w954945 E (τ, i)
  have hV2 : V.2 < E.w646443 := w071471.w182221 E (x := (τ, i)) w838541
  have w492202 : ∀ W ∈ E.v908082, ∀ k, σ W k ≤ E.A := fun W hW k => (E.w097801 hI hW k).trans hI.w278038
  have hanti : ∀ W ∈ E.v908082, Antitone (σ W) := fun W hW => (E.w528282 (w755153 f) hW).1
  have w115941 : F ≤ m := hI.w768334
  have hm1 : 1 ≤ m := hI.w098468.trans hI.n_le_m
  have w590955 : ∀ τ' j k, E.w409180 σ F τ' j k ≤ 1 := by
    intro τ' j k
    simp only [w541013.w409180]
    split_ifs with hc
    · have h1 : σ (τ', j) k / (E.A : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (w492202 _ (w920028 hc.1 hc.2.1) k) E.A.coe_nonneg
      exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
    · exact zero_le_one
  have w169736 : ∀ τ' j k, E.w409180 σ F τ' j (k + 1) ≤ E.w409180 σ F τ' j k := by
    intro τ' j k
    simp only [w541013.w409180]
    by_cases hc : j < E.w646443 ∧ E.w889942 (τ', j) = (τ', j) ∧ k + 1 < F
    · have hc' : j < E.w646443 ∧ E.w889942 (τ', j) = (τ', j) ∧ k < F := ⟨hc.1, hc.2.1, by omega⟩
      rw [if_pos hc, if_pos hc']
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (hanti _ (w920028 hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  have w901358 : ∀ τ' j k, F ≤ k → E.w409180 σ F τ' j k = 0 := by
    intro τ' j k hk
    simp only [w541013.w409180]
    rw [if_neg]
    rintro ⟨-, -, h⟩
    omega
  have w235434 : ∀ τ' j k, m ≤ k → E.w409180 σ F τ' j k = 0 := fun τ' j k hk => w901358 τ' j k (w115941.trans hk)
  have hT : ∀ τ' j k, E.w807316 (σ V) F V τ' j k = if (τ', j) = V then E.w409180 σ F τ' j k else 0 := by
    intro τ' j k
    by_cases h : (τ', j) = V
    · have hj : j = V.2 := by rw [← h]
      have w706711 : j < E.w646443 := hj ▸ hV2
      rw [if_pos h]
      simp [w541013.w807316,   w541013.w409180, h, w528567, w706711]
    · rw [if_neg h]
      simp [w541013.w807316, h]
  have hR : ∀ τ' j k, w537011 E σ F V τ' j k = if (τ', j) = V then 0 else E.w409180 σ F τ' j k :=
    fun _ _ _ => rfl
  have hsplit : E.w740982 (E.w409180 σ F) = E.w740982 (E.w807316 (σ V) F V) + E.w740982 (w537011 E σ F V) := by
    funext τ' k μ
    simp only [w541013.w740982, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, hR, ← add_mul]
    congr 1
    split_ifs <;> simp
  have w535433 : ∀ τ' j k, E.w807316 (σ V) F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hT]; split_ifs
    · exact w590955 _ _ _
    · exact zero_le_one
  have w421442 : ∀ τ' j k, E.w807316 (σ V) F V τ' j (k + 1) ≤ E.w807316 (σ V) F V τ' j k := by
    intro τ' j k; rw [hT, hT]; split_ifs
    · exact w169736 _ _ _
    · exact le_rfl
  have w178896 : ∀ τ' j k, m ≤ k → E.w807316 (σ V) F V τ' j k = 0 := by
    intro τ' j k hk; rw [hT]; split_ifs
    · exact w235434 _ _ _ hk
    · rfl
  have w229416 : ∀ τ' j k, w537011 E σ F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hR]; split_ifs
    · exact zero_le_one
    · exact w590955 _ _ _
  have w107813 : ∀ τ' j k, w537011 E σ F V τ' j (k + 1) ≤ w537011 E σ F V τ' j k := by
    intro τ' j k; rw [hR, hR]; split_ifs
    · exact le_rfl
    · exact w169736 _ _ _
  have w510840 : ∀ τ' j k, m ≤ k → w537011 E σ F V τ' j k = 0 := by
    intro τ' j k hk; rw [hR]; split_ifs
    · rfl
    · exact w235434 _ _ _ hk
  have w737560 : E.w323743 m (E.w740982 (E.w807316 (σ V) F V)) q :=
    ⟨hm1, hI.w206267, hI.w032480, w071471.w958108 E w535433 w421442 w178896, hq⟩
  have w736285 : E.w323743 m (E.w740982 (w537011 E σ F V)) q :=
    ⟨hm1, hI.w206267, hI.w032480, w071471.w958108 E w229416 w107813 w510840, hq⟩
  have w786050 : E.w323743 m (E.w740982 (E.w409180 σ F)) q :=
    ⟨hm1, hI.w206267, hI.w032480, w071471.w958108 E w590955 w169736 w235434, hq⟩
  have w168374 : E.w323743 m (E.v500975 (w637528 τ i (f a τ i))) q := by
    refine E.w813709 _ (fun τ' j => ?_) hm1 hI.w206267 hI.w032480 hq
    unfold w637528
    split_ifs
    · exact (hI.depth_le a τ i).trans hI.n_le_m
    · exact Nat.zero_le _
  have w386384 : ∀ τ' j μ, E.w740982 (E.w807316 (σ V) F V) τ' j μ ≤ E.v500975 (w637528 V.1 V.2 F) τ' j μ := by
    refine w071471.w962296 E w535433 (fun τ' j k hk => ?_)
    rw [hT]
    split_ifs with h
    · have h1 : τ' = V.1 := by rw [← h]
      have h2 : j = V.2 := by rw [← h]
      simp only [w637528, h1, h2, and_self, if_true] at hk
      exact w901358 _ _ _ (not_lt.1 hk)
    · rfl
  have w001909 : ∀ τ' j μ, E.w740982 (w537011 E σ F V) τ' j μ ≤ E.v500975 (w598260 E F V) τ' j μ := by
    refine w071471.w962296 E w229416 (fun τ' j k hk => ?_)
    rw [hR]
    split_ifs with h
    · rfl
    · by_cases hc : j < E.w646443 ∧ E.w889942 (τ', j) = (τ', j)
      · have hg : w598260 E F V τ' j = F := by
          simp only [w598260]
          rw [if_pos ⟨hc.1, hc.2, h⟩]
        rw [hg] at hk
        exact w901358 _ _ _ (not_lt.1 hk)
      · simp only [w541013.w409180]
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        exact hc ⟨h1, h2⟩
  have w553822 : ∀ τ' j, w637528 V.1 V.2 F τ' j ≤ m := by
    intro τ' j; unfold w637528; split_ifs
    · exact w115941
    · exact Nat.zero_le _
  have hdR : ∀ τ' j, w598260 E F V τ' j ≤ m := by
    intro τ' j; unfold w598260; split_ifs
    · exact w115941
    · exact Nat.zero_le _
  have hap : E.w431501 (w637528 V.1 V.2 F) (w598260 E F V) := by
    intro x y _ _ hfx hgy
    have hxV : x = V := by
      unfold w637528 at hfx
      split_ifs at hfx with hc
      · exact Prod.ext hc.1 hc.2
      · exact absurd rfl hfx
    unfold w598260 at hgy
    split_ifs at hgy with hc
    · have hy' : E.w889942 y = y := by simpa using hc.2.1
      have hyV : y ≠ V := by simpa using hc.2.2
      rw [hxV, w528567, hy']
      exact fun h => hyV h.symm
    · exact absurd rfl hgy
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [E.w.v462080, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have w275747 : ∀ g : w263970 L, (∀ τ' j, g τ' j ≤ F) → E.v333875 g ≤ Fintype.card E.w.D * E.w646443 * F := by
    intro g hg
    unfold w541013.v333875
    calc ∑ τ', ∑ j ∈ Finset.range E.w646443, g τ' j ≤ ∑ w259468 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.w646443, F :=
          Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun j _ => hg τ' j
      _ = Fintype.card E.w.D * E.w646443 * F := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, hcard, smul_eq_mul,
            smul_eq_mul, mul_assoc]
  have hgV : ∀ τ' j, w637528 V.1 V.2 F τ' j ≤ F := by
    intro τ' j; unfold w637528; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have w939040 : ∀ τ' j, w598260 E F V τ' j ≤ F := by
    intro τ' j; unfold w598260; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have w446516 : ((E.v333875 (w637528 V.1 V.2 F) + E.v333875 (w598260 E F V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 := w275747 _ hgV
    have h2 := w275747 _ w939040
    have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
    have w110546 : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast E.w.v304463
    have hdc : (Fintype.card E.w.D : ℝ) ≤ E.w.w809109 := E.w.w284840
    have w005232 : E.w.w809109 ^ 10 ≤ E.Z := E.w490487
    have w469865 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ E.Z := by
      have a1 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ (Fintype.card E.w.D : ℝ) ^ 10 := pow_le_pow_right₀ w110546 (by norm_num)
      have a2 : (Fintype.card E.w.D : ℝ) ^ 10 ≤ E.w.w809109 ^ 10 := pow_le_pow_left₀ (by linarith) hdc 10
      linarith
    have w522437 : 2 * (Fintype.card E.w.D : ℝ) ≤ E.Z := by nlinarith
    have w344882 : (E.w646443 : ℝ) ≤ E.Z := by
      have hK : E.w646443 ≤ E.g.K := by
        rw [E.w749008]
        have := E.w477225
        nlinarith
      exact (Nat.cast_le.2 hK).trans E.w755441
    have w707145 : (F : ℝ) ≤ E.Z := (Nat.cast_le.2 w115941).trans hI.w032480
    have hsum : ((E.v333875 (w637528 V.1 V.2 F) + E.v333875 (w598260 E F V) : ℕ) : ℝ) ≤
        2 * ((Fintype.card E.w.D : ℝ) * E.w646443 * F) := by
      have := Nat.add_le_add h1 h2
      have h' : ((E.v333875 (w637528 V.1 V.2 F) + E.v333875 (w598260 E F V) : ℕ) : ℝ) ≤
          ((Fintype.card E.w.D * E.w646443 * F + Fintype.card E.w.D * E.w646443 * F : ℕ) : ℝ) := Nat.cast_le.2 this
      push_cast at h' ⊢
      linarith
    have w935293 : (0 : ℝ) ≤ E.w646443 := Nat.cast_nonneg _
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    calc ((E.v333875 (w637528 V.1 V.2 F) + E.v333875 (w598260 E F V) : ℕ) : ℝ)
        ≤ 2 * ((Fintype.card E.w.D : ℝ) * E.w646443 * F) := hsum
      _ = (2 * (Fintype.card E.w.D : ℝ)) * E.w646443 * F := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul w522437 w344882 w935293 (by linarith)) w707145 hF0 (by positivity)
      _ = E.Z ^ 3 := by ring
  have w058789 : ∀ W, E.w454603 (w637528 V.1 V.2 F) W ≤ F := by
    intro W
    unfold w541013.w454603
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = W), w637528 V.1 V.2 F x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = W), if x = V then F else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold w637528
          by_cases h : x = V
          · rw [if_pos h]
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
          · rw [if_neg h, if_neg]
            exact fun hc => h (Prod.ext hc.1 hc.2)
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  have w767990 : ∀ W, E.w454603 (w598260 E F V) W ≤ F := by
    intro W
    unfold w541013.w454603
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = W), w598260 E F V x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = W), if x = W then F else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxW : E.w889942 x = W := (Finset.mem_filter.1 hx).2
          unfold w598260
          split_ifs with hc h
          · exact le_rfl
          · exfalso
            have hx' : E.w889942 x = x := by simpa using hc.2.1
            exact h (hx'.symm.trans hxW)
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  exact ⟨hsplit, w737560, w736285, w786050, w168374, w386384, w001909, w553822, hdR, hap, w446516, w058789, w767990⟩

end w920300.w541013.w614937

end
