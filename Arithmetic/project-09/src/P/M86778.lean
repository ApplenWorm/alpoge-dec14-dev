module
public import P.M11438

@[expose] public section

noncomputable section
namespace w439130.V.v878938.w094451
open MvPolynomial Finset

variable (S : System)

def v015178 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) (I : S.σ → S.σ ⊕ S.ν) : F :=
  (Matrix.of fun s t => v s (I t)).det

theorem w525516 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F)
    (hx : ∀ i, aeval x (S.ρ i) = 0) (B : S.B) (i : S.ν) :
    ∑ l ∈ univ.filter (fun l => S.β l = B), x l * aeval x (pderiv l (S.ρ i)) = 0 := by
  obtain ⟨k, hk⟩ := S.homogeneous i
  have hB : (S.ρ i).IsWeightedHomogeneous (fun l => (Pi.single (S.β l) 1 : S.B → ℕ) B) (k B) := by
    intro d hd
    rw [← hk hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
    simp only [Pi.smul_apply]
  have e := congrArg (aeval x) hB.sum_weight_X_mul_pderiv
  simp only [map_sum, map_nsmul, map_mul, aeval_X, hx i, smul_zero] at e
  rw [← e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : S.β l = B
  · simp [hl]
  · simp [hl, Pi.single_apply, Ne.symm hl]

theorem w109393 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.v724991 x v) (B : S.B) (l : S.σ ⊕ S.ν) :
    ∑ r ∈ univ.filter (fun r => S.β (.inl r) = B), x (.inl r) * v r l =
      if S.β l = B then x l else 0 := by
  obtain ⟨hz, w557112, w573381, htan⟩ := h
  obtain ⟨w, hw⟩ : ∃ w : S.σ ⊕ S.ν → F, ∀ l, w l = (if S.β l = B then x l else 0) -
      ∑ r ∈ univ.filter (fun r => S.β (.inl r) = B), x (.inl r) * v r l := ⟨_, fun _ => rfl⟩
  have hwl : ∀ t, w (.inl t) = 0 := by
    intro t
    rw [hw]
    simp only [w573381, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs <;> simp
  have hwt : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0 := by
    intro i
    simp only [hw, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∑ l, (if S.β l = B then x l else 0) * aeval x (pderiv l (S.ρ i)) = 0 := by
      have e0 := w525516 S x hz B i
      rw [Finset.sum_filter] at e0
      exact Eq.trans (Finset.sum_congr rfl fun l _ => by split_ifs <;> simp) e0
    have h2 : ∀ r, ∑ l, x (.inl r) * v r l * aeval x (pderiv l (S.ρ i)) = 0 := fun r => by
      simp only [mul_assoc, ← Finset.mul_sum, htan r i, mul_zero]
    rw [h1, Finset.sum_eq_zero fun r _ => h2 r, sub_zero]
  have hwr : (fun j => w (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero w557112
    funext i
    have e := hwt i
    rw [Fintype.sum_sum_type] at e
    simp only [hwl, zero_mul, Finset.sum_const_zero, zero_add] at e
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hw0 : w l = 0 := by
    cases l with
    | inl t => exact hwl t
    | inr j => exact congrFun hwr j
  rw [hw] at hw0
  exact (sub_eq_zero.mp hw0).symm

theorem w007149 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.v724991 x v) (abv : AbsoluteValue F ℝ) (κ : ℝ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m)
    {I : S.σ → S.σ ⊕ S.ν} (hI : ∀ t, S.β (I t) = S.β (.inl t)) (s : S.σ) {b : S.σ ⊕ S.ν}
    (hb : S.β b = S.β (.inl s)) (hmax : ∀ l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x b))
    (hxb : x b ≠ 0) :
    ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (v015178 S v I) ≤ κ * abv (v015178 S v (Function.update I t b)) := by
  classical
  set A : Matrix S.σ S.σ F := Matrix.of fun r t => v r (I t) with hA
  have hc : ∀ t, Matrix.cramer A (fun r => v r b) t = v015178 S v (Function.update I t b) := by
    intro t
    rw [Matrix.cramer_apply, v015178]
    congr 1
    ext r t'
    by_cases ht : t' = t
    · subst ht
      simp [Matrix.updateCol_apply]
    · simp [Matrix.updateCol_apply, hA, ht, Function.update_of_ne ht]
  have key : v015178 S v I * x b = ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      v015178 S v (Function.update I t b) := by
    have e := congrArg (fun y : S.σ → F =>
      ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * y r)
      (Matrix.mulVec_cramer A (fun r => v r b))
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hc] at e
    have lhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)),
        x (.inl r) * ∑ t, A r t * v015178 S v (Function.update I t b) =
        ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) * v015178 S v (Function.update I t b) := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul, ← w109393 S h]
      rfl
    have rhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * (A.det * v r b) =
        v015178 S v I * x b := by
      simp only [mul_left_comm _ A.det, ← Finset.mul_sum, w109393 S h, hb, if_true]
      rfl
    rw [← lhs, ← rhs]
    exact e.symm
  obtain ⟨t0, w846707, w904768⟩ := Finset.exists_max_image (univ.filter fun t => S.β (.inl t) = S.β (.inl s))
    (fun t => abv (v015178 S v (Function.update I t b))) ⟨s, by simp⟩
  refine ⟨t0, (Finset.mem_filter.mp w846707).2, ?_⟩
  have w291390 : 0 < abv (x b) := abv.pos hxb
  have hsum := hκ (fun t => (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      v015178 S v (Function.update I t b)) (abv (x b) * abv (v015178 S v (Function.update I t0 b)))
    (by positivity) (fun t => by
      split_ifs with w982066
      · rw [map_mul]
        exact mul_le_mul (hmax _ w982066) (w904768 t (by simp [← hI t, w982066])) (abv.nonneg _) (abv.nonneg _)
      · simp only [zero_mul, map_zero]
        positivity)
  rw [← key, map_mul] at hsum
  have h2 : abv (v015178 S v I) * abv (x b) ≤
      (κ * abv (v015178 S v (Function.update I t0 b))) * abv (x b) := by
    calc _ ≤ κ * (abv (x b) * abv (v015178 S v (Function.update I t0 b))) := hsum
      _ = _ := by ring
  exact le_of_mul_le_mul_right h2 w291390

theorem w081159 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (v : S.σ → S.σ ⊕ S.ν → F)
    (I : S.σ → S.σ ⊕ S.ν) (e : Equiv.Perm S.σ) : abv (v015178 S v (I ∘ e)) = abv (v015178 S v I) := by
  have h : v015178 S v (I ∘ e) = (Equiv.Perm.sign e : ℤ) * v015178 S v I := by
    rw [v015178, v015178, ← Matrix.det_permute']
    rfl
  rw [h, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he <;> simp [he]

theorem w006420 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.v724991 x v) {lead : S.B → S.σ} (abv : AbsoluteValue F ℝ) (κ : ℝ) (w169478 : 1 ≤ κ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m)
    (b : S.B → S.σ ⊕ S.ν) (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s))
    (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0) :
    ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
      (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
      ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
        abv (v015178 S v J) ≤ κ ^ Fintype.card S.σ * abv (v015178 S v I) := by
  classical
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with w926297
  have w713276 : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [w926297, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, w859584, w651298⟩ := Finset.exists_max_image good (fun I => abv (v015178 S v I)) w713276
  have w913273 := w859584
  simp only [w926297, Finset.mem_filter, Finset.mem_univ, true_and] at w913273
  refine ⟨I, w913273.1, w913273.2, ?_⟩
  set w757149 : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with w373821
  have w646646 : 0 ≤ abv (v015178 S v I) := abv.nonneg _
  have w531677 : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → w757149 J = ∅ → abv (v015178 S v J) ≤ abv (v015178 S v I) := by
    intro J w513829 w531709
    apply w651298
    simp only [w926297, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨w513829, fun s hs => ?_⟩
    by_contra w713276
    have hmem : s ∈ w757149 J := by simp [w373821, hs, w713276]
    rw [w531709] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (w757149 J).card ≤ n →
      abv (v015178 S v J) ≤ κ ^ n * abv (v015178 S v I) := by
    intro n
    induction n with
    | zero =>
      intro J w513829 hc
      simpa using w531677 J w513829 (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J w513829 hc
      by_cases w531709 : w757149 J = ∅
      · calc abv (v015178 S v J) ≤ abv (v015178 S v I) := w531677 J w513829 w531709
          _ ≤ κ ^ (n + 1) * abv (v015178 S v I) := le_mul_of_one_le_left w646646 (one_le_pow₀ w169478)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr w531709
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [w373821] using hs
      obtain ⟨t, ht, hle⟩ := w007149 S h abv κ hκ w513829 s (hb s) (hmax s) (hxb s)
      set J' : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) ∘ Equiv.swap s t with hJ'
      have w577735 : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, Function.update_self, hb s]
        by_cases w098450 : r = t
        · have hst : s ≠ t := fun hh => hrs (w098450.trans hh.symm)
          rw [w098450, Equiv.swap_apply_right, Function.update_of_ne hst, w513829 s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs w098450, Function.update_of_ne w098450, w513829 r]
      have hsub : w757149 J' ⊆ (w757149 J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [w373821] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, Function.update_self]
        have w098450 : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have w495434 : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs w098450, Function.update_of_ne w098450]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [w373821, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, w495434 ▸ hr'.2⟩
      have hc' : (w757149 J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have h2 := ih J' w577735 hc'
      rw [hJ', w081159 S] at h2
      calc abv (v015178 S v J) ≤ κ * abv (v015178 S v (Function.update J t (b (S.β (.inl s))))) := hle
        _ ≤ κ * (κ ^ n * abv (v015178 S v I)) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = κ ^ (n + 1) * abv (v015178 S v I) := by ring
  intro J w513829
  exact step _ J w513829 (Finset.card_le_univ _)

end w439130.V.v878938.w094451
