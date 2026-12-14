import P.M30414

noncomputable section

namespace w439130.w893729.Val.w154550

open Polynomial
open scoped NNReal

theorem w445536 {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (S : Finset ι) (δ : ι → Γ)
    (τ ρ : Γ) (m : ℕ) (hI : ∀ l ∈ S, δ l ≤ τ → δ l ≤ ρ) (w513829 : ∀ l ∈ S, ¬δ l ≤ τ → ρ ≤ δ l) :
    ∏ l ∈ S, max ρ (δ l) ^ m =
      ρ ^ ((S.filter fun l => δ l ≤ τ).card * m) * ∏ l ∈ S.filter (fun l => ¬δ l ≤ τ), δ l ^ m := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun l => δ l ≤ τ)]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => ρ ^ m) fun l hl => by
      rw [Finset.mem_filter] at hl
      rw [max_eq_left (hI l hl.1 hl.2)], Finset.prod_const, ← pow_mul, mul_comm]
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [Finset.mem_filter] at hl
    rw [max_eq_right (w513829 l hl.1 hl.2)]

theorem w511853 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  simpa [inv_mul_cancel_left₀ hc] using h'

theorem w195024 {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (S : Finset ι) (δ : ι → Γ)
    (τ γ : Γ) (m j : ℕ) (hδ : ∀ l ∈ S, δ l ≠ 0) (hS : S.Nonempty)
    (w795580 : γ ≠ 0 → j ≤ S.card * m)
    (H : ∀ j' ∈ S, γ * δ j' ^ j ≤ ∏ l ∈ S, max (δ j') (δ l) ^ m) :
    γ * τ ^ j ≤ ∏ l ∈ S, max τ (δ l) ^ m := by
  by_cases hγ : γ = 0
  · rw [hγ, zero_mul]; exact zero_le
  set I := S.filter fun l => δ l ≤ τ with w414730
  set J := S.filter fun l => ¬δ l ≤ τ with w094489
  set P := ∏ l ∈ J, δ l ^ m with w799076
  have w722885 : ∏ l ∈ S, max τ (δ l) ^ m = τ ^ (I.card * m) * P :=
    w445536 S δ τ τ m (fun _ _ h => h) (fun _ _ h => (not_le.mp h).le)
  rw [w722885]
  by_cases hA : J.Nonempty ∧ I.card * m ≤ j
  · obtain ⟨w108903, hle⟩ := hA
    obtain ⟨j', w208992, w159613⟩ := J.exists_min_image δ w108903
    have w335656 : j' ∈ S := (Finset.mem_filter.mp w208992).1
    have w627962 : τ ≤ δ j' := (not_le.mp (Finset.mem_filter.mp w208992).2).le
    have hsplit : ∏ l ∈ S, max (δ j') (δ l) ^ m = δ j' ^ (I.card * m) * P :=
      w445536 S δ τ (δ j') m (fun _ _ h => h.trans w627962)
        (fun l hl h => w159613 l (Finset.mem_filter.mpr ⟨hl, h⟩))
    have H' := H j' w335656
    rw [hsplit] at H'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
    have w713276 : δ j' ^ (I.card * m) ≠ 0 := pow_ne_zero _ (hδ j' w335656)
    have h1 : γ * δ j' ^ e ≤ P := by
      rw [pow_add] at H'
      have : δ j' ^ (I.card * m) * (γ * δ j' ^ e) ≤ δ j' ^ (I.card * m) * P := by
        calc δ j' ^ (I.card * m) * (γ * δ j' ^ e) = γ * (δ j' ^ (I.card * m) * δ j' ^ e) := by
              rw [mul_left_comm]
          _ ≤ δ j' ^ (I.card * m) * P := H'
      exact w511853 w713276 this
    calc γ * τ ^ (I.card * m + e) = τ ^ (I.card * m) * (γ * τ ^ e) := by rw [pow_add]; ac_rfl
      _ ≤ τ ^ (I.card * m) * (γ * δ j' ^ e) := by gcongr
      _ ≤ τ ^ (I.card * m) * P := by gcongr
  · have hIn : I.Nonempty := by
      by_contra hI
      rw [Finset.not_nonempty_iff_eq_empty] at hI
      apply hA
      refine ⟨?_, by rw [hI]; simp⟩
      obtain ⟨l, hl⟩ := hS
      by_cases h : δ l ≤ τ
      · exact absurd (Finset.mem_filter.mpr ⟨hl, h⟩) (hI ▸ Finset.notMem_empty l)
      · exact ⟨l, Finset.mem_filter.mpr ⟨hl, h⟩⟩
    have hle : j ≤ I.card * m := by
      by_cases w108903 : J.Nonempty
      · exact (not_le.mp fun h => hA ⟨w108903, h⟩).le
      · rw [Finset.not_nonempty_iff_eq_empty] at w108903
        have hIS : I = S := by
          rw [w414730, Finset.filter_eq_self]
          intro l hl
          by_contra h
          have : l ∈ J := Finset.mem_filter.mpr ⟨hl, h⟩
          rw [w108903] at this
          exact Finset.notMem_empty l this
        rw [hIS]; exact w795580 hγ
    obtain ⟨j', w788456, hmax⟩ := I.exists_max_image δ hIn
    have w335656 : j' ∈ S := (Finset.mem_filter.mp w788456).1
    have w464208 : δ j' ≤ τ := (Finset.mem_filter.mp w788456).2
    have hsplit : ∏ l ∈ S, max (δ j') (δ l) ^ m = δ j' ^ (I.card * m) * P :=
      w445536 S δ τ (δ j') m (fun l hl h => hmax l (Finset.mem_filter.mpr ⟨hl, h⟩))
        (fun _ _ h => w464208.trans (not_le.mp h).le)
    have H' := H j' w335656
    rw [hsplit] at H'
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he] at H' ⊢
    have h1 : γ ≤ δ j' ^ e * P := by
      have : δ j' ^ j * γ ≤ δ j' ^ j * (δ j' ^ e * P) := by
        calc δ j' ^ j * γ = γ * δ j' ^ j := mul_comm _ _
          _ ≤ δ j' ^ (j + e) * P := H'
          _ = δ j' ^ j * (δ j' ^ e * P) := by rw [pow_add, mul_assoc]
      exact w511853 (pow_ne_zero _ (hδ j' w335656)) this
    calc γ * τ ^ j ≤ δ j' ^ e * P * τ ^ j := by gcongr
      _ ≤ τ ^ e * P * τ ^ j := by gcongr
      _ = τ ^ (j + e) * P := by rw [pow_add]; ac_rfl

theorem w030817 {k K : Type} [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0)
    (V : ValuationSubring K) (hV : ∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) (a a' : k) :
    β a ≤ β a' ↔ V.valuation (algebraMap k K a) ≤ V.valuation (algebraMap k K a') := by
  by_cases ha' : a' = 0
  · subst ha'
    simp
  have h1 : β a' ≠ 0 := (Valuation.ne_zero_iff β).mpr ha'
  have h2 : V.valuation (algebraMap k K a') ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap k K).injective).mpr ha')
  rw [← div_le_one₀ (pos_iff_ne_zero.mpr h1), ← Valuation.map_div, ← hV,
    ← V.valuation_le_one_iff, map_div₀, Valuation.map_div, div_le_one₀ (pos_iff_ne_zero.mpr h2)]

theorem w636921 {k K : Type} [Field k] [Field K] [Algebra k K] (V : ValuationSubring K) (x : K)
    (c c' : k) (w752278 : V.valuation (x - algebraMap k K c) ≤ V.valuation (x - algebraMap k K c')) :
    V.valuation (x - algebraMap k K c') =
      max (V.valuation (x - algebraMap k K c)) (V.valuation (algebraMap k K (c - c'))) := by
  have he : x - algebraMap k K c' = (x - algebraMap k K c) + algebraMap k K (c - c') := by
    rw [map_sub]; ring
  rw [he]
  by_cases h : V.valuation (x - algebraMap k K c) = V.valuation (algebraMap k K (c - c'))
  · rw [← h, max_self]
    refine le_antisymm ?_ ?_
    · exact (Valuation.map_add _ _ _).trans (by rw [← h, max_self])
    · rw [← he]; exact w752278
  · exact Valuation.map_add_of_distinct_val _ h

theorem w066318 {k K : Type} [Field k] [Field K] [Algebra k K] (x : K) (c : k) (p : k[X]) :
    aeval x p = ∑ j ∈ Finset.range ((taylor c p).natDegree + 1),
      algebraMap k K ((taylor c p).coeff j) * (x - algebraMap k K c) ^ j := by
  have h : aeval x p = aeval (x - algebraMap k K c) (taylor c p) := by
    rw [taylor_apply, aeval_comp]; simp
  rw [h, aeval_eq_sum_range]
  simp only [Algebra.smul_def]

end w439130.w893729.Val.w154550

namespace w439130.w893729.Val

open Polynomial w154550
open scoped NNReal

theorem w319018 : w643904 := by
  intro hPL k K _ _ _ β V x s m b i p hV hb hs hx w795580 w752278 w685657
  set t := x - algebraMap k K (b i) with w709570
  set S := Finset.univ.erase i with w677583
  set q := taylor (b i) p with w072005
  have ht : t ≠ 0 := sub_ne_zero.mpr (hx _)
  have w156631 : ∀ l ∈ S, b i - b l ≠ 0 := fun l hl =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hl).1 (hb h).symm
  have hSc : S.card = s - 1 := by
    rw [w677583, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hSn : S.Nonempty := by
    rw [← Finset.card_pos, hSc]; omega
  have hD : ∀ l, x - algebraMap k K (b l) ≠ 0 := fun l => sub_ne_zero.mpr (hx _)
  have w889214 : V.valuation ((∏ l ∈ S, (x - algebraMap k K (b l))) ^ m) =
      ∏ l ∈ S, max (V.valuation t) (V.valuation (algebraMap k K (b i - b l))) ^ m := by
    rw [map_pow, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [w636921 V x (b i) (b l) (w752278 l)]
  have w564942 : (∏ l ∈ S, (x - algebraMap k K (b l))) ^ m ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => hD l)
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr w564942)),
    w889214, w066318 x (b i) p]
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [map_mul, map_pow]
  refine w195024 S (fun l => V.valuation (algebraMap k K (b i - b l))) (V.valuation t) (V.valuation (algebraMap k K (q.coeff j))) m j
    (fun l hl => (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap k K).injective).mpr (w156631 l hl)))
    hSn ?_ ?_
  · intro hγ
    have hc : q.coeff j ≠ 0 := fun h => hγ (by rw [h, map_zero, map_zero])
    have := le_natDegree_of_ne_zero hc
    rw [w072005, natDegree_taylor] at this
    rw [hSc]; omega
  · intro j' hj'
    have w200045 : j' ≠ i := (Finset.mem_erase.mp hj').1
    set d := b i - b j' with w257869
    have hd : d ≠ 0 := w156631 j' hj'
    have hρ : (0 : ℝ) < (β d : ℝ) := by
      rw [NNReal.coe_pos, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff β).mpr hd
    have hc := (hPL k β (b i) (β d) hρ).coeff p j
    have hg := w685657 j' w200045
    set e : k → k := fun a => if β d ≤ β a then a else d with w768611
    have he : ∀ a, β (e a) = max (β d) (β a) := fun a => by
      by_cases h : β d ≤ β a
      · simp [w768611, h]
      · simp [w768611, h, max_eq_left (not_le.mp h).le]
    have w806057 : ∀ a, V.valuation (algebraMap k K (e a)) = max (V.valuation (algebraMap k K d)) (V.valuation (algebraMap k K a)) := fun a => by
      by_cases h : β d ≤ β a
      · have h' := (w030817 β V hV d a).mp h
        simp [w768611, h, h']
      · have h' : ¬ V.valuation (algebraMap k K d) ≤ V.valuation (algebraMap k K a) := fun h' => h ((w030817 β V hV d a).mpr h')
        simp [w768611, h, max_eq_left (not_le.mp h').le]
    have hR : β (q.coeff j * d ^ j) ≤ β (∏ l ∈ S, e (b i - b l) ^ m) := by
      have h1 : ((β (q.coeff j) * β d ^ j : ℝ≥0) : ℝ) ≤ ((∏ l ∈ S, max (β d) (β (b i - b l))) ^ m : ℝ≥0) := by
        push_cast
        exact hc.trans (by exact_mod_cast hg)
      rw [map_mul, map_pow, map_prod]
      simp only [map_pow, he]
      rw [Finset.prod_pow]
      exact_mod_cast h1
    have hV' := (w030817 β V hV _ _).mp hR
    simp only [map_mul, map_pow, map_prod] at hV'
    simpa only [w806057] using hV'

end w439130.w893729.Val
