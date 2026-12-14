module
public import P.M61395
public import P.M95153
public import P.M46192
public import P.M14585

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

theorem w142883 {F : Type} [Field F] [NumberField F] (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, IntermediateField.subset_adjoin ℚ S hz⟩, hz, rfl⟩⟩

private theorem w324144 {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private theorem w558616 (w580392 : w127424) (facts : w643253)
    (sum : ∀ d, w106776 {d} fun C L => L + C) (d c : ℕ) (hc : c ≠ 0) : ∃ L : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ s : Finset (F × F), (∀ p ∈ s, p ∈ w967160 a b (c : F) ∧ p.1 * p.2 ≠ 0) →
        s.card ≤ d * (L + 1) := by
  obtain ⟨w151962, w436837, hh⟩ := id w580392
  obtain ⟨L, hL⟩ := w385828 w580392 facts sum d c hc (w151962 + w151962 ^ 2)
  refine ⟨L, fun F _ _ hd a b hΔ s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨P, w027417, hPs, w871767⟩ := w213249 (fun p : F × F => w557612 a b p.1) s
  have hn : 0 < s.card := by omega
  have w788995 : ∀ i, (P i).2 ^ 2 = (P i).1 ^ 3 + a * (P i).1 + b := fun i => (hs _ (hPs i)).1.1
  have w704251 : ∀ i j, i ≤ j → w557612 a b (P i).1 ≤ w557612 a b (P j).1 :=
    fun i j hij => w871767 hij
  set u := (P ⟨0, hn⟩).1 / (P ⟨0, hn⟩).2 with w428303
  have hu : u ≠ 0 := by
    have h0 := (hs _ (hPs ⟨0, hn⟩)).2
    exact div_ne_zero (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  set a' := u ^ 4 * a with w506387
  set b' := u ^ 6 * b with w671966
  have w814731 : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0 := by
    have : 4 * a' ^ 3 + 27 * b' ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  let Q : Fin s.card → F × F := fun i => (u ^ 2 * (P i).1, u ^ 3 * (P i).2)
  have w931161 : ∀ i, (Q i).2 ^ 2 = (Q i).1 ^ 3 + a' * (Q i).1 + b' := fun i => by
    simp only [Q, a', b']
    linear_combination u ^ 6 * w788995 i
  have w662433 : ∀ i, w557612 a' b' (Q i).1 = w557612 a b (P i).1 := fun i =>
    (hh F a b _ _ (w788995 i) hΔ).2.2.1 u hu
  have w121828 : ∀ H, w557612 a b (P ⟨0, hn⟩).1 ≤ H → ht a' + ht b' ≤ w151962 * (1 + H) := by
    intro H hH
    calc ht a' + ht b' ≤ w151962 * (1 + w557612 a b (P ⟨0, hn⟩).1) :=
          (hh F a b _ _ (w788995 ⟨0, hn⟩) hΔ).2.2.2.1
      _ ≤ w151962 * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) w436837
  have w447124 : ∀ i H, w557612 a b (P ⟨0, hn⟩).1 ≤ H → w557612 a b (P i).1 ≤ H →
      ht (Q i).1 + ht (Q i).2 ≤ (w151962 + w151962 ^ 2) * (1 + H) := by
    intro i H h0 hi
    have h := (hh F a' b' _ _ (w931161 i) w814731).2.1
    rw [w662433] at h
    have hm := w121828 H h0
    calc ht (Q i).1 + ht (Q i).2 ≤ w151962 * (1 + ht a' + ht b' + w557612 a b (P i).1) := h
      _ ≤ w151962 * (1 + w151962 * (1 + H) + H) := mul_le_mul_of_nonneg_left (by linarith) w436837
      _ = (w151962 + w151962 ^ 2) * (1 + H) := by ring
  let S : ℕ → Set F := fun i => {a', b'} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let w176945 : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone w176945 := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, w000213⟩ := w632197 w176945 hmono (L + 1)
  rw [hd] at hj
  have h2 : j * (L + 1) + L + 1 = (j + 1) * (L + 1) := by ring
  have h1 : (j + 1) * (L + 1) ≤ d * (L + 1) := Nat.mul_le_mul_right _ hj
  set i₀ := j * (L + 1) with w725186
  have hi₀ : i₀ + L < s.card := by omega
  set K := w176945 i₀ with w347109
  have w098788 : ∀ i : Fin s.card, i.val ≤ i₀ + L → (Q i).1 ∈ K ∧ (Q i).2 ∈ K := by
    intro i hi
    have hlt : i.val < (j + 1) * (L + 1) := by omega
    have hm : (Q i).1 ∈ w176945 ((j + 1) * (L + 1)) ∧ (Q i).2 ∈ w176945 ((j + 1) * (L + 1)) :=
      ⟨IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inl rfl⟩),
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inr rfl⟩)⟩
    rw [← w000213] at hm
    exact hm
  have w482339 : a' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
  have w782917 : b' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ rfl))
  let w752815 : K := ⟨a', w482339⟩
  let w892533 : K := ⟨b', w782917⟩
  let idx : Fin (L + 1) → Fin s.card := fun k => ⟨i₀ + k.val, by have := k.isLt; omega⟩
  have hidx : ∀ k, (idx k).val ≤ i₀ + L := fun k => by have := k.isLt; simp only [idx]; omega
  let pt : Fin (L + 1) → K × K := fun k =>
    (⟨(Q (idx k)).1, (w098788 _ (hidx k)).1⟩, ⟨(Q (idx k)).2, (w098788 _ (hidx k)).2⟩)
  have hinj : Function.Injective pt := by
    intro k k' h
    simp only [pt, Prod.mk.injEq, Subtype.mk.injEq, Q] at h
    have e1 : (P (idx k)).1 = (P (idx k')).1 := mul_left_cancel₀ (pow_ne_zero 2 hu) h.1
    have e2 : (P (idx k)).2 = (P (idx k')).2 := mul_left_cancel₀ (pow_ne_zero 3 hu) h.2
    have := congrArg Fin.val (w027417 (Prod.ext e1 e2))
    simp only [idx] at this
    exact Fin.ext (by omega)
  set H := w557612 a b (P (idx 0)).1 with w234909
  have w391435 : w557612 a b (P ⟨0, hn⟩).1 ≤ H := w704251 _ _ (by simp [Fin.le_def, idx])
  have w137797 : ∀ k, H ≤ w557612 a b (P (idx k)).1 := fun k => w704251 _ _ (by simp [Fin.le_def, idx])
  have w858620 : ∀ z : K, ht z = ht (z : F) := fun z => (facts.2.2 K F (algebraMap K F) z).symm
  have hab : ht w752815 + ht w892533 ≤ (w151962 + w151962 ^ 2) * (1 + H) := by
    rw [w858620, w858620]
    have := w121828 H w391435
    nlinarith [sq_nonneg w151962, w324144 (F := F) a', (hh F a b _ _ (w788995 (idx 0)) hΔ).1]
  have w703701 : 4 * w752815 ^ 3 + 27 * w892533 ^ 2 ≠ 0 := by
    intro h
    apply w814731
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have key := hL K w752815 w892533 (((↑) : K → F) ⁻¹' S i₀) (Set.range pt) H
    (hd ▸ Submodule.finrank_le K.toSubalgebra.toSubmodule) w703701 (w142883 (S i₀))
    (hh F a b _ _ (w788995 (idx 0)) hΔ).1 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [w858620]
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · have hm := w121828 H w391435
      have w152520 := (hh F a b _ _ (w788995 (idx 0)) hΔ).1
      rcases hz with hz | hz <;> rw [hz] <;>
        nlinarith [sq_nonneg w151962, w324144 a', w324144 b']
    · have hq := w447124 i H w391435 (w704251 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [w324144 (Q i).2]
    · have hq := w447124 i H w391435 (w704251 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [w324144 (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have w504942 : (pt k).2 ^ 2 = (pt k).1 ^ 3 + w752815 * (pt k).1 + w892533 := by
      apply Subtype.ext
      simpa [pt, w752815, w892533] using w931161 (idx k)
    refine ⟨w504942, ?_, fun w w911673 w351557 ha hb w085651 => ?_⟩
    · have hw := (hh K w752815 w892533 _ _ w504942 w703701).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change H ≤ w557612 a' b' (Q (idx k)).1
      rw [w662433]
      exact w137797 k
    · exact w433423 K (hs _ (hPs (idx k))).1.2 (a' := w752815) (b' := w892533) (x' := (pt k).1)
        rfl rfl (by simp) rfl w w911673 w351557 ha hb w085651

theorem w407601 : w145914 := by
  intro w580392 facts sum d c hc
  obtain ⟨L, hL⟩ := w558616 w580392 facts sum d c hc
  refine ⟨d * (L + 1) + 5, fun F _ _ hd a b hΔ => ?_⟩
  have hsub : w967160 a b (c : F) ⊆ {p ∈ w967160 a b (c : F) | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have w137697 : {p ∈ w967160 a b (c : F) | p.1 * p.2 ≠ 0}.encard ≤ (d * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, w082701, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard := hL F hd a b hΔ htf.toFinset (fun p hp => w082701 ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (w967160 a b (c : F)).encard
      ≤ ({p ∈ w967160 a b (c : F) | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (d * (L + 1) : ℕ) + 5 := add_le_add w137697 (w509682 a b)
    _ = ((d * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring

end w387988.Integral
