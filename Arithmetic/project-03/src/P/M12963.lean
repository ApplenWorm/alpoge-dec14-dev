module
public import P.M25712
public import P.M36548
public import P.M78654

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

private theorem w996011 (w580392 : w127424) (w621114 : w568987)
    (sum : w172136) {G : ℕ → ℕ} (hG : w767388 G) (facts : w171614 G) (fibre : w607234 G)
    {F : Type} [Field F] [NumberField F] (a b c : F) (H : ℕ) (hc : c ≠ 0) (w702812 : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (s : Finset (F × F))
    (hs : ∀ p ∈ s, p ∈ w967160 a b c ∧ p.1 * p.2 ≠ 0) :
    s.card ≤ finrank ℚ F * (w739338 G (finrank ℚ F) H + 1) := by
  obtain ⟨w151962, w436837, hh⟩ := id w580392
  set d := finrank ℚ F with hd
  set L := w739338 G d H with hL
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
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)
  have w121828 : ∀ W, w557612 a b (P ⟨0, hn⟩).1 ≤ W → ht a' + ht b' ≤ 100 * (1 + W) := by
    intro W hW
    calc ht a' + ht b' ≤ 100 * (1 + w557612 a b (P ⟨0, hn⟩).1) :=
          (w621114 F a b _ _ (w788995 ⟨0, hn⟩) hΔ).2
      _ ≤ 100 * (1 + W) := by linarith
  have w447124 : ∀ i W, w557612 a b (P ⟨0, hn⟩).1 ≤ W → w557612 a b (P i).1 ≤ W →
      ht (Q i).1 + ht (Q i).2 ≤ 10100 * (1 + W) := by
    intro i W h0 hi
    have h := (w621114 F a' b' _ _ (w931161 i) w814731).1
    rw [w662433] at h
    have hm := w121828 W h0
    linarith
  let S : ℕ → Set F := fun i => {a', b', c} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let w176945 : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone w176945 := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, w000213⟩ := w632197 w176945 hmono (L + 1)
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
  have w782917 : b' ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have w982931 : c ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  let w752815 : K := ⟨a', w482339⟩
  let w892533 : K := ⟨b', w782917⟩
  let w067778 : K := ⟨c, w982931⟩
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
  set W := w557612 a b (P (idx 0)).1 with w347598
  have w547309 : 0 ≤ W := (hh F a b _ _ (w788995 (idx 0)) hΔ).1
  have w367516 : w557612 a b (P ⟨0, hn⟩).1 ≤ W := w704251 _ _ (by simp [Fin.le_def, idx])
  have w845381 : ∀ k, W ≤ w557612 a b (P (idx k)).1 := fun k => w704251 _ _ (by simp [Fin.le_def, idx])
  have w858620 : ∀ z : K, ht z = ht (z : F) := fun z => (w645699 w580392 (algebraMap K F) z).symm
  have hm := w121828 W w367516
  have hab : ht w752815 + ht w892533 ≤ 10100 * (1 + W) := by
    rw [w858620, w858620]
    change ht a' + ht b' ≤ _
    linarith
  have w703701 : 4 * w752815 ^ 3 + 27 * w892533 ^ 2 ≠ 0 := by
    intro h
    apply w814731
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have w284725 : w067778 ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have w721090 : ht w067778 ≤ H := by rw [w858620]; exact w702812
  have key := w377528 w621114 sum hG facts fibre d H w752815 w892533 w067778 (((↑) : K → F) ⁻¹' S i₀)
    (Set.range pt) W (Submodule.finrank_le K.toSubalgebra.toSubmodule) w284725 w721090 w703701
    (w142883 (S i₀)) w547309 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [w858620]
    have w152520 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · rcases hz with hz | hz | hz <;> rw [hz]
      · linarith [hnn b']
      · linarith [hnn a']
      · linarith
    · have hq := w447124 i W w367516 (w704251 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).2]
    · have hq := w447124 i W w367516 (w704251 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have w504942 : (pt k).2 ^ 2 = (pt k).1 ^ 3 + w752815 * (pt k).1 + w892533 := by
      apply Subtype.ext
      simpa [pt, w752815, w892533] using w931161 (idx k)
    refine ⟨w504942, ?_, fun w w911673 w351557 ha hb w085651 => ?_⟩
    · have hw := (hh K w752815 w892533 _ _ w504942 w703701).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change W ≤ w557612 a' b' (Q (idx k)).1
      rw [w662433]
      exact w845381 k
    · exact w433423 K (hs _ (hPs (idx k))).1.2 (a' := w752815) (b' := w892533) (c' := w067778)
        (x' := (pt k).1) rfl rfl rfl rfl w w911673 w351557 ha hb w085651

theorem w030977 : w415966 := by
  intro w580392 w621114 sum G G' hGG' facts fibre F _ _ a b c H hc w702812 hΔ
  set L := w739338 G (finrank ℚ F) H with hL
  have hsub : w967160 a b c ⊆ {p ∈ w967160 a b c | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have w137697 : {p ∈ w967160 a b c | p.1 * p.2 ≠ 0}.encard ≤ (finrank ℚ F * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, w082701, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : htf.toFinset.card ≤ finrank ℚ F * (L + 1) := w996011 w580392 w621114 sum hGG'.1 facts fibre a b c H hc w702812 hΔ htf.toFinset
      (fun p hp => w082701 ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (w967160 a b c).encard
      ≤ ({p ∈ w967160 a b c | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (finrank ℚ F * (L + 1) : ℕ) + 5 := add_le_add w137697 (w509682 a b)
    _ = ((finrank ℚ F * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (G' (finrank ℚ F + H) : ℕ∞) := Nat.cast_le.mpr (w685469 hGG' _ H)

end w387988.Integral
