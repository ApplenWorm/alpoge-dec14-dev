module

public import P.M25166
public import P.M24624

@[expose] public section

namespace w387988

private theorem w229872 {H X : Type*} [Group H] [MulAction H X] (x : X) :
    Nat.card (MulAction.orbit H x) * Nat.card (MulAction.stabilizer H x) = Nat.card H := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H x)

private theorem w905410 {H X : Type*} [Group H] [MulAction H X]
    (ω : MulAction.orbitRel.Quotient H X) : Nat.card ω.orbit ∣ Nat.card H := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  rw [MulAction.orbitRel.Quotient.orbit_mk]
  exact Dvd.intro _ (w229872 x)

private theorem w515443 {H X : Type*} [Group H] [MulAction H X] {x : X}
    (hx : Nat.card (MulAction.orbit H x) = 1) (h : H) : h • x = x := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one] at hx
  obtain ⟨z, hz⟩ := hx
  have h1 : h • x ∈ MulAction.orbit H x := MulAction.mem_orbit x h
  have h2 : x ∈ MulAction.orbit H x := MulAction.mem_orbit_self x
  rw [hz, Set.mem_singleton_iff] at h1 h2
  exact h1.trans h2.symm

private theorem w211149 {H X : Type*} [Group H] [MulAction H X] {a b : X} (hab : a ≠ b)
    (hO : MulAction.orbit H a = {a, b}) (h : H) :
    h • a = a ∧ h • b = b ∨ h • a = b ∧ h • b = a := by
  have ha : h • a ∈ MulAction.orbit H a := MulAction.mem_orbit a h
  have hb : h • b ∈ MulAction.orbit H a :=
    MulAction.mem_orbit_of_mem_orbit h (by rw [hO]; exact Or.inr rfl)
  have w713276 : h • a ≠ h • b := fun e => hab (smul_left_cancel h e)
  rw [hO] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) w713276
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) w713276

private theorem w252102 {H : Type*} [Group H] [Finite H] {K : Subgroup H}
    (hK : 1 < Nat.card K) : ∃ h ∈ K, h ≠ 1 := by
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hK
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  exact ⟨k, k.2, fun e => hk (Subtype.ext e)⟩

theorem w146015 {H X : Type*} [Group H] [Finite H] [MulAction H X]
    [Finite X] (h2 : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2) :
    Nat.card H = 1 ∨
    (∃ x y : X, x ≠ y ∧ (∀ h : H, h • x = x ∧ h • y = y ∨ h • x = y ∧ h • y = x) ∧
      ∃ h : H, h ≠ 1 ∧ h • x = x ∧ h • y = y) ∨
    (Nat.card H ∈ ({12, 24, 60} : Finset ℕ) ∧ ∀ h : H, ∃ e ∈ Finset.Icc 1 5, h ^ e = 1) := by
  classical
  have hn : 0 < Nat.card H := Nat.card_pos
  have : Finite (MulAction.orbitRel.Quotient H X) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  let f : MulAction.orbitRel.Quotient H X → ℕ := fun ω => Nat.card ω.orbit
  have hf : ∀ x : X, f (Quotient.mk'' x) = Nat.card (MulAction.orbit H x) := fun x => by
    simp only [f, MulAction.orbitRel.Quotient.orbit_mk]
  let T := Finset.univ.filter (fun ω => f ω < Nat.card H)
  have hs : ∀ d ∈ T.val.map f, d ∣ Nat.card H ∧ d < Nat.card H := by
    intro d hd
    obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hd
    exact ⟨w905410 ω, (Finset.mem_filter.mp hω).2⟩
  have hsum : ((T.val.map f).map (Nat.card H - ·)).sum = 2 * (Nat.card H - 1) := by
    rw [← w875552 h2, finsum_eq_sum_of_fintype, Multiset.map_map]
    change ∑ ω ∈ T, (Nat.card H - f ω) = _
    exact Finset.sum_filter_of_ne (fun ω _ h => by omega)
  rcases w204604 hn hs hsum with h1 | w206190 | h2s | ⟨hmem, h5⟩
  · exact Or.inl h1
  · by_cases hn1 : Nat.card H = 1
    · exact Or.inl hn1
    have hT : T.card = 2 := by simpa using congrArg Multiset.card w206190
    obtain ⟨a, b, hab, w375616⟩ := Finset.card_eq_two.mp hT
    have w313712 : ∀ ω ∈ T, f ω = 1 := fun ω hω => by
      have hm : f ω ∈ T.val.map f := Multiset.mem_map_of_mem f hω
      rw [w206190] at hm
      simpa using hm
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk''_surjective b
    have fx := w515443 (H := H)
      ((hf x).symm.trans (w313712 _ (by rw [w375616]; simp)))
    have w971534 := w515443 (H := H)
      ((hf y).symm.trans (w313712 _ (by rw [w375616]; simp)))
    have hxy : x ≠ y := fun e => hab (e ▸ rfl)
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    exact Or.inr (Or.inl ⟨x, y, hxy, fun g => Or.inl ⟨fx g, w971534 g⟩, h, hh, fx h, w971534 h⟩)
  · obtain ⟨ω, hω, w137392⟩ := Multiset.mem_map.mp h2s
    have hlt := (Finset.mem_filter.mp hω).2
    obtain ⟨x0, rfl⟩ := Quotient.mk''_surjective ω
    rw [hf] at w137392 hlt
    obtain ⟨a, b, hab, hO⟩ := Set.ncard_eq_two.mp ((Nat.card_coe_set_eq _).symm.trans w137392)
    have ha : a ∈ MulAction.orbit H x0 := by rw [hO]; exact Or.inl rfl
    have w665911 : MulAction.orbit H a = {a, b} := (MulAction.orbit_eq_iff.mpr ha).trans hO
    have hcard := w229872 (H := H) a
    rw [MulAction.orbit_eq_iff.mpr ha, w137392] at hcard
    obtain ⟨h, hst, hh⟩ := w252102 (K := MulAction.stabilizer H a)
      (by omega)
    have w741467 : h • a = a := hst
    have hfb : h • b = b := by
      rcases w211149 hab w665911 h with w596599 | w596599
      · exact w596599.2
      · exact absurd (w741467.symm.trans w596599.1) hab
    exact Or.inr (Or.inl ⟨a, b, hab, w211149 hab w665911, h, hh, w741467, hfb⟩)
  · refine Or.inr (Or.inr ⟨hmem, fun h => ?_⟩)
    by_cases hh : h = 1
    · exact ⟨1, by simp, by simp [hh]⟩
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := {x : X | h • x = x})
      (by rw [h2 h hh]; norm_num)
    have hst : h ∈ MulAction.stabilizer H x := hx
    have hcard := w229872 (H := H) x
    have w216564 : 1 < Nat.card (MulAction.stabilizer H x) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨⟨h, hst⟩, 1, fun e => hh (congrArg Subtype.val e)⟩⟩
    have w734129 : 0 < Nat.card (MulAction.orbit H x) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨x, MulAction.mem_orbit_self x⟩⟩, inferInstance⟩
    have hlt : Nat.card (MulAction.orbit H x) < Nat.card H := by nlinarith
    have w920028 : Nat.card (MulAction.orbit H x) ∈ T.val.map f := by
      rw [← hf]
      exact Multiset.mem_map_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf]⟩)
    have hle := h5 _ w920028
    have w701822 : Nat.card (MulAction.stabilizer H x) ≤ 5 := by nlinarith
    refine ⟨Nat.card (MulAction.stabilizer H x), Finset.mem_Icc.mpr ⟨by omega, w701822⟩, ?_⟩
    have w462571 := pow_card_eq_one' (G := MulAction.stabilizer H x) (x := ⟨h, hst⟩)
    exact congrArg Subtype.val w462571

end w387988
