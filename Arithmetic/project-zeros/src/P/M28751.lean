import Mathlib
import P.M33870
import P.M20871
import P.M51919

namespace v648205.w538264.w107924.w568910

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w390380 {G : Type*} [CommGroup G] {n : ℕ} (hn : 0 < n)
    (g : G →* Multiplicative ℤ) (V C : Subgroup G) (hV : g.ker ≤ V) (w634210 : C ≤ V)
    (hfin : ((powMonoidHom n : V →* V).range ⊔ C.subgroupOf V).index ≠ 0) :
    ((powMonoidHom n : G →* G).range ⊔ C).index ≠ 0 ∧
      ((powMonoidHom n : G →* G).range ⊔ C).index ≤
        n * ((powMonoidHom n : V →* V).range ⊔ C.subgroupOf V).index := by
  classical
  set P : Subgroup G := (powMonoidHom n : G →* G).range with hP
  set L : Subgroup G := P ⊔ V with hL
  set K : Subgroup G := P ⊔ C with hK
  obtain ⟨⟨r, hr⟩, hgen⟩ := IsCyclic.exists_generator (α := g.range)
  obtain ⟨y, hy⟩ := hr
  have hcover : ∀ x : G, ∃ k : ℤ, x * (y ^ k)⁻¹ ∈ V := by
    intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨g x, x, rfl⟩)
    refine ⟨k, hV ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hy]
    have hk' : r ^ k = g x := congrArg Subtype.val hk
    rw [hk', mul_inv_cancel]
  have hsurj : Function.Surjective
      (fun i : Fin n => (QuotientGroup.mk (y ^ (i : ℕ)) : G ⧸ L)) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
    obtain ⟨k, hk⟩ := hcover x
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hj0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn'.ne'
    have hjn : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn'
    refine ⟨⟨(k % (n : ℤ)).toNat, by omega⟩, ?_⟩
    simp only
    have w573381 : (QuotientGroup.mk (x * (y ^ k)⁻¹) : G ⧸ L) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right hk)
    have w462571 : (QuotientGroup.mk ((y ^ (k / (n : ℤ))) ^ n) : G ⧸ L) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_sup_left ⟨y ^ (k / (n : ℤ)), rfl⟩)
    have hyk : y ^ k = (y ^ (k / (n : ℤ))) ^ n * y ^ ((k % (n : ℤ)).toNat) := by
      rw [← zpow_natCast (y ^ (k / (n : ℤ))), ← zpow_mul, ← zpow_natCast y,
        Int.toNat_of_nonneg hj0, ← zpow_add]
      congr 1
      linarith [Int.mul_ediv_add_emod k (n : ℤ)]
    have hx : x = (x * (y ^ k)⁻¹) * y ^ k := by rw [inv_mul_cancel_right]
    rw [hx, QuotientGroup.mk_mul, w573381, one_mul, hyk, QuotientGroup.mk_mul, w462571, one_mul]
  have w950324 : Finite (G ⧸ L) := Finite.of_surjective _ hsurj
  have w452776 : L.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have w642148 : L.index ≤ n := by
    have := Nat.card_le_card_of_surjective _ hsurj
    simpa [Subgroup.index] using this
  have hKL : K ≤ L := sup_le_sup_left w634210 P
  have w550632 : V ⊔ K = L := by
    apply le_antisymm
    · exact sup_le le_sup_right hKL
    · exact sup_le (le_trans le_sup_left le_sup_right) le_sup_left
  have hrel : K.relIndex L = K.relIndex V := by
    rw [← w550632]
    exact Subgroup.relIndex_sup_right V K
  have hsub : (powMonoidHom n : V →* V).range ⊔ C.subgroupOf V ≤ K.subgroupOf V := by
    apply sup_le
    · rintro ⟨v, w573381⟩ ⟨w, hw⟩
      rw [Subgroup.mem_subgroupOf]
      apply Subgroup.mem_sup_left
      refine ⟨(w : G), ?_⟩
      rw [← hw]
      simp
    · intro v w573381
      rw [Subgroup.mem_subgroupOf] at w573381 ⊢
      exact Subgroup.mem_sup_right w573381
  have hdvd : (K.subgroupOf V).index ∣ ((powMonoidHom n : V →* V).range ⊔ C.subgroupOf V).index :=
    Subgroup.index_dvd_of_le hsub
  have w808474 : K.relIndex V ≠ 0 := by
    intro h0
    change (K.subgroupOf V).index = 0 at h0
    rw [h0, zero_dvd_iff] at hdvd
    exact hfin hdvd
  have w450059 : K.relIndex V ≤ ((powMonoidHom n : V →* V).range ⊔ C.subgroupOf V).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hfin) hdvd
  have hmul := Subgroup.relIndex_mul_index hKL
  rw [hrel] at hmul
  refine ⟨?_, ?_⟩
  · rw [← hmul]
    exact mul_ne_zero w808474 w452776
  · rw [← hmul, mul_comm]
    exact Nat.mul_le_mul w642148 w450059

end

end v648205.w538264.w107924.w568910
