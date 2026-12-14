import P.M13217

namespace w814108

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 IntermediateField

variable {K M L : w870640} [NumberField K] [NumberField M] [NumberField L]

open w711555 in
theorem w235671 {C : Type} [AddCommGroup C] (w : v419327 K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset w340002, ∀ γ : v419327 K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : w870640) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : v419327 K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ w340002 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w340002 := IsAlgClosure.isGalois ℚ w340002
  obtain ⟨G, -, h2, h3, h4⟩ := w810889 w hf hc
  have h1 : w876925 G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (w107386 K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, w992574 h1,
      Subgroup.index_map_of_injective _ (w659837 K), w410409, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (w107386 K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (w107386 K γ)).symm.trans ?_
  rw [w992574 h1, Subgroup.mem_map_iff_mem (w659837 K)]

theorem w512005 {ζ : w340002} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : w870640) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : v419327 K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : w340002 →+* w340002).eqLocusField (RingHom.id w340002)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)}

theorem w144128 (z : w265173 X π W φ l) (le : K ≤ L) (f : ∀ γ : v419327 L, w925012 ε π φ (w217432.v163401 le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ ∀ (γ : v419327 L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : v790910.w207321 A), ¬ p ∣ N → N • P = 0 → w217432.v163401 le γ • P = P) → ∀ N, ¬ p ∣ N → w073952 Y.Φ γ N := by
  classical
  obtain ⟨c, θ, w457948, law⟩ := z.v008408
  let w : v419327 L →* AddMonoid.End (v790910.w207321 A) :=
    (DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 A)).comp (w217432.v163401 le)
  let ρ : ι → w811617 n →+ v790910.w207321 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w663529.w876982 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N w314287
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ w123946.w829584 n := z.low
  have up : ∀ a ∈ w123946.w829584 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := w480444 w ρ (w123946.w829584 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, w269440⟩ := w239205.T.w459602.v804236 (r := 2) l z.iso.ne
  have fx : ∀ γ : v419327 L, (∀ (j : ℕ) (P : v790910.w207321 A), 2 ^ j • P = 0 → w217432.v163401 le γ • P = P) →
      ∀ j, w073952 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w233640 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := w269440
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have w691979 : w294945 ε θ Φ := by
    refine w667691 w457948 ⟨fun γ N w314287 => ?_, fun N w314287 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N w314287
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : w529675 n N × ι => w357067.w409063.w371546 (ρ x.2 (w837989 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := w123946.w938414.w831976 w314287 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (w217432.v163401 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.w774495.w420516.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, w691979, w457948⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : w811617 n ⧸ w123946.w829584 n) = x • (p ^ s • a : w811617 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end w814108
