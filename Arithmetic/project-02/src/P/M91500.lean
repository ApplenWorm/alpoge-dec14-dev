import P.M31327

namespace w439130.v240138
open w563048.V IsLocalRing w150982 w814978

theorem w607391 (h : w681656) : w666384 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, w516402, w145733, w382967, el⟩ := w759696 hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [v782116.v807956, w382967, el]
  obtain ⟨fin, ne, -, top, cl, -⟩ := h.closure K L W hW φ w516402
  have w305471 := (h.w868155 K L W hW φ w516402 U hU).2.2.2.2.2.2.1 w145733
  obtain ⟨a, ha, va⟩ := w409602 hU hφ w145733
  have mem : φ - algebraMap K L a ∈ v807956 W φ U := sub_mem (w236589 hφ w433468) (w428249 ha)
  have a0 : φ - algebraMap K L a ≠ 0 := fun e => w516402 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have w042049 : ∀ V ∈ w037300 W φ, v807956 W φ U ≤ V.V.toSubring → ∃ P, v807956 W φ (v782116.ring ⟨V, P⟩) = v807956 W φ U := by
    intro V w575652 le
    obtain ⟨_, -⟩ := hV V
    let ρ : v807956 W φ U →+* V.v760515 := (residue V.V).comp ((v807956 W φ U).subtype.codRestrict V.V fun y => le y.2)
    have hρ : ∀ y, ρ y = V.v040221 y := fun y => (V.w201312 (le y.2)).symm
    let I : Ideal (v807956 W φ U) := (maximalIdeal U).comap ((v807956 W φ U).subtype.codRestrict U fun y => w033326 hU y.2)
    have hI : ∀ y, y ∈ I ↔ U.valuation y < 1 := fun y => U.valuation_lt_one_iff _
    obtain ⟨O, hO⟩ := w491206 ρ I fun y hy e => by
      obtain ⟨n, i⟩ := w960851 y.2 ((hI y).1 hy)
      refine V.w341591.2 (v511997 n (le (sub_mem (one_mem _) y.2)) (le i)) ?_
      rw [V.w286203 V.V.one_mem (le y.2), V.w668737, ← hρ, e, sub_self]
    obtain ⟨P, hP⟩ := w336342 (k := ResidueField W) O (fun e => by
      have := (w504071 _).1 ((hO ⟨_, mem⟩).2 ((hI _).2 va))
      rw [hρ, V.w149667 (le mem), e] at this
      exact this.elim (w575652.2 a).not_gt fun c => c (ValuationSubring.mem_top _)) fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      rw [← V.w369072]
      exact hρ ⟨_, w428249 c.2⟩ ▸ (hO _).1
    obtain ⟨w085426, hr⟩ := hb ⟨V, P⟩
    refine ⟨P, ((w830456 hU w085426).2 fun x hx => ⟨(hr x).2.1.2 ⟨le hx, (hP _).1 (hρ ⟨x, hx⟩ ▸ (hO _).1)⟩,
      fun l => (hr x).2.2.2 ⟨le hx, ?_⟩⟩).symm⟩
    have := (hO ⟨x, hx⟩).2 ((hI _).2 l)
    rw [hρ, show O = P.1.valuationSubring from ValuationSubring.ext _ _ hP] at this
    exact P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 this
  have w182631 : ∀ Q : v921748 K L, (∀ x ∈ v807956 W φ U, Q.1 x ≤ 1) → v807956 W φ (w404988 W Q) = v807956 W φ U := by
    intro Q le
    obtain ⟨w085426, hr⟩ := hQ Q
    have lt : ∀ x ∈ v807956 W φ U, U.valuation x < 1 → (w404988 W Q).valuation x < 1 := fun x hx l => by
      refine (hr x).2.2.2 ⟨le x hx, (w504071 _).2 (or_iff_not_imp_left.2 fun c0 ci => ?_)⟩
      obtain ⟨n, i⟩ := w960851 (mul_mem (w428249 ci) hx) (by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 ((hU _).2 ci))).trans_lt l)
      have := le _ i
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n)), show 1 - algebraMap K L (Q.ev x)⁻¹ * x =
        algebraMap K L (-(Q.ev x)⁻¹) * (x - algebraMap K L (Q.ev x)) by
          rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ c0, map_neg, map_neg, map_one]; ring,
        map_mul, Q.2.2 _ (by simpa using c0), one_mul] at this
      exact this.not_gt (Q.w350113 (le x hx))
    refine ((w830456 hU w085426).2 fun x hx => ⟨?_, lt x hx⟩).symm
    obtain ⟨c, hc, l⟩ := w305471 x hx
    simpa using (w404988 W Q).add_mem _ _ (((w404988 W Q).valuation_le_one_iff _).1
      (lt _ (sub_mem hx (w428249 hc)) l).le) ((w085426 c).2 hc)
  have hB : ∀ V ∈ w037300 W φ, w163803 W.toSubring φ ≤ V.V.toSubring := fun V w575652 => w528226 V.above w575652.1
  refine ⟨?_, ?_, w042049, w182631⟩
  · by_contra! c
    choose! t w014643 ht using fun V (w575652 : V ∈ w037300 W φ) => w876982 hφ (hB V w575652)
      fun le => (w042049 V w575652 le).elim fun P => c ⟨V, P⟩ w575652
    have w763186 : ∏ V ∈ fin.toFinset, t V ∈ den W U φ := prod_mem fun V w575652 => w014643 V (fin.mem_toFinset.1 w575652)
    obtain ⟨e, e0, ⟨V, w575652, ev⟩, he⟩ := v563462 fin ne (x := ∏ V ∈ fin.toFinset, t V)
      (fun z => by simpa [z] using w763186.2) fun V => (hV V).2.1 _
    have := w528226 hU hφ ((cl _).2 ⟨by
      rw [div_eq_mul_inv, ← map_inv₀]; exact mul_mem (w116410 le_top w763186.1) (w264471 trivial), he⟩)
    refine ((w347846 U (by simpa using e0)).1 this).not_gt ?_
    classical
    rw [w763186.2, w314917 hU, ← w314917 V.above, ← ev, ← Finset.prod_erase_mul _ t (fin.mem_toFinset.2 w575652), map_mul]
    refine (mul_le_of_le_one_left' ((V.V.valuation_le_one_iff _).2 ?_)).trans_lt (ht V w575652)
    exact prod_mem fun V' m' => hB V w575652 (w014643 V' (fin.mem_toFinset.1 (Finset.mem_of_mem_erase m'))).1
  · by_contra! c
    obtain ⟨s, w763186, hs⟩ := clear (W := W) (x := (φ - algebraMap K L a)⁻¹) hφ top fun Q le => (c Q (w182631 Q le)).elim
    rw [← div_eq_mul_inv] at hs
    have := w528226 hU hφ ((cl _).2 ⟨hs, fun V w575652 => (w347846 _ a0).2
      (((V.V.valuation_le_one_iff _).2 (hB V w575652 w763186.1)).trans (w575652.2 a))⟩)
    exact ((w347846 U a0).1 this).not_gt (w763186.2 ▸ va)

end w439130.v240138
