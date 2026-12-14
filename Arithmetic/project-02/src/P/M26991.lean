import P.M47736
import P.M49083

noncomputable section

namespace w439130.w893729.w135607

open w285463 Polynomial IntermediateField NumberField w848704 v287062 w109552 IsLocalRing
open v287062.w380462 (w045111 w217001 w905492 w128266 w147174)

theorem w963779 (g : w303889.w486896) (w287158 : w902588.w984841.w387482) (hb : w625153) (hj : v861911.w062785)
    (hr : v861911.v589840) (hc : v861911.w199437) (hs : v861911.v603435) : w857386 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨w450000, w456038, w670006, w085402⟩ := w891457 (c : w045111)
  have a1 : (c : w045111) ∈ maximalIdeal w045111 ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow w128266 m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : w045111) ^ 3) ^ 2) := .mul (by simpa using w905492 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : w045111.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : w045111)).map w045111.subtype) := by
    rw [w440640]
    exact (v750069 (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map w045111.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := w909324 hb _ sep (by rw [w440640, w796762])
  have : CharZero K := algebraRat.charZero K
  have w253539 : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have w073250 := w824919 u
  have w355283 : IsUnit ((A (c : w045111)).coeff 8) := w670006 ▸ isUnit_one
  have sq := w147174 _ 8 w355283 sep
  rw [w038333 (f := w045111.subtype) Subtype.val_injective, w722952] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := w135607.v847804 hb (w663272 hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero w253539)
    (w446475 hj w522247 ℚ K w045111 x y _ w217001 hd sq ⟨8, w355283⟩ (w595605 u))
    (w446475 hj w522247 ℚ K w045111 x⁻¹ (y / x ^ 4) _ w217001 hdr (Separable.squarefree w073250)
      ⟨0, w085402 ▸ isUnit_one⟩ (w617834 _ w073250)) w073250
    (w135607.w061679 (n := m) hj w522247 w217001 hd sq (w595605 u)
      (.inr ⟨w598701 u, fun h => q0 (by rw [← w450000, h, map_zero]), by rwa [w450000], w456038⟩))
    (w135607.w061679 hj w522247 w217001 hdr (Separable.squarefree w073250) (w617834 _ w073250) (.inl rfl))
    (by rwa [w450000]) w456038 fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (v852754 u k a h.1 h.2).trans (v852754 u k d h'.1 h'.2).symm
  obtain ⟨l, w924829, hl⟩ := w839332.w803773 g.place
  have h3 := w897117 hb C K e hK _ hli hreg
  have h0 : ¬w459834 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := w303889.w593938 g.w593544 ℚ C
    obtain ⟨K', _, _, _, _, j, P, w265582, gen, -, -, rat⟩ :=
      w303889.w021488 g.w593544 g.w897379 g.w196243 g.w647993 g.w790223 g.w719260 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, w440640, map_natCast]
      simp [A]
    have top : adjoin w687479 {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (w265582.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin w687479 {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin w687479 {ι _, ι y} (by simp)
        · exact subset_adjoin w687479 {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.w482450.w348956 w687479 K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap w687479 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := w902588.w030724.w059386 (k := w687479) (F := K')
      have h2 : adjoin w687479 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have w949345 : P.v542217 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact w121659 g.w482450 w287158 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr w253539) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 w949345 w924829
      (w303889.w916066 g.w482450 g.w593544 g.w897379 g.w961102 g.w866907 ℚ K' C j w265582 n P _ l 0 (by omega) rat w949345 h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT m0, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

end w439130.w893729.w135607
