import P.M16388
import P.M26559
import P.M12349
import P.M10293
import P.M38327

noncomputable section

namespace w439130.w893729.w122520

open w285463 Polynomial IntermediateField NumberField w848704 v287062
open v287062.w380462 (w045111 w217001 w128266 v254817 w147174)

theorem done (g : w303889.w486896) (w287158 : w902588.w984841.w387482) (hb : w625153) (hj : v861911.w062785)
    (hr : v861911.v589840) (hc : v861911.w199437) (hs : v861911.v603435) : w307667 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    w909324 hb (A.map w045111.subtype) w551156.squarefree (by rw [w465936.natDegree_map, w796762])
  have w073250 : IsCoprime A.reverse A.reverse.derivative := w722952 ▸ w824919
  have w355283 : IsUnit (A.coeff 8) := w868551 ▸ isUnit_one
  have sq := w147174 _ 8 w355283 w551156.squarefree
  have a1 : A.coeff 0 ∈ IsLocalRing.maximalIdeal w045111 ^ 2 := by
    rw [w386520, show (25 : w045111) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow w128266 2
  have a0 : A.coeff 0 ≠ 0 := fun h => by
    have := congrArg w045111.subtype (w386520 ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  obtain ⟨C, ⟨e⟩, hT⟩ := v847804 hb (w663272 hr hc hs) hc two_pos hK hd.1
    (w446475 hj w522247 ℚ K w045111 x y A w217001 hd sq ⟨8, w355283⟩ w595605)
    (w446475 hj w522247 ℚ K w045111 x⁻¹ (y / x ^ 4) A.reverse w217001
      (w038333 (f := w045111.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree w073250)
      ⟨0, by rw [w722952, w995974]; exact isUnit_one⟩ (w617834 _ w073250)) w073250
    (w061679 hj w522247 w217001 hd sq w595605 w598701 a0 a1 w763953) fun k _ _ =>
      Set.encard_le_one_iff.mpr fun c d h h' => (v852754 k c h.1 h.2).trans (v852754 k d h'.1 h'.2).symm
  obtain ⟨l, w924829, hl⟩ := w839332.w803773 g.place
  replace w924829 : l 25 < 1 := by
    rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow]
    exact pow_lt_one₀ (apply_nonneg l 5) w924829 two_ne_zero
  have h3 := w897117 hb C K e hK _ hli hreg
  have h0 : ¬w459834 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := w303889.w593938 g.w593544 ℚ C
    obtain ⟨K', _, _, _, _, j, P, w265582, gen, -, -, rat⟩ :=
      w303889.w021488 g.w593544 g.w897379 g.w196243 g.w647993 g.w790223 g.w719260 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 25 * ι x ^ 6 - ι x ^ 2 + 25 := by
      rw [← map_pow, hd.2.2.1, w440640]
      simp [map_ofNat]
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
    obtain ⟨D, hD⟩ := g.w482450.w348956 w687479 K' (ι x) fun c hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 25 * c ^ 6 - c ^ 2 + 25) two_pos
      have h1 : ι y ^ 2 = algebraMap w687479 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp [map_ofNat]
      obtain ⟨w, hw, -⟩ := w902588.w030724.w059386 (k := w687479) (F := K')
      have h2 : adjoin w687479 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ c
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have w949345 : P.v542217 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact w121659 g.w482450 w287158 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 w949345 w924829
      (w303889.w916066 g.w482450 g.w593544 g.w897379 g.w961102 g.w866907 ℚ K' C j w265582 n P _ l 0 (by omega) rat w949345 h)
  exact ⟨C, l.maximalIdeal, h3, hl ▸ hT, h0, fun h => h0 (g.w629437 ℚ C _ (hl ▸ v254817) h)⟩

end w439130.w893729.w122520
