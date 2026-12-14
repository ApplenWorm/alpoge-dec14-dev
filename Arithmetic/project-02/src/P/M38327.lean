import P.M68982
import P.M03287
import P.M87030
import P.M11301

noncomputable section

namespace w439130.w893729.w839332

open w285463 Polynomial IntermediateField NumberField w848704 v287062 v287062.w380462

theorem w803773 (pl : v010040.w110534) :
    ∃ l : FinitePlace ℚ, l 5 < 1 ∧ w045111 = (l.maximalIdeal.valuation ℚ).valuationSubring := by
  obtain ⟨l, hl⟩ : ∃ l : FinitePlace ℚ, l ((5 : ℕ) : ℚ) ≠ 1 := by
    by_contra! h
    have := ((pl.plain ℚ).2.2.2.2 5 (by norm_num)).2
    simp only [h, Real.log_one, finsum_zero, Module.finrank_self, Nat.cast_one, one_mul] at this
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < (5 : ℕ))]
  have h1 : l ((5 : ℕ) : ℚ) < 1 := hl.lt_of_le (IsNonarchimedean.apply_natCast_le_one (f := fun x => l x) (by simp)
    (map_one l) fun a b => FinitePlace.add_le l a b)
  refine ⟨l, h1, ?_⟩
  rw [← l.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), FinitePlace.norm_lt_one_iff_mem,
    ← l.maximalIdeal.valuation_lt_one_iff_mem (K := ℚ)] at h1
  generalize l.maximalIdeal.valuation ℚ = w at h1
  replace h1 : w 5 < 1 := h1
  have int (n : ℤ) : w n ≤ 1 := intCast_mem w.valuationSubring n
  refine ValuationSubring.eq_of_le_of_ne_top _ (fun q hq => ?_) fun h => ?_
  · obtain ⟨⟨a, s, hs⟩, e⟩ := IsLocalization.surj w269817.asIdeal.primeCompl (⟨q, hq⟩ : w045111)
    replace e : q * s = a := by simpa using congrArg w045111.subtype e
    obtain ⟨c, d, h⟩ : IsCoprime 5 s := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).irreducible.coprime_iff_not_dvd.mpr
      (by simpa [Ideal.primeCompl, w853126, Ideal.mem_span_singleton] using hs)
    have h2 : w (1 - c * 5) = 1 :=
      w.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (int c)).trans_lt h1)
    have h3 : q * (1 - c * 5) = (d * a : ℤ) := by
      have : (c * 5 + d * s : ℚ) = 1 := by exact_mod_cast h
      push_cast
      linear_combination d * e - q * this
    have h4 := int (d * a)
    rwa [← h3, map_mul, h2, mul_one] at h4
  · have : w 5⁻¹ ≤ 1 := (h.ge (ValuationSubring.mem_top _) : (5⁻¹ : ℚ) ∈ w.valuationSubring)
    rw [map_inv₀, inv_le_one_iff₀] at this
    exact h1.not_ge (this.resolve_left (by simp))

theorem done (g : w303889.w486896) (w287158 : w902588.w984841.w387482) (hb : w625153) (hj : v861911.w062785)
    (hr : v861911.v589840) (hc : v861911.w199437) (hs : v861911.v603435) : w695902 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    w909324 hb (A.map w045111.subtype) w551156.squarefree (by rw [w465936.natDegree_map, w796762])
  have w073250 : IsCoprime A.reverse A.reverse.derivative := w722952 ▸ w824919
  have w355283 : IsUnit (A.coeff 8) := w868551 ▸ isUnit_one
  obtain ⟨C, 𝒳, w283097, t, i, ⟨e⟩, hiff⟩ := w549434 hb (w663272 hr hc hs) (w680973 hc) ℚ K w045111 x A A.reverse hK hd.1
    (w446475 hj w522247 ℚ K w045111 x y A w217001 hd (w147174 _ 8 w355283 w551156.squarefree)
      ⟨8, w355283⟩ w595605)
    (w446475 hj w522247 ℚ K w045111 x⁻¹ (y / x ^ 4) A.reverse w217001
      (w038333 (f := w045111.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree w073250)
      ⟨0, by rw [w722952, w995974]; exact isUnit_one⟩ (w617834 _ w073250)) w073250
  obtain ⟨l, w924829, hl⟩ := w803773 g.place
  have h3 := w897117 hb C K e hK _ hli hreg
  have h0 : ¬w459834 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := w303889.w593938 g.w593544 ℚ C
    obtain ⟨K', _, _, _, _, j, P, w265582, gen, -, -, rat⟩ :=
      w303889.w021488 g.w593544 g.w897379 g.w196243 g.w647993 g.w790223 g.w719260 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 5 * ι x ^ 6 - ι x ^ 2 + 5 := by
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
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 5 * c ^ 6 - c ^ 2 + 5) two_pos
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
  refine ⟨C, l.maximalIdeal, h3, hl ▸ ⟨𝒳, w283097, t, i, (hiff 1).mpr fun k _ _ => ?_⟩, h0,
    fun h => h0 (g.w629437 ℚ C _ (hl ▸ v254817) h)⟩
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro c d ⟨c1, c2⟩ ⟨d1, d2⟩
  rw [v852754 k c c1 c2, v852754 k d d1 d2]

end w439130.w893729.w839332
