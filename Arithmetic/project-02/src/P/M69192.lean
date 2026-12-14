import P.M21966

noncomputable section
namespace w439130.v240138.w926867
open w563048.V Polynomial Module IntermediateField IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]

theorem w986906 {X : Type} (D : X →₀ ℤ) (x : X) : D⁺ x = max (D x) 0 := by
  rw [posPart_def, Finsupp.sup_apply]; rfl

theorem w216044 {X : Type} (D : X →₀ ℤ) (x : X) : D⁻ x = max (-D x) 0 := by
  rw [negPart_def, Finsupp.sup_apply]; rfl

theorem w548009 (h : w044286) {t : L} (ht : Transcendental K t) (S : Finset (v921748 K L)) (a : v921748 K L → K) :
    ∃ y : L, ∀ P : v921748 K L, P.1 t ≤ 1 → P.1 y ≤ 1 ∧ (P ∈ S → P.1 (y - algebraMap K L (a P)) < 1) := by
  classical
  have := w275895 ht
  have hj := (h.w515110 K L).2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * w236986 K L + S.card := ⟨_, rfl⟩
  have hd : (1 : ℤ) ≤ (w269440 K t)⁻.degree := by
    rw [w674317 ht]
    exact_mod_cast Module.finrank_pos
  have hS : ∀ P, (∑ R ∈ S, v749107 R : w385141 K L) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  obtain ⟨x, hx, hx'⟩ := hj (n • (w269440 K t)⁻) (n • (w269440 K t)⁻ - ∑ R ∈ S, v749107 R)
    (sub_le_self _ (Finsupp.le_def.2 fun P => by rw [hS]; split_ifs <;> simp))
    (by
      simp only [map_sub, map_nsmul, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (n : ℤ) = 2 * w236986 K L + S.card := by exact_mod_cast hn
      nlinarith [Int.natCast_nonneg n])
    (fun P => algebraMap K L (a P)) (fun P => (w425345 P _).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, Finsupp.smul_apply, w216044]
      exact nsmul_nonneg (le_max_right _ _) n))
  refine ⟨x, fun P hP => ?_⟩
  have h0 : (n • (w269440 K t)⁻) P = 0 := by
    rw [Finsupp.smul_apply, w216044, w042603, max_eq_right (neg_nonpos.2 ((P.w866371 t).2 hP)), smul_zero]
  refine ⟨by simpa [h0] using w459524.1 hx P, fun w572634 => ?_⟩
  have h1 : P.1 (algebraMap K L (a P) - x) ≤ WithZero.exp ((n • (w269440 K t)⁻ - ∑ R ∈ S, v749107 R : w385141 K L) P) := hx' P
  rw [Finsupp.sub_apply, h0, hS, ite_eq_left w572634, Valuation.map_sub_swap] at h1
  refine h1.trans_lt ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

omit [CharZero K] in
theorem w279604 {t : L} (ht : Transcendental K t) (h1 : ∀ P : v921748 K L, |P.v121985 t| ≤ 1) :
    (w269440 K t)⁺.support.card = finrank K⟮t⟯ L ∧ ∀ P, P ∈ (w269440 K t)⁺.support ↔ P.1 t < 1 := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have hm : ∀ P, P ∈ (w269440 K t)⁺.support ↔ 0 < P.v121985 t := fun P => by
    rw [Finsupp.mem_support_iff, w986906, w042603]
    omega
  refine ⟨?_, fun P => (hm P).trans (P.v456744 t0)⟩
  have e := w978816 ht
  rw [Finsupp.degree_apply, Finset.sum_congr rfl (g := fun _ => 1) fun P hP => by
    have := (hm P).1 hP
    have := (abs_le.1 (h1 P)).2
    rw [w986906, w042603]
    omega] at e
  simpa using e

theorem w055694 (h : w044286) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → v921748 K L} (ν : w984841 W g Q) (hν : ν.w021741) :
    ∃ z ∈ w163803 W.toSubring g, ∃ S : Finset (ResidueField W), S.card = finrank K⟮g⟯ L ∧ ∀ s ∈ S,
      ∃ (U : ValuationSubring L) (a : W), w652623 W U ∧ U.valuation g < 1 ∧
        U.valuation (z - algebraMap K L a) < 1 ∧ residue W a = s := by
  classical
  have hg := ν.tr
  have hc := h.closure K L W hW g hg
  have hb := h.basic K L W hW
  have hfin := hc.1
  have w377287 := hc.2.2.2.2.1
  have := hb.1
  have := hb.2.1
  have w632953 := hb.2.2.1
  have w917417 := hb.2.2.2.1
  have hfr := (h.frame K L W hW g hg).1
  have hon := (h.w069986 K L W hW g m Q ν).1
  clear hc hb
  have hFn : ∀ V : v005280 L W, w523590 (ResidueField W) V.v760515 := fun V => (w632953 V).1
  have w592256 : ∀ V ∈ w037300 W g, Transcendental (ResidueField W) (V.v040221 g) := fun V hV => ((w632953 V).2.2.1 g).1 hV
  have hz := fun V hV => w279604 (w592256 V hV) fun P => hν.2 ⟨V, P⟩ hV
  obtain ⟨Z, w512847, hZc⟩ : ∃ Z : Finset (v782116 L W), (∀ b, b ∈ Z ↔ b.1 ∈ w037300 W g ∧ b.2.1 (b.1.v040221 g) < 1) ∧
      Z.card = finrank K⟮g⟯ L := by
    refine ⟨hfin.toFinset.sigma fun V => (w269440 (ResidueField W) (V.v040221 g))⁺.support, fun b => ?_, ?_⟩
    · rw [Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact and_congr_right fun hV => (hz _ hV).2 _
    · rw [Finset.card_sigma, ← hfr, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun V hV => (hz V (hfin.mem_toFinset.1 hV)).1
  have hN : ∀ b ∈ ν.N, b.2.1 (b.1.v040221 g) = 1 := by
    intro b w369194
    obtain ⟨a, ha, ho⟩ := hν.1 b (.inl w369194)
    have w437021 : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
    have hgV : g ∈ b.1.V := (ν.on b w369194).1
    rw [b.1.w286203 hgV ((b.1.above a).2 w437021), b.1.w369072 ⟨a, w437021⟩] at ho
    have w575353 : residue W ⟨a, w437021⟩ ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff]
      exact ha.not_lt
    have n0 : b.1.v040221 g - algebraMap _ _ (residue W ⟨a, w437021⟩) ≠ 0 := fun e => by simp [e, v921748.v121985] at ho
    have hlt := (b.2.v456744 n0).1 (by omega)
    have h1 := b.2.2.2 _ w575353
    exact (Valuation.map_eq_of_sub_lt _ (hlt.trans_eq h1.symm)).trans h1
  obtain ⟨e, he⟩ : ∃ e : v782116 L W → ℕ, Set.InjOn e Z :=
    Set.countable_iff_exists_injOn.1 Z.finite_toSet.countable
  let c : v782116 L W → ResidueField W := fun b => if b ∈ Z then (e b : ResidueField W) else 0
  have hy : ∀ V : v005280 L W, ∃ y : V.v760515, V ∈ w037300 W g → ∀ P : v921748 (ResidueField W) V.v760515, P.1 (V.v040221 g) ≤ 1 →
      P.1 y ≤ 1 ∧ ((⟨V, P⟩ : v782116 L W) ∈ Z ∪ ν.N → P.1 (y - algebraMap _ _ (c ⟨V, P⟩)) < 1) := by
    intro V
    by_cases hV : V ∈ w037300 W g
    · obtain ⟨y, hy⟩ := w548009 h (w592256 V hV) ((Z ∪ ν.N).preimage (fun P => (⟨V, P⟩ : v782116 L W))
        fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) fun P => c ⟨V, P⟩
      exact ⟨y, fun _ P hP => ⟨(hy P hP).1, fun hm => (hy P hP).2 (Finset.mem_preimage.2 hm)⟩⟩
    · exact ⟨0, fun hV' => absurd hV' hV⟩
  choose y hy using hy
  have w328037 : ∀ b ∈ ν.N, b.2.ev (y b.1) = 0 := by
    intro b w369194
    have h1 := (hy b.1 (ν.on b w369194) b.2 (hN b w369194).le).2 (Finset.mem_union_right _ w369194)
    have h2 : c b = 0 := ite_eq_right fun hm => ((w512847 b).1 hm).2.ne (hN b w369194)
    exact (b.2.w362701 h1).trans h2
  obtain ⟨z, w100591, hzy⟩ := hon y (fun b hV hgb => (hy b.1 hV b.2 (((w917417 b).2 g).2.1.1 hgb).2).1)
    fun b w369194 b' w025991 _ _ => by rw [w328037 b w369194, w328037 b' w025991]
  refine ⟨z, w100591, Z.image c, ?_, fun s hs => ?_⟩
  · rw [← hZc]
    refine Finset.card_image_of_injOn fun b hb b' hb' hcc => he hb hb' ?_
    simp only [c, ite_eq_left (Finset.mem_coe.1 hb), ite_eq_left (Finset.mem_coe.1 hb')] at hcc
    exact_mod_cast hcc
  · obtain ⟨b, w746082, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hV, hlt⟩ := (w512847 b).1 w746082
    obtain ⟨a, ha⟩ := residue_surjective (R := W) (c b)
    have hzV : z ∈ b.1.V := ((w377287 z).1 w100591).2 _ hV
    have w611282 : algebraMap K L a ∈ b.1.V := (b.1.above a).2 a.2
    refine ⟨b.ring, a, (w917417 b).1, ((w917417 b).2 g).2.2.2 ⟨hV.1, hlt⟩,
      ((w917417 b).2 _).2.2.2 ⟨sub_mem hzV w611282, ?_⟩, ha⟩
    rw [b.1.w286203 hzV w611282, b.1.w369072, ha, hzy _ hV]
    exact (hy b.1 hV b.2 hlt.le).2 (Finset.mem_union_left _ w746082)

theorem w962091 (h : w044286) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (hg : Transcendental K f⁻¹) {z : L} (hz : z ∈ w163803 W.toSubring f⁻¹) :
    ∃ n : ℕ, f ^ n * z ∈ w163803 W.toSubring f := by
  have hc := h.closure K L W hW f hf
  have hc' := h.closure K L W hW f⁻¹ hg
  have hc3 := hc.2.2.1
  have w148024 := hc.2.2.2.1
  have w377287 := hc.2.2.2.2.1
  obtain ⟨w922698, hz2⟩ := (hc'.2.2.2.2.1 z).1 hz
  replace w922698 := (hc'.2.2.2.1 z).1 w922698
  clear hc hc'
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, by simp⟩
  have w085608 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨S, hS⟩ : ∃ S : Finset (v921748 K L), ∀ P : v921748 K L, P.1 f ≠ 1 → P ∈ S :=
    ⟨(v926655 w085608).toFinset, fun P hP =>
      (Set.Finite.mem_toFinset _).2 (show P ∈ {P : v921748 K L | P.1 f ≠ 1} from hP)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.v121985 z).toNat := ⟨_, rfl⟩
  refine ⟨n, (w377287 _).2 ⟨(w148024 _).2 fun P hP => ?_, fun V hV =>
    mul_mem (pow_mem hV.1 _) (hz2 V (hc3 ▸ hV))⟩⟩
  by_cases hP1 : P.1 f = 1
  · rw [map_mul, map_pow, hP1, one_pow, one_mul]
    exact w922698 P (by rw [map_inv₀, hP1, inv_one])
  · have h1 : 0 < P.v121985 f := (P.v456744 w085608).2 (lt_of_le_of_ne hP hP1)
    have h2 : (-P.v121985 z).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.v121985 z).toNat) (hS P hP1)
    rw [← P.w866371, P.v232594 (pow_ne_zero _ w085608) z0, ← zpow_natCast, P.w674486]
    have h3 : ((-P.v121985 z).toNat : ℤ) ≤ n := by exact_mod_cast h2
    have h4 : -P.v121985 z ≤ ((-P.v121985 z).toNat : ℤ) := Int.self_le_toNat _
    nlinarith

end w439130.v240138.w926867
