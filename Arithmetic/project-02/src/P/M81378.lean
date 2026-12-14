import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w703394

open MvPolynomial IsLocalRing

variable {L K : Type} [Field L] [Field K] [Algebra L K]

abbrev w637591 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) :
    Algebra L (ResidueField O) :=
  ((residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra

open Classical in
def v163401 (O : ValuationSubring K) (a : K) : ResidueField O :=
  if h : a ∈ O then residue O ⟨a, h⟩ else 0

variable {O : ValuationSubring K}

theorem w428354 {a : K} (h : a ∈ O) : v163401 O a = residue O ⟨a, h⟩ := by
  simp [v163401, h]

theorem w868747 {a c : K} (ha : a ∈ O) (hc : c ∈ O) : v163401 O (a + c) = v163401 O a + v163401 O c := by
  rw [w428354 ha, w428354 hc, w428354 (add_mem ha hc), ← map_add]; rfl

theorem w554894 {a c : K} (ha : a ∈ O) (hc : c ∈ O) : v163401 O (a * c) = v163401 O a * v163401 O c := by
  rw [w428354 ha, w428354 hc, w428354 (mul_mem ha hc), ← map_mul]; rfl

theorem w831533 : v163401 O 1 = 1 := by
  rw [w428354 O.one_mem, ← map_one (residue O)]; rfl

theorem w462185 {a : K} (ha : a ∈ O) : v163401 O a ≠ 0 ↔ O.valuation a = 1 := by
  rw [w428354 ha, residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]

theorem w990467 {a : K} (ha : a ∈ O) (ha' : a⁻¹ ∈ O) : v163401 O a⁻¹ = (v163401 O a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0
    have : v163401 O 0 = 0 := by rw [w428354 O.zero_mem]; exact map_zero (residue O)
    rw [inv_zero, this, inv_zero]
  have h1 : v163401 O a * v163401 O a⁻¹ = 1 := by rw [← w554894 ha ha', mul_inv_cancel₀ h0, w831533]
  exact eq_inv_of_mul_eq_one_right h1

theorem w116709 {a : K} (h : O.valuation a = 1) : a ∈ O ∧ a⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff a).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

variable [Algebra L (ResidueField O)]

theorem w843329 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = v163401 O (algebraMap L K a))
    {ι : Type} (z : ι → K) (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι L) :
    aeval z P ∈ O ∧ v163401 O (aeval z P) = aeval (fun i => v163401 O (z i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨hL a, (halg a).symm⟩
  | add P Q hP hQ =>
    simp only [map_add]; exact ⟨add_mem hP.1 hQ.1, by rw [w868747 hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hP.1 (hz i), by rw [w554894 hP.1 (hz i), hP.2]⟩

theorem w173368 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = v163401 O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O)
    (h : AlgebraicIndependent L fun i => v163401 O (z i)) : w026923 L O z := by
  intro P hP
  have hr := w843329 hL halg z hz P
  rw [← w462185 hr.1, hr.2]
  intro h0
  exact hP (algebraicIndependent_iff.1 h P h0)

theorem w754687 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = v163401 O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O) (h : w026923 L O z) :
    AlgebraicIndependent L fun i => v163401 O (z i) := by
  refine algebraicIndependent_iff.2 fun P h0 => ?_
  by_contra hP
  have hr := w843329 hL halg z hz P
  exact (w462185 hr.1).2 (h P hP) (hr.2.trans h0)


theorem w912061 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = v163401 O (algebraMap L K a))
    (X : v827334 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.w667821 b))
    (hO : (O : Set K) = X.w461946 b q) (hx : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O)
    (C : Subfield (ResidueField O)) (w686387 : ∀ a : L, algebraMap L (ResidueField O) a ∈ C)
    (w660189 : ∀ i, v163401 O (X.x i) ∈ C) {w : K} (hw : w ∈ O) : v163401 O w ∈ C := by
  have w003287 : ∀ a ∈ X.w667821 b, a ∈ O ∧ v163401 O a ∈ C := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      show X.x i / X.x b ∈ O ∧ v163401 O (X.x i / X.x b) ∈ C
      rw [div_eq_mul_inv]
      refine ⟨mul_mem (hx i).1 (hx b).2, ?_⟩
      rw [w554894 (hx i).1 (hx b).2, w990467 (hx b).1 (hx b).2]
      exact C.mul_mem (w660189 i) (C.inv_mem (w660189 b))
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact w686387 a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [w868747 ha.1 hc.1]; exact C.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [w554894 ha.1 hc.1]; exact C.mul_mem ha.2 hc.2⟩
  have hw' : w ∈ X.w461946 b q := by rw [← hO]; exact hw
  obtain ⟨s, hs, w221939⟩ := hw'
  have hs0 : (s : K) ≠ 0 := w475423 hs
  have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hO]; exact w085385 hs
  have h1 := w003287 _ s.2
  have h2 := w003287 _ w221939
  have w299022 : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [w299022, w554894 h2.1 hsi, w990467 h1.1 hsi]
  exact C.mul_mem h2.2 (C.inv_mem h1.2)

omit [Algebra L K] in
theorem w079770 (A' : Subalgebra L (ResidueField O)) {x : K} (hx : x ∈ O)
    (P : Polynomial K) (hPc : ∀ d, P.coeff d ∈ O ∧ v163401 O (P.coeff d) ∈ A')
    (hPx : P.eval x = 0) (hlead : O.valuation P.leadingCoeff = 1) :
    IsAlgebraic A' (v163401 O x) := by
  have hl : P ∈ Polynomial.lifts O.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun d => ⟨⟨_, (hPc d).1⟩, rfl⟩
  obtain ⟨w382319, w445687⟩ := hl
  replace w445687 : w382319.map O.subtype = P := w445687
  have hcoeff : ∀ d, residue O (w382319.coeff d) = v163401 O (P.coeff d) := by
    intro d
    have h : (w382319.coeff d : K) = P.coeff d := by rw [← w445687, Polynomial.coeff_map]; rfl
    rw [w428354 (hPc d).1]
    exact congrArg _ (Subtype.ext h)
  have hQl : w382319.map (residue O) ∈ Polynomial.lifts (algebraMap A' (ResidueField O)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun d =>
      ⟨⟨(w382319.map (residue O)).coeff d, by rw [Polynomial.coeff_map, hcoeff]; exact (hPc d).2⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := hQl
  replace hQ' : Q'.map (algebraMap A' (ResidueField O)) = w382319.map (residue O) := hQ'
  refine ⟨Q', ?_, ?_⟩
  · rintro rfl
    have h0 : (w382319.map (residue O)).coeff P.natDegree = 0 := by
      rw [← hQ', Polynomial.map_zero, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, hcoeff] at h0
    exact (w462185 (hPc _).1).2 hlead h0
  · have w000881 : w382319.eval (⟨x, hx⟩ : O) = 0 := by
      have h := Polynomial.eval₂_at_apply (p := w382319) O.subtype ⟨x, hx⟩
      rw [← Polynomial.eval_map, w445687] at h
      exact Subtype.ext (h.symm.trans hPx)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_map, w428354 hx,
      Polynomial.eval₂_at_apply, w000881, map_zero]

theorem v044035 : w703136 := by
  intro hDiv L K _ _ _ _ X E Y n p hn hp hX
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨t, ht⟩ := hp
  have w858620 : AlgebraicIndependent L (fun j => (t j : K)) :=
    ht.1.map' (f := E.val) Subtype.val_injective
  obtain ⟨B, w984219, hB⟩ :=
    exists_isTranscendenceBasis_superset (s := Set.range fun j => (t j : K)) w858620.to_subtype_range
  have w109975 : Cardinal.mk B = Cardinal.mk (Fin n) := by
    rw [hB.cardinalMk_eq_trdeg, hu.cardinalMk_eq_trdeg]
  obtain ⟨s, hsB, hBs, hscard⟩ : ∃ s : Finset K, (↑s : Set K) ⊆ B ∧
      B ⊆ Set.range (fun j => (t j : K)) ∪ ↑s ∧ s.card + p = n := by
    obtain ⟨eB⟩ := Cardinal.eq.1 w109975
    have : Finite B := Finite.of_equiv _ eB.symm
    have w351976 : B.Finite := Set.toFinite B
    have w314780 : w351976.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card B w351976, ← Nat.card_coe_set_eq, Nat.card_congr eB,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsub : Finset.univ.image (fun j => (t j : K)) ⊆ w351976.toFinset := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact w351976.mem_toFinset.2 (w984219 ⟨j, rfl⟩)
    have w102701 : (Finset.univ.image (fun j => (t j : K))).card = p := by
      rw [Finset.card_image_of_injective _ w858620.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨w351976.toFinset \ Finset.univ.image (fun j => (t j : K)), ?_, ?_, ?_⟩
    · intro c hc
      exact w351976.mem_toFinset.1 (Finset.mem_sdiff.1 hc).1
    · intro c hc
      by_cases hct : c ∈ Set.range (fun j => (t j : K))
      · exact Or.inl hct
      · refine Or.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2
          ⟨w351976.mem_toFinset.2 hc, fun h => hct ?_⟩))
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨j, hj⟩
    · have hle := Finset.card_le_card hsub
      rw [w314780, w102701] at hle
      rw [Finset.card_sdiff_of_subset hsub, w314780, w102701]
      omega
  have hE : ∀ a ∈ E, a ∈ IntermediateField.adjoin L (Set.range fun j => (Y.x j : K)) := by
    intro a ha
    have h := IntermediateField.adjoin_map L (Set.range Y.x) E.val
    rw [Y.w501751, ← Set.range_comp] at h
    have ha' : a ∈ IntermediateField.map E.val ⊤ :=
      (IntermediateField.mem_map _).2 ⟨⟨a, ha⟩, trivial, rfl⟩
    rw [h] at ha'
    exact ha'
  set w836959 : Set K := Set.range (fun j => (Y.x j : K)) ∪ ↑s with w737197
  have w842139 : ∀ c ∈ B, c ∈ IntermediateField.adjoin L w836959 := by
    intro c hc
    rcases hBs hc with ⟨j, rfl⟩ | hc'
    · have h := hE _ (t j).2
      exact IntermediateField.adjoin.mono L _ _ Set.subset_union_left h
    · exact IntermediateField.subset_adjoin L w836959 (Or.inr hc')
  have w695741 : ∀ a : K, IsAlgebraic (Algebra.adjoin L w836959) a := by
    intro a
    have h1 : IsAlgebraic (Algebra.adjoin L (Set.range (Subtype.val : B → K))) a :=
      hB.isAlgebraic.isAlgebraic a
    have hle : Algebra.adjoin L (Set.range (Subtype.val : B → K)) ≤
        (IntermediateField.adjoin L w836959).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      exact w842139 c c.2
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (h1.tower_top_of_subalgebra_le hle)
  have hrel : ∀ i, ∃ P : Polynomial K, P ≠ 0 ∧ (∀ d, P.coeff d ∈ Algebra.adjoin L w836959) ∧
      P.eval (X.x i) = 0 := by
    intro i
    obtain ⟨P, hP0, hP⟩ := w695741 (X.x i)
    refine ⟨P.map (algebraMap (Algebra.adjoin L w836959) K),
      (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hP0, fun d => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (P.coeff d).2
    · rw [Polynomial.eval_map_algebraMap]; exact hP
  choose P hP0 hPc hPx using hrel
  refine ⟨Finset.univ.image X.x ∪ Finset.univ.image (fun j => (Y.x j : K)) ∪ s ∪
    Finset.univ.image (fun i => (P i).leadingCoeff), ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨⟨⟨fun ⟨i, hi⟩ => X.x_ne i hi, fun ⟨j, hj⟩ => Y.x_ne j (by exact_mod_cast hj)⟩,
      fun h0 => hB.1.ne_zero ⟨0, hsB h0⟩ rfl⟩,
      fun ⟨i, hi⟩ => hP0 i (Polynomial.leadingCoeff_eq_zero.1 hi)⟩
  intro O w883164 hT
  obtain ⟨hL, -, z, w490566, w198123⟩ := hDiv L K X n O ⟨u, hu⟩ hX w883164
  obtain ⟨-, b, q, hO⟩ := w883164
  have hxu : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O := fun i => w116709 (hT _ (by simp))
  have w388665 : ∀ j, O.valuation (Y.x j : K) = 1 := fun j => hT _ (by simp)
  have w905690 : ∀ c ∈ s, c ∈ O := fun c hc => (w116709 (hT c (by simp [hc]))).1
  have hcu : ∀ i, O.valuation (P i).leadingCoeff = 1 := fun i => hT _ (by simp)
  refine ⟨w388665, ?_⟩
  let _ : Algebra L (IsLocalRing.ResidueField O) := w637591 O hL
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = v163401 O (algebraMap L K a) :=
    fun a => (w428354 (hL a)).symm
  have hGK : ∀ c ∈ w836959, c ∈ O := by
    rintro c (⟨j, rfl⟩ | hc)
    · exact (w116709 (w388665 j)).1
    · exact w905690 c hc
  set G : Set (IsLocalRing.ResidueField O) := v163401 O '' w836959 with w540422
  set A' := Algebra.adjoin L G with w469233
  have w221876 : ∀ a ∈ Algebra.adjoin L w836959, a ∈ O ∧ v163401 O a ∈ A' := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ⟨hGK a ha, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact A'.algebraMap_mem a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [w868747 ha.1 hc.1]; exact A'.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [w554894 ha.1 hc.1]; exact A'.mul_mem ha.2 hc.2⟩
  set C := algebraicClosure (IntermediateField.adjoin L G) (IsLocalRing.ResidueField O) with w328731
  have w402071 : ∀ y, y ∈ C ↔ IsAlgebraic A' y := fun y =>
    mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
  have w660189 : ∀ i, v163401 O (X.x i) ∈ C := fun i => (w402071 _).2
    (w079770 A' (hxu i).1 (P i) (fun d => w221876 _ (hPc i d)) (hPx i) (hcu i))
  have w686387 : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a ∈ C := fun a =>
    (w402071 _).2 (isAlgebraic_algebraMap (⟨_, A'.algebraMap_mem a⟩ : A'))
  have w264725 : ∀ y : IsLocalRing.ResidueField O, IsAlgebraic A' y := by
    intro y
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective y
    have h := w912061 hL halg X b q hO hxu C.toSubfield w686387 w660189 w.2
    rw [w428354 w.2] at h
    exact (w402071 _).1 h
  have : Algebra.IsAlgebraic A' (IsLocalRing.ResidueField O) := ⟨w264725⟩
  obtain ⟨w760178, w839657, w421561⟩ := exists_isTranscendenceBasis_subset (R := L) G
  have w556767 : G.Finite := ((Set.finite_range _).union s.finite_toSet).image _
  have w337953 : w760178.Finite := w556767.subset w839657
  have hz' := w754687 hL halg z w490566 w198123
  have h1 : Cardinal.mk (Fin (n - 1)) ≤ Cardinal.mk w760178 := by
    rw [w421561.cardinalMk_eq_trdeg]; exact hz'.cardinalMk_le_trdeg
  have h2 : n - 1 ≤ w760178.ncard := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard w337953] at h1; exact_mod_cast h1
  set w979360 := v163401 O '' Set.range (fun j => (Y.x j : K)) with w151153
  have h3 : w760178.ncard ≤ (w760178 ∩ w979360).ncard + s.card := by
    have hsub : w760178 ⊆ (w760178 ∩ w979360) ∪ v163401 O '' ↑s := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := w839657 hy
      rcases hc with hc | hc
      · exact Or.inl ⟨hy, c, hc, rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩
    have h4 := Set.ncard_image_le (f := v163401 O) (s := (↑s : Set K)) s.finite_toSet
    rw [Set.ncard_coe_finset] at h4
    calc w760178.ncard ≤ ((w760178 ∩ w979360) ∪ v163401 O '' ↑s).ncard :=
          Set.ncard_le_ncard hsub ((w337953.inter_of_left _).union (s.finite_toSet.image _))
      _ ≤ (w760178 ∩ w979360).ncard + (v163401 O '' ↑s).ncard := Set.ncard_union_le _ _
      _ ≤ (w760178 ∩ w979360).ncard + s.card := by omega
  have h4 : p - 1 ≤ (w760178 ∩ w979360).ncard := by omega
  have w386866 : (w760178 ∩ w979360).Finite := w337953.inter_of_left _
  have h5 : Cardinal.mk (Fin (p - 1)) ≤ Cardinal.mk ↥(w760178 ∩ w979360) := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard w386866]; exact_mod_cast h4
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h5
  have hσ : ∀ i, ∃ j, v163401 O (Y.x j : K) = (e i : IsLocalRing.ResidueField O) := by
    intro i
    obtain ⟨c, ⟨j, rfl⟩, hc⟩ := (e i).2.2
    exact ⟨j, hc⟩
  choose σ hσ using hσ
  refine ⟨σ, w173368 hL halg _ (fun i => (w116709 (w388665 (σ i))).1) ?_⟩
  have hind := w421561.1.comp (fun i => (⟨e i, (e i).2.1⟩ : w760178))
    (by
      intro i i' h
      have h' := congrArg Subtype.val h
      exact e.injective (Subtype.ext h'))
  convert hind using 1
  funext i
  exact hσ i

end w703394

theorem w440110 : w703136 := by
  exact w703394.v044035

end w439130.w633140
