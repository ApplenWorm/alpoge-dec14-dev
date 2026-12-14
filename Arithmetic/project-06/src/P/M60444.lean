import P.M04125
import P.M52652
import P.M01915
import P.M54361
import P.M64776

noncomputable section
namespace w439130.w660845
open NumberField Polynomial IntermediateField Module WithZero D
open w845435 (w340002 w877358 w541206 w569116)
open w563048.V w655421

private theorem w483589 {K Ω : Type} [Field K] [Algebra w340002 K] [w523590 w340002 K] [Field Ω] [Algebra w340002 Ω]
    [w523590 w340002 Ω] (m : v838904 w340002 K w340002 Ω) (D : w385141 w340002 Ω) (P : v921748 w340002 K) :
    m.push D P = ∑ Q ∈ (m.w467770 P).toFinset, D Q := by
  classical
  rw [v838904.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem w574550 (S : Finset w340002) (k : w340002 → ℕ) {p : w340002[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ w713276 =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id w713276).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem w726291 : v269328 := by
  intro Ω _ _ w144888 g n s S hgen w937357 hg w556729 hS
  classical
  have : w523590 w340002 Ω := ⟨⟨w144888.t, w144888.transcendental, w144888.finite⟩⟩
  have := w144888.finite
  set t := w144888.t with w467053
  have hsep : w903725 w340002 t := ⟨w144888.transcendental, inferInstance⟩
  have htne : ∀ b : w340002, t - algebraMap w340002 Ω b ≠ 0 := fun b h => w144888.transcendental (by
    rw [show w144888.t = algebraMap w340002 Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = w236986 w340002 Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine w563048.V.w541206.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule w340002 Ω => finrank w340002 M) (Submodule.span_eq (w563048.V.w169090 D)).symm
  have hmem : ∀ Q : v921748 w340002 Ω, Q ∈ (w269440 w340002 t)⁻.support ↔ Q.v121985 t < 0 := fun Q => by
    rw [Finsupp.mem_support_iff, show (w269440 w340002 t)⁻ Q = (w269440 w340002 t Q)⁻ from rfl, w042603, Ne, negPart_eq_zero, not_le]
  have hcard : (w269440 w340002 t)⁻.support.card = n := by
    have h : {v : v921748 w340002 Ω | 1 < v.1 t} = ((w269440 w340002 t)⁻.support : Set (v921748 w340002 Ω)) := Set.ext fun Q => by
      rw [Finset.mem_coe, hmem, ← not_le, Q.w866371, not_le]; rfl
    have h' : {v : v921748 w340002 Ω | 1 < v.1 t}.encard = n := w937357
    rw [h, Set.encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hnN : (n : ℤ) ≤ w144888.v838020 := by
    have w795580 := w674317 w144888.transcendental
    rw [Finsupp.degree_apply] at w795580
    have h1 : (w269440 w340002 t)⁻.support.card • (1 : ℤ) ≤ ∑ Q ∈ (w269440 w340002 t)⁻.support, (w269440 w340002 t)⁻ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (w269440 w340002 t)⁻ Q := negPart_nonneg (w269440 w340002 _ Q)
        omega
    rw [hcard, nsmul_eq_mul, mul_one] at h1
    exact h1.trans w795580.le
  set I : w385141 w340002 Ω := ∑ Q ∈ (w269440 w340002 t)⁻.support, Finsupp.single Q 1 with hI
  have w704681 : ∀ Q : v921748 w340002 Ω, I Q = if Q.v121985 t < 0 then 1 else 0 := fun Q => by
    rw [hI, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', hmem]
  have hId : I.degree = n := by
    rw [hI, map_sum]
    simp [hcard]
  have hn2 : 2 ≤ w144888.v838020 := by
    have hpos : 0 < w144888.v838020 := Module.finrank_pos
    by_contra hlt
    have htop : w340002⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField w340002⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change w144888.v838020 = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField w340002⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := w336966 htop
    omega
  set R : w385141 w340002 Ω := w963748 w340002 t + (w269440 w340002 t)⁻ + I with hR
  have w384084 : ∀ Q : v921748 w340002 Ω, Q.v121985 t < 0 → R Q = 0 := by
    intro Q hQ
    have w846707 : t ≠ 0 := fun e => by simp [e, v921748.v121985] at hQ
    obtain ⟨-, h3⟩ := w603569 Q w846707 (Int.cast_ne_zero.2 hQ.ne)
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, w038727 hsep, w084503, h3,
      show (w269440 w340002 t)⁻ Q = (w269440 w340002 t Q)⁻ from rfl, w042603, negPart_eq_neg.2 hQ.le, w704681, if_pos hQ]
    ring
  have w366937 : ∀ (Q : v921748 w340002 Ω) (b : w340002), 0 < Q.v121985 (t - algebraMap w340002 Ω b) →
      R Q = Q.v121985 (t - algebraMap w340002 Ω b) - 1 := by
    intro Q b hQ
    have w038255 : 0 ≤ Q.v121985 t := by
      rw [v921748.w866371]
      have := ((Q.v456744 (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap w340002 Ω b)]
      exact Q.1.map_add_le this (w425345 Q b)
    obtain ⟨-, h3⟩ := w603569 Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : w093574 w340002 Q.u (t - algebraMap w340002 Ω b) = w093574 w340002 Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, w038727 hsep, w084503, ← hd, h3,
      show (w269440 w340002 t)⁻ Q = (w269440 w340002 t Q)⁻ from rfl, w042603, negPart_eq_zero.2 w038255, w704681, if_neg (not_lt.2 w038255)]
    ring
  have w914978 : R.degree = 2 * (g : ℤ) - 2 + w144888.v838020 + n := by
    rw [hR, map_add, map_add, (w408814 hsep).1, w674317 w144888.transcendental, hgg, hId]
    rfl
  have hfin : ∀ Q : v921748 w340002 Ω, 0 ≤ Q.v121985 t → 0 < Q.v121985 (t - algebraMap w340002 Ω (Q.ev t)) := fun Q hQ =>
    (Q.v456744 (htne _)).2 (Q.w350113 ((Q.w866371 t).1 hQ))
  have w092302 : ∀ (Q : v921748 w340002 Ω) (b : w340002), 2 ≤ Q.v121985 (t - algebraMap w340002 Ω b) →
      b ∈ S ∧ Q.1 (w144888.d s) = exp (Q.v121985 (t - algebraMap w340002 Ω b) - 1) := by
    intro Q b hQ
    have w257393 : w144888.Over Q b (Q.v121985 (t - algebraMap w340002 Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.w719894 (htne b)]
    have h2 : 2 ≤ (Q.v121985 (t - algebraMap w340002 Ω b)).toNat := by omega
    refine ⟨hS Q b _ w257393 h2, ?_⟩
    have w573381 := w556729.2.2 Q b _ w257393 h2
    rwa [Int.toNat_of_nonneg (by omega)] at w573381
  let T : w340002 → Finset (v921748 w340002 Ω) := fun b => (w269440 w340002 (t - algebraMap w340002 Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.v121985 (t - algebraMap w340002 Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : w385141 w340002 Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, w042603]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ w144888.v838020 := by
    intro b
    have w802162 : Transcendental w340002 (t - algebraMap w340002 Ω b) := fun h =>
      w144888.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := w340002) (A := Ω) b))
    have hadj : w340002⟮t - algebraMap w340002 Ω b⟯ = w340002⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self w340002 (t - algebraMap w340002 Ω b))
          (IntermediateField.algebraMap_mem w340002⟮t - algebraMap w340002 Ω b⟯ b)))
    have w795580 := w978816 w802162
    rw [hadj, Finsupp.degree_apply] at w795580
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (w269440 w340002 (t - algebraMap w340002 Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (w269440 w340002 (t - algebraMap w340002 Ω b))⁺ Q := posPart_nonneg (w269440 w340002 _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank w340002⟮t⟯ Ω := by
      simpa using h1.trans w795580.le
    exact_mod_cast h2
  let w757149 : Finset w340002 := S.biUnion fun b => (T b).image fun Q => -Q.ev (w144888.d s)
  have w373821 : w757149.card ≤ S.card * w144888.v838020 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ w144888.v838020 fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', w379269, w861311⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := w757149) (t := (Finset.range (S.card * w144888.v838020 + 1)).image (Nat.cast : ℕ → w340002)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 w379269
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + w144888.d s with hx
  have w926297 : ∀ b ∈ S, ∀ Q : v921748 w340002 Ω, 0 < Q.v121985 (t - algebraMap w340002 Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply w861311
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (w144888.d s) = -(l : w340002) := v921748.w362701 Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have w643972 : ∀ (Q : v921748 w340002 Ω) (b : w340002), 2 ≤ Q.v121985 (t - algebraMap w340002 Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.v121985 x = -(Q.v121985 (t - algebraMap w340002 Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, w573381⟩ := w092302 Q b hQ
    have hv1 : 1 < Q.1 (w144888.d s) := by
      rw [w573381, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using w425345 Q (l : w340002)
    have hxv : Q.1 x = Q.1 (w144888.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [v921748.v121985, hxv, w573381, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := w610369 hsep
  set m := w334683 (k := w340002) t with hm
  set y := AdjoinSimple.gen w340002 t with hy
  have hex : ∀ b : w340002, ∃ P : v921748 w340002 w340002⟮t⟯, P.v121985 (y - algebraMap w340002 w340002⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := w254464 hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have w865456 : ∀ b, y - algebraMap w340002 w340002⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [v921748.v121985] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap w340002 w340002⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).w719894 (w865456 b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap w340002 w340002⟮t⟯ b) < 1 := fun b =>
    ((P' b).v456744 (w865456 b)).1 (by rw [hP' b]; norm_num)
  have w423081 : ∀ b (Q : v921748 w340002 Ω), Q ∈ (m.w467770 (P' b)).toFinset ↔
      0 < Q.v121985 (t - algebraMap w340002 Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (w412602 hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have w532320 : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [w483589]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (w423081 b Q).1 hQ
    rw [w366937 Q b this]
    omega
  have w665803 : ∀ b ∈ S, (P' b).v121985 (m.v558972 x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [w164565, w483589, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (w423081 b Q).1 hQ
    rw [w366937 Q b hQ']
    rcases lt_or_ge 1 (Q.v121985 (t - algebraMap w340002 Ω b)) with h | h
    · exact ((w643972 Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => w926297 b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.v121985 x := fun hpos => w926297 b hb Q hQ' ((Q.v456744 hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [w914978]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have w846707 : 0 ≤ Q.v121985 t := by
      by_contra h
      rw [w384084 Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := w366937 Q (Q.ev t) (hfin Q w846707)
    exact (w643972 Q (Q.ev t) (by omega)).2.1
  have hAB' : m.v558972 x * aeval y B = aeval y A := by
    apply (algebraMap w340002⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have w595136 : m.v558972 x ≠ 0 := w320395 m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (w012463 hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine w700820 (hyv b) hB ?_
    have w593853 : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap w340002 w340002⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (w425345 _ b)
    have hA : 0 ≤ (P' b).v121985 (aeval y A) := ((P' b).w866371 _).2 (w814209 _ w593853 A)
    have w671926 : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero w595136 hB0
    have hmul := (P' b).v232594 w595136 hB0
    rw [hAB'] at hmul
    have := w665803 b hb
    rw [(P' b).w719894 hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (w532320 b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := v921748.w362701 _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := v921748.w362701 _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, w483589] at hP
    obtain ⟨Q, hQ, w582426⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have w846707 : 0 ≤ Q.v121985 t := by
      by_contra h
      exact w582426 (w384084 Q (not_le.1 h))
    have h1 := hfin Q w846707
    have h2 := w366937 Q _ h1
    have h3 : 2 ≤ Q.v121985 (t - algebraMap w340002 Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (w643972 Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((w412602 hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := w574550 S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (w532320 b), ← hsum, v838904.w340909,
    w914978] at hcast
  omega

end w439130.w660845
