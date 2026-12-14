import P.M96061
import P.M82684
import P.M72479
import P.M16935

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module w439130.w733592.w726078

namespace w439130.w733592.w726078

def w840384 {K L : Type} {n M c s : ℕ} : v692232 K L n M c s → ℕ
  | .integer n => n + 2
  | _ => 1

end w439130.w733592.w726078

namespace w439130.w733592

theorem w895846 : w157819 := by
  intro compactness w572097 w853583 w729013 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ w423081 hbase
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := compactness K (w838412 Δ P) (w489452 Δ P ι m f) (w637107 Δ P) fun O =>
    let ⟨c, _, hA, hB⟩ := w626513 Δ P ι m f w729013 w423081 hbase O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, w407711, -⟩ := w729013 k K Y Δ p m τ f P ι h τ₀ f₀ w423081 hbase ⊤ fun _ => trivial
  set U : Finset (Fin P.n → P.K) :=
    insert u₀ ((s.filter (v225906 Δ P)).biUnion fun c => (v761929 Δ P c).toFinset) with w119769
  have hU : ∀ u ∈ U, P.w965591 u ≠ 0 := by
    intro u hu
    rw [w119769, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact w407711
    · exact w238471 Δ P (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have w775804 : ∀ c ∈ s, ∀ u, v225906 Δ P c → v761929 Δ P c = some u → u ∈ U := fun c hc u w573381 hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, w573381⟩, Option.mem_toFinset.2 hu⟩)
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ w637107 Δ P c, O.valuation b < 1) → v225906 Δ P c := by
    intro O c hB
    by_contra w573381
    have := hB 1 (by simp [w637107, w573381])
    simp at this
  set e := U.equivFin
  set w916375 : Fin U.card → Fin P.n → P.K := fun β => (e.symm β).1 with w546827
  have w391890 : ∀ β, P.w965591 (w916375 β) ≠ 0 := fun β => hU _ (e.symm β).2
  have w355773 : ∀ β i, w916375 β i ≠ 0 := by
    intro β i h0
    apply w391890 β
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [h0]
  have hcov : ∀ (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) → ∀ i,
      ∃ β, f i / (ι (P.w965591 (w916375 β))) ^ m ∈ O := by
    intro O hQ i
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have w573381 := hvalid O c hB
    cases hfr : v761929 Δ P c with
    | none =>
      obtain ⟨n, rfl⟩ := w729022 Δ P hfr
      exfalso
      have h1 : O.valuation ((n + 2 : ℕ) : K) < 1 := hB _ (by simp [w637107, w573381, w106818])
      have h2 : (((n + 2 : ℕ) : K))⁻¹ ∈ O := by simpa using hQ ((n + 2 : ℚ))⁻¹
      have h3 : ((n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have h4 := (O.valuation_le_one_iff _).2 h2
      have h5 : O.valuation (((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K))⁻¹) < 1 := by
        rw [map_mul]
        calc O.valuation ((n + 2 : ℕ) : K) * O.valuation (((n + 2 : ℕ) : K))⁻¹
            ≤ O.valuation ((n + 2 : ℕ) : K) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [mul_inv_cancel₀ h3, map_one] at h5
      exact lt_irrefl _ h5
    | some u =>
      refine ⟨e ⟨u, w775804 c hc u w573381 hfr⟩, ?_⟩
      simp only [w546827, Equiv.symm_apply_apply]
      exact w819307 Δ P ι m f w573381 hfr hA hB i
  have hg : ∀ β, (ι (P.w965591 (w916375 β))) ^ m ≠ 0 := fun β => pow_ne_zero _ ((map_ne_zero ι).2 (w391890 β))
  choose w924499 w375998 w450218 hNB hCB using fun i => w853583 K (Fin U.card)
    (fun β => (ι (P.w965591 (w916375 β))) ^ m) (f i) hg (fun O hO => hcov O hO i)
  choose w143440 w528528 using Δ.proper
  have w029106 : f 0 ≠ 0 := by
    intro h0
    apply w423081.2.1.1
    simp [v440608, h0]
  set w083553 : ℕ := ∏ i, w375998 i with w185411
  have w353333 : 0 < w083553 := Finset.prod_pos fun i _ => hNB i
  set w686899 : ℝ := 1 + ∑ i, (w450218 i : ℝ) with w222260
  have w440729 : ∀ i, (w450218 i : ℝ) ≤ w686899 := fun i => by
    have := Finset.single_le_sum (f := fun i => (w450218 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have w376785 : 1 ≤ w686899 := by
    have : 0 ≤ ∑ i, (w450218 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have w266490 : 0 < w686899 := by linarith
  set L : ℕ := ∏ c ∈ s, w840384 c with hL
  have w116882 : 0 < L := Finset.prod_pos fun c _ => by cases c <;> simp [w840384]
  set K1 : ℝ := m + Real.log w686899 / Real.log 2 with hK1
  have w028797 : 0 ≤ K1 := by
    have := Real.log_nonneg w376785
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set G : Finset K := Finset.univ.biUnion w924499 ∪ s.biUnion (fun c => w489452 Δ P ι m f c ∪ w637107 Δ P c) ∪
    Finset.univ.image Y.x ∪ Finset.univ.image (fun i => (Y.x i)⁻¹) ∪
    Finset.univ.image (fun w560522 : Fin Δ.count × Fin Δ.size => w927846 Δ w560522.1 w560522.2) ∪
    Finset.univ.image (fun j => (w927846 Δ j (w143440 j))⁻¹) ∪ Finset.univ.image f ∪ {(f 0)⁻¹} ∪
    Finset.univ.biUnion (fun β => {ι (P.w965591 (w916375 β)), (ι (P.w965591 (w916375 β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (w916375 β i)) ∪ Finset.univ.image (fun i => (ι (w916375 β i))⁻¹)) with w281082
  refine ⟨U.card, w916375, G, Real.log w686899 + K1 * Real.log L + Real.log w083553, w391890, ?_⟩
  intro F _ _ _ z hG hk
  have w266406 : ∀ i, ∀ a ∈ w924499 i, a ∈ z.A := fun i a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)))))))))
  have w636913 : ∀ c ∈ s, ∀ a ∈ w489452 Δ P ι m f c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_left _ ha⟩)))))))))
  have w734432 : ∀ c ∈ s, ∀ a ∈ w637107 Δ P c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_right _ ha⟩)))))))))
  have w382937 : ∀ i, Y.x i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))))))
  have w404413 : ∀ i, (Y.x i)⁻¹ ∈ z.A := fun i =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (Y.x i)⁻¹) (Finset.mem_univ i))))))))
  have w597002 : ∀ j l, w927846 Δ j l ∈ z.A := fun j l =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun w560522 : Fin Δ.count × Fin Δ.size => w927846 Δ w560522.1 w560522.2) (Finset.mem_univ (j, l))))))))
  have mE' : ∀ j, (w927846 Δ j (w143440 j))⁻¹ ∈ z.A := fun j =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (w927846 Δ j (w143440 j))⁻¹) (Finset.mem_univ j))))))
  have w187845 : ∀ i, f i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : (f 0)⁻¹ ∈ z.A := hG _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have w142726 : ∀ β, ∀ a ∈ ({ι (P.w965591 (w916375 β)), (ι (P.w965591 (w916375 β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (w916375 β i)) ∪ Finset.univ.image (fun i => (ι (w916375 β i))⁻¹) : Finset K),
      a ∈ z.A := fun β a ha => hG _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩))
  have w359042 : ∀ β, ι (P.w965591 (w916375 β)) ∈ z.A := fun β => w142726 β _ (by simp)
  have w759308 : ∀ β, (ι (P.w965591 (w916375 β)))⁻¹ ∈ z.A := fun β => w142726 β _ (by simp)
  have mu : ∀ β i, ι (w916375 β i) ∈ z.A := fun β i => w142726 β _ (by simp)
  have mu' : ∀ β i, (ι (w916375 β i))⁻¹ ∈ z.A := fun β i => w142726 β _ (by simp)
  set J : Fin U.card → F := fun β => z.val (ι (P.w965591 (w916375 β))) with w094489
  set w434347 : Fin U.card → Fin P.n → F := fun β i => z.val (ι (w916375 β i)) with w685003
  set w491099 : Fin (Y.M + 1) → F := fun i => z.val (Y.x i) with w753523
  have w173942 : ∀ β, J β ≠ 0 := fun β => v422543 z (w359042 β) (w759308 β) ((map_ne_zero ι).2 (w391890 β))
  have hUne : ∀ β i, w434347 β i ≠ 0 := fun β i => v422543 z (mu β i) (mu' β i) ((map_ne_zero ι).2 (w355773 β i))
  have w124974 : z.val (f 0) ≠ 0 := v422543 z (w187845 0) mf' w029106
  have w865456 : ∀ i, w491099 i ≠ 0 := fun i => v422543 z (w382937 i) (w404413 i) (Y.x_ne i)
  have w606282 : ∀ j l, aeval w491099 (Δ.eqn j l) = z.val (w927846 Δ j l) := fun j l =>
    ((w597597 z hk Y.x w382937 (Δ.eqn j l)).2).symm
  have w701250 : ∀ j, ∃ l, aeval w491099 (Δ.eqn j l) ≠ 0 := fun j =>
    ⟨w143440 j, by rw [w606282]; exact v422543 z (w597002 j (w143440 j)) (mE' j) (w528528 j)⟩
  have w617295 : ∀ β, z.val ((ι (P.w965591 (w916375 β))) ^ m) = J β ^ m := fun β => v855644 z (w359042 β) m
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose w443624 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose w309906 w455965 using fun w : FinitePlace F => w572097 K F z w.1 (hna w)
  choose w364621 w730265 w699865 w395233 using fun w => hs (w309906 w)
  have w193982 : ∀ w, v225906 Δ P (w364621 w) := fun w => hvalid _ _ (w395233 w)
  set w452174 : FinitePlace F → Fin U.card := fun w => if hfr : (v761929 Δ P (w364621 w)).isSome then
    e ⟨(v761929 Δ P (w364621 w)).get hfr, w775804 _ (w730265 w) _ (w193982 w) (Option.some_get hfr).symm⟩ else w443624 w with w811607
  have w226332 : ∀ w : FinitePlace F, Real.log 2 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w => by
    have h1 := v142292 w
    have h2 : (2 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      have : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast h1
      exact_mod_cast this
    exact Real.log_le_log (by norm_num) h2
  have w697833 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    le_trans (Real.log_nonneg (by norm_num)) (w226332 w)
  set T : FinitePlace F → ℝ := fun w => Real.log (w (J (w452174 w))) -
    if ∃ i, w (w434347 (w452174 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with w954161
  set w488775 : FinitePlace F → ℝ := fun w =>
    if Δ.w388305 w491099 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with w266936
  set w213904 : FinitePlace F → ℝ := fun w =>
    (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      -Real.log (w (w083553 : F)) with w709810
  have w863255 : (w083553 : F) ≠ 0 := by exact_mod_cast w353333.ne'
  have w627839 : ∀ w : FinitePlace F, 0 < w (w083553 : F) := fun w => FinitePlace.pos_iff.2 w863255
  have w728580 : ∀ w, 0 ≤ w213904 w := fun w => by
    have h1 : Real.log (w (w083553 : F)) ≤ 0 := Real.log_nonpos (w627839 w).le (w985936 w _)
    have h2 : 0 ≤ (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      split_ifs
      · exact mul_nonneg w028797 (w697833 w)
      · exact le_rfl
    simp only [w709810]
    linarith
  have w638418 : ∀ (a : AbsoluteValue F ℝ) (β : Fin U.card), (∀ γ, a (J γ) ≤ a (J β)) → ∀ i,
      a (w375998 i) * a (z.val (f i)) ≤ w450218 i * a (J β) ^ m := by
    intro a β hβ i
    refine (hCB i F z (w266406 i) a).trans ?_
    gcongr
    refine ciSup_le fun γ => ?_
    rw [w617295, map_pow]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hβ γ) m
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ m * Real.log (v (J (aI v))) + Real.log w686899 := by
    intro v
    refine (w569699 v.1 (fun i => z.val (f i)) w124974 one_pos w266490 (v.pos_iff.2 (w173942 _)) m fun i => ?_).trans
      (by simp only [Real.log_one, sub_zero]; linarith)
    have h1 := w638418 v.1 (aI v) (haI v) i
    have h2 : (1 : ℝ) ≤ v.1 (w375998 i) := by
      rw [show v.1 (w375998 i : F) = v (w375998 i : F) from rfl, w646200]
      exact_mod_cast hNB i
    have h3 : 0 ≤ v.1 (z.val (f i)) := AbsoluteValue.nonneg _ _
    have h4 : 0 ≤ v.1 (J (aI v)) ^ m := pow_nonneg (AbsoluteValue.nonneg _ _) m
    calc 1 * v.1 (z.val (f i)) ≤ v.1 (w375998 i) * v.1 (z.val (f i)) := by gcongr
      _ ≤ w450218 i * v.1 (J (aI v)) ^ m := h1
      _ ≤ w686899 * v.1 (J (aI v)) ^ m := by gcongr; exact w440729 i
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * T w + m * w488775 w + w213904 w := by
    intro w
    have w760834 : Real.log (w (J (w452174 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ T w := by
      simp only [w954161]
      split_ifs <;> linarith [w697833 w]
    have w063668 : 0 ≤ w488775 w := by
      simp only [w266936]
      split_ifs
      exacts [w697833 w, le_rfl]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hfr : (v761929 Δ P (w364621 w)).isSome
    · obtain ⟨u, hu⟩ : ∃ u, v761929 Δ P (w364621 w) = some u := Option.isSome_iff_exists.1 hfr
      have w515234 : (v761929 Δ P (w364621 w)).get hfr = u := Option.some_injective _ (by rw [Option.some_get, hu])
      have w577920 : w916375 (w452174 w) = u := by simp [w811607, hfr, w546827, w515234]
      have w088162 : ∀ a ∈ w489452 Δ P ι m f (w364621 w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        ⟨w636913 _ (w730265 w) a ha, (w455965 w a (w636913 _ (w730265 w) a ha)).1.1 (w699865 w a ha)⟩
      have w573568 : ∀ b ∈ w637107 Δ P (w364621 w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        ⟨w734432 _ (w730265 w) b hb, (w455965 w b (w734432 _ (w730265 w) b hb)).2.1 (w395233 w b hb)⟩
      have w898814 : ι (P.w965591 u) ∈ z.A := w577920 ▸ w359042 (w452174 w)
      have w333390 : (ι (P.w965591 u))⁻¹ ∈ z.A := w577920 ▸ w759308 (w452174 w)
      have key := w157998 Δ P ι m f z w (w364621 w) u (w193982 w) hu hk w088162 w573568 w187845 w124974 w898814 w333390 w382937 w404413 w597002
      have hT : T w = Real.log (w (z.val (ι (P.w965591 u)))) -
          if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [w954161, w094489, w685003, w577920]
      rw [hT]
      linarith [w728580 w]
    · have w511102 : v761929 Δ P (w364621 w) = none := Option.not_isSome_iff_eq_none.1 hfr
      obtain ⟨n, hn⟩ := w729022 Δ P w511102
      have w577920 : w452174 w = w443624 w := by simp [w811607, hfr]
      have hnB : ((n + 2 : ℕ) : K) ∈ w637107 Δ P (w364621 w) := by
        have w573381 := w193982 w
        rw [hn] at w573381 ⊢
        simp [w637107, w106818, w573381]
      have hnA := w734432 _ (w730265 w) _ hnB
      have hn1 : w (z.val ((n + 2 : ℕ) : K)) < 1 := (w455965 w _ hnA).2.1 (w395233 w _ hnB)
      have w107972 : z.val ((n + 2 : ℕ) : K) = ((n + 2 : ℕ) : F) := by
        have := hk ((n + 2 : ℕ) : k)
        simpa only [map_natCast] using this
      rw [w107972] at hn1
      have w831488 : w (L : F) < 1 := by
        have hmem : w364621 w ∈ s := w730265 w
        have h2 : w840384 (w364621 w) = n + 2 := by rw [hn]; rfl
        rw [hL, ← Finset.mul_prod_erase s _ hmem, Nat.cast_mul, map_mul, h2]
        have h1 : w ((∏ c ∈ s.erase (w364621 w), w840384 c : ℕ) : F) ≤ 1 := w985936 w _
        have h3 : 0 ≤ w ((n + 2 : ℕ) : F) := apply_nonneg w _
        calc w ((n + 2 : ℕ) : F) * w ((∏ c ∈ s.erase (w364621 w), w840384 c : ℕ) : F)
            ≤ w ((n + 2 : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left h1 h3
          _ < 1 := by rwa [mul_one]
      have w700477 : ∀ i, w (w083553 : F) * w (z.val (f i)) ≤ w686899 * w (J (w443624 w)) ^ m := by
        intro i
        have h1 := w638418 w.1 (w443624 w) (hbmax w) i
        have h2 : w (w083553 : F) ≤ w (w375998 i : F) := by
          rw [w185411, ← Finset.mul_prod_erase Finset.univ w375998 (Finset.mem_univ i), Nat.cast_mul, map_mul]
          have h4 := w985936 w (∏ j ∈ Finset.univ.erase i, w375998 j)
          have h5 : 0 ≤ w (w375998 i : F) := apply_nonneg w _
          calc w (w375998 i : F) * w ((∏ j ∈ Finset.univ.erase i, w375998 j : ℕ) : F) ≤ w (w375998 i : F) * 1 :=
                mul_le_mul_of_nonneg_left h4 h5
            _ = w (w375998 i : F) := mul_one _
        have w911673 : 0 ≤ w (z.val (f i)) := apply_nonneg w _
        have h7 : 0 ≤ w (J (w443624 w)) ^ m := pow_nonneg (apply_nonneg w _) m
        calc w (w083553 : F) * w (z.val (f i)) ≤ w (w375998 i : F) * w (z.val (f i)) :=
              mul_le_mul_of_nonneg_right h2 w911673
          _ ≤ w450218 i * w (J (w443624 w)) ^ m := h1
          _ ≤ w686899 * w (J (w443624 w)) ^ m := mul_le_mul_of_nonneg_right (w440729 i) h7
      have key := w569699 w.1 (fun i => z.val (f i)) w124974 (w627839 w) w266490 (w.pos_iff.2 (w173942 _)) m w700477
      have w202382 : Real.log w686899 ≤ Real.log w686899 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        exact mul_le_mul_of_nonneg_left (w226332 w) (Real.log_nonneg w376785)
      have w169809 : w213904 w = K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + -Real.log (w (w083553 : F)) := by
        simp only [w709810, w831488, ↓reduceIte]
      rw [w577920] at w760834
      have e1 : (m : ℝ) * (Real.log (w (J (w443624 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ m * T w :=
        mul_le_mul_of_nonneg_left w760834 hm0
      have e2 : 0 ≤ (m : ℝ) * w488775 w := mul_nonneg hm0 w063668
      have w694113 : K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          Real.log w686899 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [hK1]; ring
      have w033666 : (m : ℝ) * (Real.log (w (J (w443624 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
          m * Real.log (w (J (w443624 w))) - m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_sub _ _ _
      have w415429 : Real.log (⨆ i, w (z.val (f i))) ≤
          Real.log w686899 + m * Real.log (w (J (w443624 w))) - Real.log (w (w083553 : F)) := key
      rw [w169809]
      linarith
  have w857782 : T.support.Finite := by
    rw [w954161]
    convert w299196 J w434347 w173942 hUne w452174
  have w082688 : w488775.support.Finite := (w463147 Δ w491099 w865456 w701250).subset fun w hw => by
    by_contra hb
    simp only [Set.mem_ofPred_eq] at hb
    exact hw (by simp only [w266936, hb, ↓reduceIte])
  have w400209 : (fun w : FinitePlace F => if w (L : F) < 1 then
      K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite :=
    (w219111 (F := F) L w116882).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hc
      exact hw (by simp only [hc, ↓reduceIte])
  have w238992 : (fun w : FinitePlace F => -Real.log (w (w083553 : F))).support.Finite :=
    (FinitePlace.hasFiniteMulSupport w863255).subset fun w hw => by
      by_contra hc
      apply hw
      have : w (w083553 : F) = 1 := by simpa [Function.mem_mulSupport] using hc
      simp [this]
  have w973851 : w213904.support.Finite := (w400209.union w238992).subset (Function.support_add _ _)
  have w459353 : (fun w => (m : ℝ) * T w).support.Finite := w857782.subset (Function.support_mul_subset_right _ _)
  have w172686 : (fun w => (m : ℝ) * w488775 w).support.Finite := w082688.subset (Function.support_mul_subset_right _ _)
  have w602448 : (fun w => (m : ℝ) * T w + m * w488775 w).support.Finite :=
    (w459353.union w172686).subset (Function.support_add _ _)
  have hsupp : (fun w => m * T w + m * w488775 w + w213904 w).support.Finite :=
    (w602448.union w973851).subset (Function.support_add _ _)
  have hx : (fun i => z.val (f i)) ≠ 0 := fun h0 => w124974 (congr_fun h0 0)
  refine ⟨aI, w452174, (w961442 hx _ _ hsupp hinf hfin).trans ?_⟩
  have w596599 : w449595 J w434347 aI w452174 = ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w := by
    unfold w449595
    rw [w954161]
    try congr!
  have hbc : Δ.w233150 w491099 = ∑ᶠ w, w488775 w := by
    simp only [w546665.w233150, w266936, finsum_eq_if]
  have hsum : ∑ᶠ w, ((m : ℝ) * T w + m * w488775 w + w213904 w) = m * ∑ᶠ w, T w + m * ∑ᶠ w, w488775 w + ∑ᶠ w, w213904 w := by
    rw [finsum_add_distrib w602448 w973851, finsum_add_distrib w459353 w172686, mul_finsum, mul_finsum]
  have w109900 := w190603 (F := F) L w116882
  have w489813 : ∑ᶠ w, w213904 w ≤ K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log w083553 := by
    simp only [w709810]
    rw [finsum_add_distrib w400209 w238992, w603479 w083553 w353333]
    have : ∑ᶠ w : FinitePlace F, (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
        K1 * ∑ᶠ (w : FinitePlace F) (_ : w (L : F) < 1), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
      rw [mul_finsum]
      refine finsum_congr fun w => ?_
      rw [finsum_eq_if]
      split_ifs <;> simp
    rw [this]
    have := mul_le_mul_of_nonneg_left w109900 w028797
    linarith
  have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have w752375 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (m * Real.log (v (J (aI v))) + Real.log w686899) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + Real.log w686899 * finrank ℚ F := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, w752375, w596599, hbc]
  have e1 : (Real.log w686899 + K1 * Real.log L + Real.log w083553) * finrank ℚ F =
      Real.log w686899 * finrank ℚ F + K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log w083553 := by ring
  have e2 : (m : ℝ) * (∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + m * ∑ᶠ w, T w := mul_add _ _ _
  rw [e1, e2]
  linarith

end w439130.w733592
