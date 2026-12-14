module

public import P.M48396

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571.v612257

open MvPolynomial w439130.V.w618655 Fintype w439130.w364882 w006047 w741474

public theorem w676418 : w741474 := by
  intro G hG hT E s F Y κ _ x hτ hκ w115941 w172889 hF hx
  classical
  obtain ⟨⟨⟨-, w890316, -, -, w362630, w951566, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, w572634⟩ := hT
  have hbv : (w009248 s F Y hτ w115941 w172889 hF).w294808 = w534667 E := w873262 hτ w115941 w172889 hF
  have w710571 : (w009248 s F Y hτ w115941 w172889 hF).w045246 = Y := w176669 hτ w115941 w172889 hF
  have hdisc := w015937 hτ w115941 w172889 hF
  set Res := F.resultant F.derivative F.natDegree (F.natDegree - 1)
  have hms : (F.map (w287444 E)).natDegree ≤ s := Polynomial.natDegree_map_le.trans w172889.1
  have hindep : AlgebraicIndependent ℚ (w534667 E) := E.indep.comp _ (equivFin E.τ).symm.injective
  have w447136 : Res ≠ 0 := fun h => (w009248 s F Y hτ w115941 w172889 hF).w154907 (by rw [hdisc, h]; exact map_zero _)
  have w574969 : aeval (w534667 E) (map (algebraMap ℤ ℚ) (w287444 E Res)) = aeval E.y Res := by
    rw [aeval_map_algebraMap, w519816]
  have hRK : aeval E.y Res ≠ 0 := by
    rw [← w574969]
    intro h
    apply w447136
    have h0 : map (algebraMap ℤ ℚ) (w287444 E Res) = 0 := hindep (by rw [h, map_zero])
    have h1 : w287444 E Res = 0 :=
      MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
    rw [← w235477 Res, h1, map_zero]
  have hg : (s + 1) ≤ G s := hG.v269580 s
  have fin : ∀ {k y : ℕ}, k ≤ 39 → y ≤ G^[k] (s + 1) → y ≤ G^[40] s := fun hk hy =>
    hy.trans ((hG.w324033 hk hg).trans (le_of_eq (Function.iterate_succ_apply G 39 s).symm))
  have w261492 : 1 ≤ G^[1] (s + 1) := (show 1 ≤ (s + 1) by omega).trans (hG.w016201 1 (s + 1))
  have h2g : 2 * (s + 1) + 1 ≤ G^[2] (s + 1) := by
    have a1 : (s + 1) + (s + 1) ≤ G^[1] (s + 1) := hG.v707039 (i := 0) le_rfl le_rfl
    have a2 : (s + 1) + (s + 1) + 1 ≤ G^[2] (s + 1) := hG.v707039 (i := 1) a1 w261492
    omega
  have hg1 : G (2 * (s + 1) + 1) ≤ G^[3] (s + 1) := hG.v073861 h2g
  have hg2 : G (G (G (2 * (s + 1) + 1))) ≤ G^[5] (s + 1) := hG.v073861 (hG.v073861 hg1)
  have w951210 : (s + 1) ≤ G (2 * (s + 1) + 1) := (show (s + 1) ≤ 2 * (s + 1) + 1 by omega).trans (hG.v269580 _).le
  have w376869 : 8 * (s + 1) ^ 2 ≤ G^[3] (s + 1) := by
    have hsq : (s + 1) ^ 2 ≤ G^[2] (s + 1) := by rw [sq]; exact hG.up (hG.v904578 (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.v904578 (le_trans (by norm_num) (hG.w397981 (s + 1)) : 8 ≤ G^[2] (s + 1)) hsq
  have w241321 : E.w889322 (s + 1) (w534667 E) :=
    ⟨hτ.trans (Nat.le_succ s), by rw [Fintype.card_fin]; exact hτ.trans (Nat.le_succ s),
      fun k => w077248 (show 1 ≤ s + 1 by omega) (w385598 E.y _)⟩
  have hxi : ∀ l, IsIntegral (w978860 (w534667 E)) (x l) := fun l => by
    have h := (w009248 s F Y hτ w115941 w172889 hF).w271630 (hx l).2.1
    rwa [hbv] at h
  obtain ⟨w966260, w352017, hN1, w735389, w537358⟩ := w231377 hG hInt w362630 E (s + 1) (card E.τ) (w534667 E) w241321 x
    (hκ.trans (Nat.le_succ s)) (fun l => w077248 (Nat.le_succ s) (hx l).2.2)
    (fun l => w061347 _ (hxi l))
  have w721131 : ∀ l, ∃ c : Fin (F.map (w287444 E)).natDegree → MvPolynomial (Fin (card E.τ)) ℚ,
      aeval E.y Res * x l = ∑ j, aeval (w534667 E) (c j) * Y ^ (j : ℕ) := fun l => by
    obtain ⟨c, hc⟩ := w523667 (w009248 s F Y hτ w115941 w172889 hF) ⟨x l, (hx l).1⟩
      ((w009248 s F Y hτ w115941 w172889 hF).w271630 (hx l).2.1)
    rw [hbv, w710571, hdisc] at hc
    exact ⟨c, by rw [← w574969]; exact hc⟩
  choose c hc using w721131
  have w502759 : w854558 (2 * s + 1) E.y Y := w626173 E.y F w115941 w172889 ((hF F).mpr dvd_rfl)
  have w189856 : ∀ j : Fin (F.map (w287444 E)).natDegree, w854558 (G (2 * s + 1)) E.y (Y ^ (j : ℕ)) := fun j => by
    have hq : w913216 (2 * s + 1) (fun _ : Unit => Y) (Y ^ (j : ℕ)) := by
      refine ⟨X () ^ (j : ℕ), 1, w814784 (by have := j.2; omega) (w266155 (w721313 ()) _), ?_,
        by simp, by simp⟩
      rw [← C_1]; exact w191211 1 Nat.one_le_two_pow
    exact (w890316 E (2 * s + 1) Unit).1 (fun _ => Y) _ (fun _ => w502759) hq
  have w917250 : s + 1 ≤ G (2 * s + 1) := (show s + 1 ≤ 2 * s + 1 by omega).trans (hG.v269580 _).le
  have hg1 : G (2 * s + 1) ≤ G^[3] (s + 1) := hG.v073861 (by omega)
  have hθ : E.w889322 (G (2 * s + 1)) (fun j : Fin (F.map (w287444 E)).natDegree => Y ^ (j : ℕ)) :=
    ⟨by omega, by rw [Fintype.card_fin]; omega, w189856⟩
  have hy : E.w889322 (G (2 * s + 1)) E.y :=
    ⟨by omega, by omega, fun i => w077248 (by omega) (w385598 E.y i)⟩
  have hgen : gen (w534667 E) = gen E.y := by
    show IntermediateField.adjoin ℚ (Set.range (E.y ∘ (equivFin E.τ).symm)) = _
    rw [(equivFin E.τ).symm.surjective.range_comp]
  have hmem : ∀ l, x l ∈ Submodule.span (gen E.y) (Set.range fun j : Fin (F.map (w287444 E)).natDegree => Y ^ (j : ℕ)) := fun l => by
    have hx' : x l = ∑ j, (aeval E.y Res)⁻¹ * aeval (w534667 E) (c l j) * Y ^ (j : ℕ) := by
      have h0 : x l = (aeval E.y Res)⁻¹ * (aeval E.y Res * x l) := by
        rw [← mul_assoc, inv_mul_cancel₀ hRK, one_mul]
      rw [h0, hc l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have w660186 : (aeval E.y Res)⁻¹ * aeval (w534667 E) (c l j) ∈ gen E.y := by
      rw [← hgen, ← w574969]
      exact mul_mem (inv_mem (w880652 _ _)) (w880652 _ _)
    exact Submodule.smul_mem _ (⟨_, w660186⟩ : gen E.y) (Submodule.subset_span ⟨j, rfl⟩)
  have w734129 := fun l => w117881 hG w951566 w362630 E (G (2 * s + 1)) _ Y (x l) hθ hy
    (w077248 (by omega) (hx l).2.2) (hmem l)
  choose a p q hxa hpq using w734129
  have hden : ∀ l j, ∃ w597550 : ℕ, w597550 ≠ 0 ∧ ∃ w684624 : MvPolynomial (Fin (card E.τ)) ℤ,
      map (algebraMap ℤ ℚ) w684624 = (w597550 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => w155973 _
  choose w597550 hnc w684624 hcz using hden
  have w835840 : ∀ l j, aeval (w534667 E) (w684624 l j) = w597550 l j * aeval (w534667 E) (c l j) := fun l j => by
    rw [← aeval_map_algebraMap ℚ, hcz, map_mul, map_natCast]
  have huniq : ∀ l j, aeval E.y Res * a l j = aeval (w534667 E) (c l j) := by
    intro l
    have h := w156756 (w534667 E) (F.map (w287444 E)) (w115941.map _) Y (w285758 hF)
      (fun j => aeval E.y Res * a l j - aeval (w534667 E) (c l j))
      (fun j => C ((w597550 l j : ℕ) : ℤ) * (w287444 E Res * w287444 E (p l j)) - w287444 E (q l j) * w684624 l j)
      (fun j => C ((w597550 l j : ℕ) : ℤ) * w287444 E (q l j))
      (fun j => by
        rw [map_mul, aeval_C, w519816]
        exact mul_ne_zero (by simpa using hnc l j) (hpq l j).2.2.2.1)
      (fun j => by
        have e1 : aeval (w534667 E) (C ((w597550 l j : ℕ) : ℤ) * w287444 E (q l j)) = (w597550 l j : E.K) * aeval E.y (q l j) := by
          rw [map_mul, aeval_C, w519816]; simp
        have e2 : aeval (w534667 E) (C ((w597550 l j : ℕ) : ℤ) * (w287444 E Res * w287444 E (p l j)) - w287444 E (q l j) * w684624 l j) =
            (w597550 l j : E.K) * (aeval E.y Res * aeval E.y (p l j)) -
              aeval E.y (q l j) * ((w597550 l j : E.K) * aeval (w534667 E) (c l j)) := by
          rw [map_sub, map_mul, map_mul, map_mul, aeval_C, w519816, w519816, w519816, w835840]
          simp
        rw [e1, e2, ← (hpq l j).2.2.2.2]
        ring)
      (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hc l, show ∑ j, aeval E.y Res * a l j * Y ^ (j : ℕ) = aeval E.y Res * ∑ j, a l j * Y ^ (j : ℕ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, ← hxa l, sub_self])
    exact fun j => sub_eq_zero.mp (h j)
  have hrel : ∀ l j, map (algebraMap ℤ ℚ) (w287444 E (q l j)) * c l j =
      map (algebraMap ℤ ℚ) (w287444 E Res * w287444 E (p l j)) := fun l j => hindep (by
    simp only [map_mul, aeval_map_algebraMap, w519816, ← huniq l j, ← (hpq l j).2.2.2.2]
    ring)
  have w685657 : ∀ l j, ∃ w441143 : ℕ, 0 < w441143 ∧ w441143 ≤ 2 ^ G (G (G (2 * s + 1))) ∧
      ∃ d : MvPolynomial (Fin (card E.τ)) ℤ, map (algebraMap ℤ ℚ) d = (w441143 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => by
      have w363424 : w287444 E (q l j) ≠ 0 := fun h => (hpq l j).2.2.2.1 (by rw [← w519816, h, map_zero])
      obtain ⟨m0, hm0⟩ := exists_coeff_ne_zero w363424
      obtain ⟨w441143, w347197, w965295, d, hd⟩ := w820064 _ _ (c l j) (hrel l j) hm0
      refine ⟨w441143, w347197, w965295.trans ?_, d, hd⟩
      exact (Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_support_iff.mpr hm0)).trans
        (w903527 _ (hpq l j).2.2.1).2
  choose w102596 w291209 w124015 d hd using w685657
  set N2 : ℕ := ∏ t : κ × Fin (F.map (w287444 E)).natDegree, w102596 t.1 t.2 with hN2
  have w831146 : 0 < N2 := Finset.prod_pos fun t _ => w291209 t.1 t.2
  set w007812 : κ → Fin (F.map (w287444 E)).natDegree → ℕ := fun l j => ∏ t ∈ Finset.univ.erase (l, j), w102596 t.1 t.2
  have w670159 : ∀ l j, N2 = w102596 l j * w007812 l j := fun l j =>
    (Finset.mul_prod_erase _ (fun t : κ × Fin (F.map (w287444 E)).natDegree => w102596 t.1 t.2) (Finset.mem_univ (l, j))).symm
  set D : κ → Fin (F.map (w287444 E)).natDegree → MvPolynomial (Fin (card E.τ)) ℤ := fun l j => C ((w966260 * w007812 l j : ℕ) : ℤ) * d l j with hD
  have w041014 : ∀ l j, aeval (w534667 E) (d l j) = w102596 l j * aeval (w534667 E) (c l j) := fun l j =>
    w923022 _ (hd l j)
  have w730030 : ∀ l j, aeval E.y (w603081 E (D l j)) = ((w966260 * N2 : ℕ) : E.K) * aeval (w534667 E) (c l j) := fun l j => by
    have e1 : aeval (w534667 E) (D l j) = ((w966260 * w007812 l j : ℕ) : E.K) * aeval (w534667 E) (d l j) := by
      simp only [hD]
      rw [map_mul, aeval_C]
      simp
    rw [w519284, e1, w041014, w670159 l j]
    push_cast
    ring
  have w061437 : w966260 ≤ G^[9] (s + 1) := w735389
  have w826382 : ∀ l j, w102596 l j ≤ G^[6] (s + 1) := fun l j =>
    (w124015 l j).trans (hG.w089393 (hG.v073861 (hG.v073861 hg1)))
  have w332771 : card (κ × Fin (F.map (w287444 E)).natDegree) ≤ G^[6] (s + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.v904578 (i := 0) (show card κ ≤ s + 1 by omega) (show (F.map (w287444 E)).natDegree ≤ s + 1 by omega))
      (by norm_num)
  have w694676 : 0 < G^[6] (s + 1) := lt_of_lt_of_le (Nat.succ_pos s) (hG.w016201 6 _)
  have w900372 : N2 ≤ G^[7] (s + 1) := by
    have h1 : N2 ≤ G^[6] (s + 1) ^ card (κ × Fin (F.map (w287444 E)).natDegree) := by
      rw [hN2]
      have := Finset.prod_le_pow_card Finset.univ (fun t : κ × Fin (F.map (w287444 E)).natDegree => w102596 t.1 t.2) (G^[6] (s + 1))
        fun t _ => w826382 t.1 t.2
      simpa using this
    exact h1.trans ((Nat.pow_le_pow_right w694676 w332771).trans (hG.v049081 le_rfl le_rfl))
  have hN : w966260 * N2 ≤ G^[10] (s + 1) := hG.v904578 w061437 (hG.up w900372 (by norm_num))
  have w646132 : w966260 * N2 ≤ 2 ^ G^[10] (s + 1) := hN.trans Nat.lt_two_pow_self.le
  have w427644 : v992012 (8 * (s + 1) ^ 2) Res := by
    have h := (w009248 s F Y hτ w115941 w172889 hF).w245678
    rw [hdisc] at h
    have h2 := w903527 (equivFin E.τ).symm h
    rwa [show rename (equivFin E.τ).symm (w287444 E Res) = Res from w235477 Res] at h2
  have w826361 : ∀ l j, v992012 (G^[14] (s + 1)) (w603081 E (D l j)) := fun l j => by
    have w386718 : v992012 (G^[5] (s + 1)) (p l j) := w814784 (hG.v073861 (hG.v073861 hg1)) (hpq l j).2.1
    have w713750 : v992012 (G^[5] (s + 1)) (q l j) := w814784 (hG.v073861 (hG.v073861 hg1)) (hpq l j).2.2.1
    have w239411 : v992012 (G^[12] (s + 1)) (C ((w966260 * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      have h1 : v992012 (G^[10] (s + 1)) (C ((w966260 * N2 : ℕ) : ℤ) : MvPolynomial E.τ ℤ) :=
        w191211 _ (by rw [Int.natAbs_natCast]; exact w646132)
      have h2 := w248387 h1 (w248387 w427644 w386718)
      refine w814784 ?_ h2
      have e1 : 8 * (s + 1) ^ 2 + G^[5] (s + 1) ≤ G^[11] (s + 1) :=
        hG.v707039 (hG.up w376869 (by norm_num)) (hG.up le_rfl (by norm_num))
      exact hG.v707039 (hG.up le_rfl (by norm_num)) e1
    have w573381 : aeval E.y (q l j) * aeval E.y (w603081 E (D l j)) =
        aeval E.y (C ((w966260 * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      rw [w730030, map_mul, map_mul, aeval_C, ← huniq l j, ← (hpq l j).2.2.2.2]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      ring
    have hquot : w913216 (G^[12] (s + 1)) E.y (aeval E.y (w603081 E (D l j))) :=
      ⟨_, _, w239411, w814784 (hG.up le_rfl (by norm_num)) w713750, (hpq l j).2.2.2.1, w573381⟩
    have w240261 := (w890316 E (G^[12] (s + 1)) E.τ).1 E.y _
      (fun i => w077248 ((show 1 ≤ s + 1 by omega).trans (hG.w016201 12 _)) (w385598 E.y i)) hquot
    have hb := w572634 E (G (G^[12] (s + 1))) (w603081 E (D l j))
      (hτ.trans ((Nat.le_succ s).trans ((hG.w016201 12 _).trans (hG.v269580 _).le))) w240261
    rwa [← Function.iterate_succ_apply' G 12, ← Function.iterate_succ_apply' G 13] at hb
  refine ⟨w966260 * N2, fun l => ∑ j, Polynomial.C (w603081 E (D l j)) * Polynomial.X ^ (j : ℕ),
    fun l => ((w352017 l).scaleRoots (C (N2 : ℤ))).map (w603081 E), Nat.mul_pos hN1 w831146, fin (k := 10) (by norm_num) hN,
    w447136, fun l => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact w979175 (fin (k := 14) (by norm_num) le_rfl) (w931181 _ (w826361 l)
      (hms.trans ((Nat.le_succ s).trans (hG.w016201 14 _))))
  · have hn : ∀ k ≤ (w352017 l).natDegree, N2 ^ k ≤ 2 ^ G^[10] (s + 1) := fun k hk =>
      ((Nat.pow_le_pow_right w831146 (hk.trans (w537358 l).2.1.1)).trans
        ((Nat.pow_le_pow_left (w900372.trans (hG.up le_rfl (by norm_num))) _).trans
          (hG.v049081 le_rfl le_rfl))).trans Nat.lt_two_pow_self.le
    have w890153 := w885075 (w352017 l) N2 (w537358 l).2.1 hn
    have hle : G^[9] (s + 1) + G^[10] (s + 1) ≤ G^[40] s :=
      fin (k := 11) (by norm_num) (hG.v707039 (hG.up le_rfl (by norm_num)) le_rfl)
    exact w979175 hle (w830596 _ w890153)
  · exact ((Polynomial.monic_scaleRoots_iff _).mpr (w537358 l).1).map _
  · simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w730030]
    rw [mul_assoc, hc l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [w150935]
    have h := Polynomial.scaleRoots_eval₂_eq_zero (aeval (w534667 E)).toRingHom (s := C (N2 : ℤ)) (w537358 l).2.2
    have e : ((w966260 * N2 : ℕ) : E.K) * x l = (aeval (w534667 E)).toRingHom (C (N2 : ℤ)) * ((w966260 : E.K) * x l) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show (algebraMap ℤ E.K) (N2 : ℤ) = (N2 : E.K) by simp]
      push_cast
      ring
    rw [e]
    exact h

end w439130.w611278.w960669.w795571.v612257
