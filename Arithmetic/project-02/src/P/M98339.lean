import P.M74189
import P.M16830
import P.M62274

noncomputable section
namespace w439130.w618655
open w902588 w872023
open scoped NNReal Classical IntermediateField

theorem w858122 : w141053 := by
  intro w473844 w245618 w714355 L Ω _ _ _ τ hB r x w372514 hlt
  have w878357 := w245618.mean L Ω τ hB
  haveI := hB.char
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap L Ω).injective).1 hB.char
  obtain ⟨N, -, w254376, -⟩ := w878357.level w087351 ((Finset.range (2 * r)).image x)
  have hmem : ∀ i, i < 2 * r → x i ∈ N.1 := fun i hi =>
    w254376 _ (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
  have w747488 : τ ∈ N.1 := N.1.algebraMap_mem ⟨τ, IntermediateField.mem_adjoin_simple_self L τ⟩
  obtain ⟨w459568, π, -, -, w472461, w850081, -⟩ := w878357.w683356 N
  haveI := w459568
  obtain ⟨w114542, hsN⟩ : ∃ w114542 : Fin r → N.1, ∀ i, (w114542 i : Ω) = x (2 * (i : ℕ)) :=
    ⟨fun i => ⟨x (2 * (i : ℕ)), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨w975862, w187204⟩ : ∃ w975862 : Fin r → N.1, ∀ i, (w975862 i : Ω) = x (2 * (i : ℕ) + 1) :=
    ⟨fun i => ⟨x (2 * (i : ℕ) + 1), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨w588336, w680308⟩ : ∃ w588336 : N.1, (w588336 : Ω) = τ := ⟨⟨τ, w747488⟩, rfl⟩
  have w551961 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have w998967 : w588336 ≠ 0 := fun h => w551961 (by rw [← w680308, h]; rfl)
  have hs : ∃ i, w114542 i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := w372514.1
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hsN ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  have ht : ∃ i, w975862 i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := w372514.2
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := w187204 ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  obtain ⟨w878712, hDs⟩ : ∃ D : v211053 L N.1, ∀ P, D P = w262051 w114542 hs P :=
    ⟨Finsupp.ofSupportFinite _ (w233878 (k := L) w473844 w114542 hs), fun P => rfl⟩
  obtain ⟨w063846, w378312⟩ : ∃ D : v211053 L N.1, ∀ P, D P = w262051 w975862 ht P :=
    ⟨Finsupp.ofSupportFinite _ (w233878 (k := L) w473844 w975862 ht), fun P => rfl⟩
  have hpτ : (Function.support fun P : w877358 L N.1 => max 0 (-P.v121985 w588336)).Finite :=
    (w473844.w907986 L N.1 w588336 w998967).subset fun P hP h0 => hP (by simp [h0])
  obtain ⟨w488899, w261715⟩ : ∃ D : v211053 L N.1, ∀ P, D P = max 0 (-P.v121985 w588336) :=
    ⟨Finsupp.ofSupportFinite _ hpτ, fun P => rfl⟩
  have hfr : (0 : ℝ) < Module.finrank L⟮τ⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hlm : ∀ (a : Fin r → N.1) (h : ∃ i, a i ≠ 0) (D : v211053 L N.1), (∀ P, D P = w262051 a h P) →
      v858588 L τ (fun i => (a i : Ω)) = (D.v957260 : ℝ) / Module.finrank L⟮τ⟯ N.1 := by
    intro a h D hD
    obtain ⟨ψ, hψ, hψs⟩ := w116329 D
    have e : (fun b : w267866 L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = fun b => ψ (π b) * b.v791575 N :=
      funext fun b => by rw [hψ, hD]; exact w120716 w878357 N π w472461 a h b
    show v463997 (fun b : w267866 L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = _
    rw [e, (w850081 ψ).2, hψs]
    rfl
  have w410163 : (fun i : Fin r => x (2 * (i : ℕ))) = fun i => (w114542 i : Ω) := funext fun i => (hsN i).symm
  have w368920 : (fun i : Fin r => x (2 * (i : ℕ) + 1)) = fun i => (w975862 i : Ω) := funext fun i => (w187204 i).symm
  rw [w410163, w368920, hlm w114542 hs w878712 hDs, hlm w975862 ht w063846 w378312] at hlt
  have w795580 : w878712.v957260 < w063846.v957260 := by
    have := (div_lt_div_iff_of_pos_right hfr).1 hlt
    exact_mod_cast this
  obtain ⟨n, hn1, hn'⟩ : ∃ n : ℕ, 1 ≤ n ∧ w488899.v957260 + 2 * (w236986 L N.1 : ℤ) + 3 ≤ (n : ℤ) :=
    ⟨(w488899.v957260 + 2 * (w236986 L N.1 : ℤ) + 2).toNat + 1, by omega, by
      have := Int.self_le_toNat (w488899.v957260 + 2 * (w236986 L N.1 : ℤ) + 2); push_cast; linarith⟩
  obtain ⟨E, hE⟩ : ∃ E : v211053 L N.1, ∀ P, E P = n * w063846 P - n * w878712 P - w488899 P :=
    ⟨n • w063846 - n • w878712 - w488899, fun P => by simp⟩
  have w744559 : E.v957260 = n * w063846.v957260 - n * w878712.v957260 - w488899.v957260 := by
    unfold v211053.v957260
    have hsub : ∀ D ∈ [E, w063846, w878712, w488899], D.support ⊆ w878712.support ∪ w063846.support ∪ w488899.support ∪ E.support := by
      intro D hD P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [hP]
    rw [w975539 E (hsub E (by simp)), w975539 w063846 (hsub w063846 (by simp)), w975539 w878712 (hsub w878712 (by simp)),
      w975539 w488899 (hsub w488899 (by simp))]
    simp only [hE, Finset.sum_sub_distrib, Finset.mul_sum]
  have w027008 : 2 * (w236986 L N.1 : ℤ) + 3 ≤ E.v957260 := by
    rw [w744559]
    have h1 : w878712.v957260 + 1 ≤ w063846.v957260 := w795580
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.2 h1)]
  have w114902 := w473844.w556807 L N.1 E (by linarith)
  have w713276 : w169090 L E ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at w114902
    push_cast at w114902
    linarith
  obtain ⟨f, w035850, w029106⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  have hfo := (w473844.w335429 L N.1 E f).1 w035850
  have hint : ∀ (l i : Fin r) (e : ℕ), e ≤ 1 → x (2 * (l : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (l : ℕ) + 1)))
        ((f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n) := by
    intro l i e he w326185
    have htl' : w975862 l ≠ 0 := fun h0 => w326185 (by rw [← w187204 l, h0]; rfl)
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset,
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hy : algebraMap N.1 Ω (f * w114542 i ^ n * w588336 ^ e / w975862 l ^ n) =
        (f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow]
      show (f : Ω) * (w114542 i : Ω) ^ n * (w588336 : Ω) ^ e / (w975862 l : Ω) ^ n = _
      rw [hsN i, w187204 l, w680308]
    rw [← hy]
    show algebraMap N.1 Ω (f * w114542 i ^ n * w588336 ^ e / w975862 l ^ n) ∈ V
    rw [← ValuationSubring.mem_comap]
    by_cases hW : V.comap (algebraMap N.1 Ω) = ⊤
    · rw [hW]
      exact ValuationSubring.mem_top _
    have hk : ∀ c : L, algebraMap L N.1 c ∈ V.comap (algebraMap N.1 Ω) := fun c => by
      rw [ValuationSubring.mem_comap]
      have e : algebraMap N.1 Ω (algebraMap L N.1 c) = algebraMap L Ω c := rfl
      rw [e]
      exact hV (Or.inl ⟨c, rfl⟩)
    let P : w877358 L N.1 := ⟨V.comap (algebraMap N.1 Ω), hk, hW⟩
    show f * w114542 i ^ n * w588336 ^ e / w975862 l ^ n ∈ P.R
    rw [w473844.w130204 L N.1 P]
    unfold w877358.v494659
    by_cases hsi : w114542 i = 0
    · left
      rw [hsi, zero_pow (by omega), mul_zero, zero_mul, zero_div]
    right
    have w775088 : ∀ j, w975862 j ≠ 0 → P.v121985 (w975862 l) ≤ P.v121985 (w975862 j) := by
      intro j hj
      have w142592 : w975862 j / w975862 l ∈ P.R := by
        show w975862 j / w975862 l ∈ V.comap (algebraMap N.1 Ω)
        rw [ValuationSubring.mem_comap, map_div₀]
        have := hV (Or.inr ⟨j, rfl⟩)
        beta_reduce at this
        show (w975862 j : Ω) / (w975862 l : Ω) ∈ V
        rw [w187204 j, w187204 l]
        exact this
      have w112245 := (w473844.w130204 L N.1 P _).1 w142592
      unfold w877358.v494659 at w112245
      rcases w112245 with h0 | h0
      · exact absurd h0 (div_ne_zero hj htl')
      · rw [w620740 w473844 P hj htl'] at h0
        linarith
    have w596599 : f * w114542 i ^ n ≠ 0 := mul_ne_zero w029106 (pow_ne_zero _ hsi)
    have hnum : f * w114542 i ^ n * w588336 ^ e ≠ 0 := mul_ne_zero w596599 (pow_ne_zero _ w998967)
    rw [w620740 w473844 P hnum (pow_ne_zero _ htl'), v232594 w473844 P w596599 (pow_ne_zero _ w998967),
      v232594 w473844 P w029106 (pow_ne_zero _ hsi), v182947 w473844 P hsi, v182947 w473844 P w998967, v182947 w473844 P htl']
    have h1 := hfo P
    unfold w877358.v494659 at h1
    rcases h1 with h1 | h1
    · exact absurd h1 w029106
    rw [hE, hDs, w378312, w261715] at h1
    have h2 := w749327 w114542 hs P hsi
    have h3 : w262051 w975862 ht P ≤ -P.v121985 (w975862 l) := w066319 w975862 ht P fun j hj => by
      have := w775088 j hj
      linarith
    have h4 : 0 ≤ max 0 (-P.v121985 w588336) + (e : ℤ) * P.v121985 w588336 := by
      have hm1 := le_max_left (0 : ℤ) (-P.v121985 w588336)
      have w304552 := le_max_right (0 : ℤ) (-P.v121985 w588336)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
    have h5 : (0 : ℤ) ≤ n * (w262051 w114542 hs P + P.v121985 (w114542 i)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have w911673 : (0 : ℤ) ≤ n * (-P.v121985 (w975862 l) - w262051 w975862 ht P) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hG : ∀ T : Fin r × Fin r × Fin 2, ∃ G : List L, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (T.1 : ℕ) + 1)))
        ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n) := by
    intro T
    by_cases w326185 : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨[], fun h => absurd w326185 h⟩
    · obtain ⟨G, hG⟩ := w397740 _ (hint T.1 T.2.1 T.2.2 (by have := T.2.2.2; omega) w326185)
      exact ⟨G, fun _ => hG⟩
  choose G w498175 using hG
  obtain ⟨w991687, w811078⟩ : ∃ w991687 : List L, ∀ T, ∀ a ∈ G T, a ∈ w991687 :=
    ⟨(Finset.univ : Finset (Fin r × Fin r × Fin 2)).toList.flatMap G, fun T a ha =>
      List.mem_flatMap.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ _), ha⟩⟩
  have w005232 : ∀ l : ℕ, Subring.closure ((algebraMap L Ω) '' {a | a ∈ w991687} ∪
      Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * l + 1)) ≤
      (Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (w991687.getD i 0)) (u / 2)
        else v036057 r x u / x (2 * l + 1))).toSubring := by
    intro l
    rw [Subring.closure_le]
    rintro w (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      refine Algebra.subset_adjoin ⟨2 * k, ?_⟩
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp [h1, h2, List.getElem?_eq_getElem hk, hka]
    · refine Algebra.subset_adjoin ⟨2 * (j : ℕ) + 1, ?_⟩
      have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * r := by have := j.2; omega
      simp [h1, v036057, h2]
  have w632393 : ∀ T : Fin r × Fin r × Fin 2, ∃ M : ℕ, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      v692232 M ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n)
        (fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (w991687.getD i 0)) (u / 2)
          else v036057 r x u / x (2 * (T.1 : ℕ) + 1)) := by
    intro T
    by_cases w326185 : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨0, fun h => absurd w326185 h⟩
    have h2 := v631924 (R₂ := Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then
        (fun i => algebraMap L Ω (w991687.getD i 0)) (u / 2) else v036057 r x u / x (2 * (T.1 : ℕ) + 1)))
      Subtype.val_injective (fun a => ⟨⟨a.1, w005232 _ (w277170 _ (w811078 T) a.2)⟩, rfl⟩) (w498175 T w326185)
    obtain ⟨M, hM⟩ := (w714355.ex _ _).1 h2
    exact ⟨M, fun _ => hM⟩
  choose M hM using w632393
  refine ⟨n, Finset.univ.sup M, fun i => w991687.getD i 0, ?_⟩
  unfold v169189
  refine ⟨(f : Ω), fun h0 => w029106 (Subtype.ext h0), fun l hl i hi e he => ?_⟩
  by_cases w326185 : x (2 * l + 1) = 0
  · exact Or.inl w326185
  · exact Or.inr (w714355.mono (Finset.le_sup (Finset.mem_univ ((⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) :
      Fin r × Fin r × Fin 2))) (hM (⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) w326185))

end w439130.w618655
