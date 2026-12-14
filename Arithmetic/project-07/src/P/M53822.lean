module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

open MvPolynomial

namespace w613846

noncomputable def w560178 : w260135 ≃ₐ[ℚ] w260135 := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

theorem w970491 : w284285 w560178 = Prod.swap := by
  funext z
  simp [w284285, w560178, ev]
  rfl

theorem w522615 (f : w260135) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h : rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) f) = f := by
    rw [rename_rename]
    convert rename_id_apply f using 3
    funext i
    simp
  calc f.totalDegree = _ := by rw [h]
    _ ≤ _ := totalDegree_rename_le _ _

theorem w485670 (f : w260135) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  rwa [Equiv.swap_apply_right] at h

theorem w098320 {f : w260135} {S T : Set (ℚ × ℚ)} (h : S ⊆ T) : w098372 f T → w098372 f S := by
  rintro ⟨M, b, hM, hb⟩
  exact ⟨M, b, hM, fun z hz => hb z (h hz)⟩

theorem w252293 (hEven : w554255) {f : w260135} {lam μ : ℚ} {a : ℝ}
    {S : Set (ℚ × ℚ)} (hf : v256876 f lam μ) (w605702 : 0 < lam) (ha : 0 < a) (hk : v490912 f lam μ a = 1)
    (hS : w518530 (w447486 lam a) (· ⊆ S)) : ¬ w098372 f S := by
  obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
  intro hB
  have h := hEven f lam μ a κ c hf w605702 ha hκ hc (w098320 hsub hB)
  rw [hk] at h
  exact Nat.not_even_one h

theorem w085288 (hT : v652689) {f : w260135} {S : Set (ℚ × ℚ)}
    (h : w733592 (rename (Equiv.swap (0 : Fin 2) 1) f) (Prod.swap ⁻¹' S)) : w733592 f S := by
  have hp := w970491
  have h' := (hT w560178 f S (by rw [hp]; rfl)).2.2.2.2.2.1
  rw [hp] at h'
  exact h' h

theorem w681755 (hT : v652689) {f : w260135} {T : Set (ℚ × ℚ)}
    (h : w731249 (rename (Equiv.swap (0 : Fin 2) 1) f) T) : w731249 f (Prod.swap ⁻¹' T) := by
  have hp := w970491
  have h' := (hT w560178 f T (by rw [hp]; rfl)).2.2.2.2.2.2
  rw [hp, Set.image_swap_eq_preimage_swap] at h'
  exact h' (fun z => ⟨z.swap, rfl⟩) h

theorem w911057 (w099327 : w748615) {f : w260135} {n : ℕ} {μ r : ℚ} {S : Set (ℚ × ℚ)}
    (hf : v256876 f n μ) (hn : (0 : ℚ) < n) (hS : w518530 (w447486 n (r : ℝ)) (· ⊆ S))
    (h3 : 3 ≤ f.totalDegree) (w605702 : (n : ℚ) ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (IH : ∀ g : w260135, v256876 g n μ → (v859438 g n μ).natTrailingDegree = v490912 f n μ r → w739112 g n) :
    w518530 (w447486 n (r : ℝ)) (w731249 f) ∨ w733592 f S := by
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn
  refine w099327 f n μ r S hf hn1 hS h3 ?_ IH
  rcases w605702 with h | h
  · exact Or.inl (le_antisymm (by exact_mod_cast h) hn1)
  · exact Or.inr h

theorem w703762 (w080602 : w415724) (hT : v652689) (w099327 : w748615) (hSM : w082436)
    (hST : w286944) (hRS : w383386) {f : w260135} {q : ℕ} {μ r : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)}
    (hq : 2 ≤ q) (hr : a ^ q = r) (hf : v256876 f (1 / q) μ) (ha : 0 < a)
    (hk : 1 ≤ v490912 f (1 / q) μ a) (hS : w518530 (w447486 (1 / q) a) (· ⊆ S)) (h3 : 3 ≤ f.totalDegree)
    (h2 : 2 ≤ f.degreeOf 1)
    (IH : ∀ (g : w260135) (n : ℕ) (ν : ℚ), v256876 g n ν → 1 ≤ n →
      (v859438 g n ν).natTrailingDegree = v490912 f (1 / q) μ a →
      ((n : ℚ) = 1 / q ∨ v490912 f (1 / q) μ a < (v859438 f (1 / q) μ).natDegree) → w739112 g n) :
    w518530 (w447486 (1 / q) a) (w731249 f) ∨ w733592 f S := by
  have w190203 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have w605702 : (0 : ℚ) < 1 / q := by positivity
  have hinv : (1 : ℚ) / (1 / q) = q := one_div_one_div _
  have w354342 : (1 / (((1 : ℚ) / q : ℚ) : ℝ)) = q := by push_cast; exact one_div_one_div _
  have w432456 : a ^ (-(q : ℝ)) = ((r⁻¹ : ℚ) : ℝ) := by
    rw [Real.rpow_neg ha.le, Real.rpow_natCast, hr, Rat.cast_inv]
  have w967578 : (0 : ℝ) < ((r⁻¹ : ℚ) : ℝ) := by rw [← w432456]; positivity
  have w266882 : ((r⁻¹ : ℚ) : ℝ) ^ (-(1 / ((q : ℚ) : ℝ))) = a := by
    rw [← w432456, ← Real.rpow_mul ha.le, Rat.cast_natCast]
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [show -(q : ℝ) * -(1 / (q : ℝ)) = 1 by field_simp, Real.rpow_one]
  obtain ⟨w578022, w308635⟩ := hSM f (1 / q) μ a hf w605702 ha
  rw [hinv] at w578022 w308635
  rw [w354342, w432456] at w308635
  have hlt : v490912 f (1 / q) μ a < (v859438 f (1 / q) μ).natDegree := by
    have h := hRS f q μ a hf (by omega) ha
    calc v490912 f (1 / q) μ a < 2 * v490912 f (1 / q) μ a := by omega
      _ ≤ q * v490912 f (1 / q) μ a := Nat.mul_le_mul_right _ hq
      _ ≤ _ := h
  have hS' : w518530 (w447486 q ((r⁻¹ : ℚ) : ℝ)) (· ⊆ Prod.swap ⁻¹' S) := by
    obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
    obtain ⟨κ', c', hκ', hc', w117265⟩ := hST q _ κ c w190203 w967578 hκ
    rw [w266882] at w117265
    exact ⟨κ', c', hκ', hc', w117265.trans (Set.preimage_mono hsub)⟩
  have w977972 : 3 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree := by
    rw [w522615]; exact h3
  have h2' : 2 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 := by
    rw [w485670]; exact h2
  rcases w099327 _ q _ r⁻¹ (Prod.swap ⁻¹' S) w578022 (by omega) hS' w977972 (Or.inr h2')
      (fun g hg ht => IH g q _ hg (by omega) (ht.trans w308635) (Or.inr hlt)) with h | h
  · left
    obtain ⟨κ, c, hκ, hc, w217862⟩ := h
    obtain ⟨κ', c', hκ', hc', hsub⟩ := hST (1 / q) a κ c w605702 ha hκ
    rw [hinv, w354342, w432456] at hsub
    exact ⟨κ', c', hκ', hc', (w080602 f).1 _ _ hsub (w681755 hT w217862)⟩
  · exact Or.inr (w085288 hT h)

end w613846

open w613846 in
theorem w039692 : w330523 := by
  intro w080602 hT hEven w023140 w099327 hSM hST hRS f lam μ a S hf w605702 ha hk hS h3 h2 w585435 IH
  by_cases hA : lam.den = 1 ∧ ∃ r : ℚ, a = r
  · obtain ⟨hden, r, rfl⟩ := hA
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, lam = n := by
      refine ⟨lam.num.toNat, ?_⟩
      have h1 := (Rat.den_eq_one_iff lam).mp hden
      have h2 : (lam.num.toNat : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_pos.mpr w605702).le
      rw [← Int.cast_natCast, h2, h1]
    exact w911057 w099327 hf w605702 hS h3 w585435
      (fun g hg ht => IH g n μ hg (Nat.cast_pos.mp w605702) ht (Or.inl rfl))
  by_cases hB : lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r
  · obtain ⟨hnum, r, hr⟩ := hB
    have w423175 : 2 ≤ lam.den := by
      by_contra hlt
      have h1 : lam.den = 1 := by have := lam.den_pos; omega
      exact hA ⟨h1, r, by rw [h1, pow_one] at hr; exact hr⟩
    have hlq : lam = 1 / (lam.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den lam]
      rw [hnum, Int.cast_one]
    generalize lam.den = q at w423175 hr hlq
    subst hlq
    exact w703762 w080602 hT w099327 hSM hST hRS w423175 hr hf ha hk hS h3 h2 IH
  rcases w023140 f lam μ a hf w605702 ha hk hA hB with h | h | ⟨hq, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hq, w252293 hEven hf w605702 ha h1 hS⟩))

end w439130.v648205.w626428
