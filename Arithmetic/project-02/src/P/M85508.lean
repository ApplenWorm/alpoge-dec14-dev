import P.M14390

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace w988227

variable {F : Type} [Field F] [NumberField F]

theorem w992332 {r : ℕ} (f : v943885 r) {m δ y u w w774227 w210038 : ℕ} (w604799 : w077896 f m δ y) (o : Fin 6 → ℝ)
    (ho : o = ![((u + m : ℕ) : ℝ), (u : ℝ), (w : ℝ), ((f.e * y : ℕ) : ℝ), (w774227 : ℝ), ((δ + 1 : ℕ) : ℝ)])
    (habc : 2 * u + m ≤ w210038) (w443605 : 1 ≤ w210038) (w676816 : 3 * δ ≤ w210038)
    (hL : if f.shift then u + 1 ≤ w ∧ w ≤ u + δ + 1 ∧ w774227 + u = δ + w
      else w = u + m ∧ w774227 + f.k * y = δ + 1 + m) :
    f.w827823 o (o 0 + o 1 - w630835 f m δ y) ∧ ∑ s, o s ≤ 6 * (w210038 : ℝ) + 3 * (w630835 f m δ y : ℝ) := by
  subst ho
  obtain ⟨-, w681325, -, w800729⟩ := w604799
  unfold w630835
  cases hs : f.shift
  · simp only [hs, Bool.false_eq_true, if_false] at w800729 hL ⊢
    obtain ⟨rfl, hE⟩ := hL
    obtain ⟨Q, hQ⟩ : ∃ Q, f.k * y = Q := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, f.e * y = P := ⟨_, rfl⟩
    have hrel : (f.k : ℝ) * P = f.e * Q := by rw [← hP, ← hQ]; push_cast; ring
    rw [hQ] at w800729 hE ⊢
    rw [hP] at w681325 ⊢
    have hPl : (P : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have w076789 : (w774227 : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast (by omega : w774227 ≤ max P (δ + 1 + m - Q))
    have hd : ((δ : ℝ) + 1) ≤ P := by exact_mod_cast w681325
    have w745764 : (w774227 : ℝ) + Q = δ + 1 + m := by exact_mod_cast hE
    have w157207 : (2 * u + m : ℝ) ≤ w210038 := by exact_mod_cast habc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp [hs]
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination -(f.e : ℝ) * w745764 - hrel
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast at hPl w076789 ⊢
      refine ⟨by linarith, by linarith, by linarith, by simp [hs]⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      push_cast at hPl w076789 ⊢
      linarith
  · simp only [hs, if_true] at w800729 hL ⊢
    obtain ⟨rfl, he, hk, rfl⟩ := w800729
    obtain ⟨hw1, w503105, hE⟩ := hL
    have w121965 : (u : ℝ) + 1 ≤ w := by exact_mod_cast hw1
    have w238543 : (w : ℝ) ≤ u + δ + 1 := by exact_mod_cast w503105
    have w745764 : (w774227 : ℝ) + u = δ + w := by exact_mod_cast hE
    have w157207 : (2 * u : ℝ) ≤ w210038 := by exact_mod_cast (by omega : 2 * u ≤ w210038)
    have hfin : (3 * u + 2 * δ + 4 : ℝ) ≤ 6 * w210038 := by exact_mod_cast (by omega : 3 * u + 2 * δ + 4 ≤ 6 * w210038)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact ⟨by simp, by linarith, by simp [hs]⟩
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he, hk]
      push_cast
      linear_combination -((δ : ℝ) + 1) * w745764
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he]
      push_cast
      refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      rw [he]
      push_cast
      linarith

end w988227

open w988227 in
theorem w608503 : w988227 := by
  intro hR hT hL hP F _ _ x θ a b r f S m y hB hf hS
  obtain ⟨π, A, n, E, L, hπ, hn, hE, w262360, w842274, w671926, hrel, w597129, w392112, w669737, w975141, w041028, w387513, w864189, fn, w427552, w472461⟩ :=
    w612520 hR hT hL hP hB hf hS
  obtain ⟨w308160, w341381, w458740, w458174, hsum⟩ := w634556 hB f.v761929
  have hθ := v734543 hB
  have hw : f.v668546 = ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7] := by
    rcases f with f | f
    · rfl
    · simp at hf
  refine ⟨![π ^ f.e, E, n, 1, A], ?_⟩
  have hfst : aeval (w420708 a b ![π ^ f.e, E, n, 1, A]) f.v206528 = ![a, b, a + b] f.v761929 := by
    unfold v943885.v206528; generalize f.v761929 = j; fin_cases j <;> simp [w420708]
  have hsnd : aeval (w420708 a b ![π ^ f.e, E, n, 1, A]) f.snd = ![b, a, a] f.v761929 := by
    unfold v943885.snd; generalize f.v761929 = j; fin_cases j <;> simp [w420708]
  have w984976 : ∀ i, aeval (w420708 a b ![π ^ f.e, E, n, 1, A]) (f.w185648 i) = ![π ^ f.e, E, n, 1, A] i :=
    fun i => by simp [v943885.w185648, w420708]
  have hunit : aeval (w420708 a b ![π ^ f.e, E, n, 1, A]) f.v791575 = 1 := by
    unfold v943885.v791575; split_ifs <;> simp [w984976]
  have htop : aeval (w420708 a b ![π ^ f.e, E, n, 1, A]) f.top = L := by
    unfold v943885.top; rw [w842274]; split_ifs <;> simp [w984976, hfst, hsnd]
  have w365541 : ∀ s, aeval (w420708 a b ![π ^ f.e, E, n, 1, A]) (f.v489398 s) =
      ![![a, b, a + b] f.v761929, ![b, a, a] f.v761929, L, π ^ f.e, E, n] s := by
    intro s; fin_cases s <;> simp [v943885.v489398, hfst, hsnd, htop, w984976]
  have sY : w168457 (π ^ f.e) ≤ ((7 * f.e : ℕ) : ℝ) * θ := by
    calc w168457 (π ^ f.e) ≤ f.e * w168457 π := w200685 _ _
      _ ≤ f.e * (7 * θ) := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨⟨⟨by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hw]
    fin_cases i
    · exact ⟨w387513, sY⟩
    · exact ⟨w864189, w392112⟩
    · exact ⟨fn, w669737⟩
    · refine ⟨by simpa using (hR (𝓞 F) 2).1 1, ?_⟩
      simpa [w915336] using (by linarith : (0 : ℝ) ≤ 7 * θ)
    · exact ⟨w427552, by simpa using w975141⟩
  · simp only [v943885.v748800, map_sub, map_pow, map_mul, w984976, htop, hunit, hsnd]
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [sub_eq_zero, hrel]
    ring
  · intro s
    rw [w365541]
    fin_cases s
    · exact ⟨w308160, by simpa [v943885.w393435] using w458740⟩
    · exact ⟨w341381, by simpa [v943885.w393435] using w458174⟩
    · exact ⟨w262360, by simpa [v943885.w393435] using w041028⟩
    · refine ⟨pow_ne_zero _ hπ, ?_⟩
      simp only [v943885.w393435, hw]
      simpa using sY
    · refine ⟨hE, ?_⟩
      simp only [v943885.w393435, hw]
      simpa using w392112
    · refine ⟨hn, ?_⟩
      simp only [v943885.w393435, hw]
      simpa using w669737
  · intro v w573381
    obtain ⟨w518166, hm, w604799⟩ := hS v w573381
    obtain ⟨w026012, w867565, w980278⟩ := w472461 v w573381
    have hpo : w893233 f a b ![π ^ f.e, E, n, 1, A] v =
        ![((v121985 v (![b, a, a] f.v761929) + m v : ℕ) : ℝ), (v121985 v (![b, a, a] f.v761929) : ℝ), (v121985 v L : ℝ),
          ((f.e * y v : ℕ) : ℝ), (v121985 v E : ℝ), ((w563511 v + 1 : ℕ) : ℝ)] := by
      funext s
      unfold w893233
      rw [w365541]
      fin_cases s <;> simp [hm, v182947 v hπ, w026012, w867565]
    have w431630 : v121985 v n + v121985 v L = f.k * v121985 v π + (v121985 v E + v121985 v (![b, a, a] f.v761929)) := by
      have := congrArg (v121985 v) hrel
      rwa [v232594 v hn w262360, v232594 v (pow_ne_zero _ hπ) (mul_ne_zero hE w341381), v182947 v hπ,
        v232594 v hE w341381] at this
    have w443605 : 1 ≤ v121985 v (a * b * (a + b)) := (w029867 v hB.eq.2 1).1 (by rwa [pow_one])
    refine w992332 f w604799 _ hpo ?_ w443605 (w349762 hB v) ?_
    · have := hsum v
      rw [hm] at this
      omega
    · obtain ⟨-, -, -, w800729⟩ := w604799
      cases hs : f.shift
      · simp only [hs, Bool.false_eq_true, if_false] at w842274 w800729 ⊢
        subst w842274
        rw [hm, w026012, w867565] at w431630
        refine ⟨hm, ?_⟩
        generalize f.k * y v = Q at w431630 ⊢
        omega
      · simp only [hs, if_true] at w800729 ⊢
        obtain ⟨-, -, hk, hy⟩ := w800729
        rw [w026012, w867565, hk, hy] at w431630
        obtain ⟨h1, h2⟩ := w980278 hs
        exact ⟨h1, h2, by omega⟩

end w439130.Flat.v033979
