module
public import P.M62262
import P.M99787
import P.M71202
import P.M67440

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain w351061 w439130.V.w618655 w804548

private theorem w265523 {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

private theorem w908498 {k C E : ℕ} (hk : 2 * (C + E + 2) ≤ k) :
    E * (k + C + 1) < 2 ^ k := by
  refine lt_of_lt_of_le ?_ (w265523 (by omega))
  nlinarith [Nat.mul_le_mul (show 2 * E ≤ k by omega) (show 2 * (k + C + 1) ≤ 3 * k by omega)]

private theorem w200403 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    10 + G g + 2 * (G g + (G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) + 2) ≤ G' g := by
  have hG := h.1
  have w754179 : 10 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have h1 : g + 10 ≤ G^[3] g := hG.v707039 (hG.w016201 2 g) w754179
  have h2 : G (g + 10) ≤ G^[4] g := hG.v073861 h1
  have h3 : G (G (g + 10)) ≤ G^[5] g := hG.v073861 h2
  have h4 : G (g + 10) ≤ G^[5] g := hG.up h2 (by norm_num)
  have h5 : G g ≤ G^[5] g := hG.up (hG.v073861 (hG.w016201 0 g)) (by norm_num)
  have w911673 : g ≤ G^[5] g := hG.w016201 5 g
  have h7 : 1 ≤ G^[5] g := hG.up (le_trans (by norm_num) (hG.w397981 g)) (by norm_num)
  have w376869 : 37 ≤ G^[6] g := hG.up (le_trans (by norm_num) (hG.w397981 g)) (by norm_num)
  have w004267 : 37 * (G^[5] g * G^[5] g) ≤ G^[7] g := hG.v904578 w376869 (hG.v904578 le_rfl le_rfl)
  refine h.le (i := 7) (le_trans ?_ w004267) (by norm_num)
  nlinarith [Nat.mul_le_mul h4 h4]

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem w212094 {x : Fin 2 → F} (hx : x 1 = 0) : w433031 x = 0 := by
  have hx' : x = ![x 0, 0] := by
    ext j
    fin_cases j <;> simp [hx]
  rw [w433031, hx', Height.logHeight_cons_cons_zero, Height.logHeight_eq_zero_of_subsingleton,
    zero_div]

private theorem w233077 {P : Polynomial F} {a : F}
    (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 →
      v.valuation F (P.eval a) < 1 → v ∈ U) :
    w576438 P a ≤ w698540 U := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}.Finite :=
    U.finite_toSet.subset fun v w573381 => hU v w573381.1 w573381.2
  rw [w576438, w698540]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
    v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v w573381 => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  rw [Set.Finite.mem_toFinset] at w573381
  exact hU v w573381.1 w573381.2

private theorem w406849 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : w472901 v β (c • x) ↔ w472901 v β x := by
  have w573381 : 0 < v.valuation F c := (Valuation.pos_iff _).2 hc
  simp only [w472901, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, Valuation.map_mul,
    Valuation.map_mul]
  exact mul_lt_mul_iff_right₀ w573381

omit [NumberField F] in
private theorem w005677 {x : Fin 2 → F} (hx : x 1 ≠ 0) : x = x 1 • ![v449027 x, 1] := by
  ext j
  fin_cases j
  · simp only [v449027, Pi.smul_apply, smul_eq_mul]
    rw [eq_comm, mul_comm]
    exact div_mul_cancel₀ (x 0) hx
  · simp

end Field

theorem w994588 : w691722 := by
  intro G G' hL hRoot w386925 w736724 w134926 w855251 g F _ _ hF w589554 d f α β hd hf hβ hα0 hα
    w965006 n hn
  classical
  have hG := hL.1
  obtain ⟨i, hi, P, w795580, hP⟩ := w736724 F d f β hd w965006
  have hf' : w163568 (g + 10) f := ⟨hf.1.trans (by omega), fun e => (hf.2 e).mono (by omega)⟩
  have hβ' : ht β ≤ ((g + 10 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega : g ≤ g + 10))
  obtain ⟨hPb, S, hS, w970961⟩ := w855251 (g + 10) F d f β i P (by omega) hf' hβ' (by omega) hP
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1) := ⟨_, rfl⟩
  have hbound := w200403 hL g
  rw [← hE] at hbound
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + G g := ⟨N - G g, by omega⟩
  have hk : 2 * (G g + E + 2) ≤ k := by omega
  obtain ⟨hsum, w846333⟩ := w134926 g F d f α hF hd hf hα0 hα (k + G g)
  set x := f.v718188 α (k + G g) with hx
  have hxk : (2 : ℝ) ^ k ≤ w433031 x := by simpa using w846333 (by omega)
  have w619423 : ((E * (k + G g + 1) : ℕ) : ℝ) < w433031 x :=
    lt_of_lt_of_le (by exact_mod_cast w908498 hk) hxk
  have w530810 : (G g + g + 1) * (k + G g) + (G (g + 10) + G (G (g + 10)) +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) ≤ E * (k + G g + 1) := by
    rw [mul_add_one E (k + G g)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have w155519 : ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) + (G (g + 10) + G (G (g + 10)) +
      (2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1)) ≤ ((E * (k + G g + 1) : ℕ) : ℝ) := by
    exact_mod_cast w530810
  have hpos : 0 ≤ ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) := by positivity
  have hx1 : x 1 ≠ 0 := fun h => by
    rw [w212094 h] at w619423
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    nlinarith
  set a := v449027 x
  have w820797 : ht a = w433031 x := w432796 F x hx1
  have hPa : P.eval a ≠ 0 := fun h => by
    have hle := hRoot F F P (G (g + 10)) (G (g + 10)) a hP.1.ne_zero hPb.1 hPb.2
      (by simpa [Polynomial.aeval_def] using h)
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    linarith
  have hg2 : g ≤ G (g + 10) := (by omega : g ≤ g + 10).trans (hG.v269580 (g + 10)).le
  have w432456 := (w589554 (G (g + 10)) P hg2 hPb hP.2.1 a hPa).1
  have w237745 : (2 : ℝ) ≤ P.natDegree - 3 := by
    have : (5 : ℝ) ≤ P.natDegree := by exact_mod_cast w795580
    linarith
  have w833937 : 2 * w433031 x - G (G (g + 10)) ≤ w576438 P a := by
    have := mul_le_mul_of_nonneg_right w237745 ((w552000 a).trans_eq w820797)
    rw [w820797] at w432456
    linarith
  obtain ⟨T, hT, w933533⟩ := w386925 F (f.v718188 α) β (k + G g)
  obtain ⟨v, hva, w940719, w488589⟩ : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 ∧
      v.valuation F (P.eval a) < 1 ∧ v ∉ S ∪ T := by
    by_contra! hno
    have h1 := (w233077 (S ∪ T) hno).trans (w079263 S T)
    have w621846 : ((k + G g : ℕ) : ℝ) * (ht β + 1) ≤ ((k + G g : ℕ) : ℝ) * (g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have : 0 ≤ 2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1 := by positivity
    push_cast at w619423 w155519 hT w621846 hsum
    linarith
  rw [Finset.mem_union, not_or] at w488589
  have hx' : x = x 1 • ![a, 1] := w005677 hx1
  have hshift : ∀ s, f.v718188 α (k + G g + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := fun s => by
    rw [← w736151, ← hx']
    simp only [hx, v718188]
    rw [Nat.add_comm _ s, Function.iterate_add_apply]
  obtain ⟨w562577, w039473⟩ := w970961 v w488589.1 a hva w940719
  refine ⟨v, by rw [hshift, w406849 (pow_ne_zero _ hx1)]; exact w562577, fun m hm w713276 => ?_⟩
  rcases lt_or_ge m (k + G g) with hmN | hmN
  · exact w933533 v w488589.2 m hmN w713276
  · obtain ⟨s, rfl⟩ : ∃ s, m = k + G g + s := ⟨m - (k + G g), by omega⟩
    rw [hshift, w406849 (pow_ne_zero _ hx1)]
    exact w039473 s (by omega)

end w387988.w206840
