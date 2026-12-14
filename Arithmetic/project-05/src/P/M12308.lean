module
public import P.M62262

@[expose] public section

namespace w387988.w206840

open NumberField IsDedekindDomain Module w351061 w439130.V.w618655 w804548

variable {F : Type} [Field F] [NumberField F] {d : ℕ}

private theorem w947707 {g g' : ℕ} {f : w804548 F d} (h : w163568 g f)
    (hg : g ≤ g') : w163568 g' f :=
  ⟨h.1.trans hg, fun e => (h.2 e).mono hg⟩

private theorem w825207 (x : Fin 2 → F) : ht (v449027 x) = w433031 x := by
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [ht, w433031, v449027, Height.logHeight₁_div_eq_logHeight, hx]

private theorem w406849 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : w472901 v β (c • x) ↔ w472901 v β x := by
  simp only [w472901, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, map_mul, map_mul]
  exact mul_lt_mul_iff_right₀ ((Valuation.pos_iff _).2 hc)

private theorem w208109 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : w632935 v β (c • x) ↔ w632935 v β x := by
  simp only [w632935, w406849 hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem w480125 {P : Polynomial F} {a : F}
    {U : Finset (HeightOneSpectrum (𝓞 F))}
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
      (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) → v ∈ U) :
    w137493 P a ≤ w698540 U := by
  rw [w137493, w698540]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set A : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F a ≤ 1 ∧
    v.valuation F (P.eval a) < 1 ∧
    ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)}
  have hA : A ⊆ U := fun v w573381 => hU v w573381.1 w573381.2.1 w573381.2.2
  have hfin : A.Finite := U.finite_toSet.subset hA
  change ∑ᶠ v ∈ A, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [← finsum_mem_coe_finset, ← Set.union_sdiff_cancel hA,
    finsum_mem_union Set.disjoint_sdiff_right hfin (U.finite_toSet.sdiff)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_natCast_nonneg _)

private theorem w945391 {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

private theorem w125754 {C E N : ℕ} (hN : 3 * C + 2 * E + 4 ≤ N) :
    E * (N + 1) < 2 ^ (N - C) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + C := ⟨N - C, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk : 2 * (C + E + 2) ≤ k := by omega
  have := w945391 (show 4 ≤ k by omega)
  nlinarith

private theorem w200403 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g + 12 + 3 * G g + 2 * (G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1)) + 4 ≤ G' g := by
  have hG := hL.1
  have h₂ := hG.w397981 g
  have h₄ : 8 * g + 12 ≤ G^[4] g :=
    hG.v707039 (hG.v904578 (le_trans (by norm_num) h₂) (hG.w016201 2 g))
      (hG.up (le_trans (by norm_num) h₂) (by norm_num))
  have h₅ := hG.v073861 h₄
  have h₆ := hG.v073861 h₅
  set M := G^[6] g with hM
  have w998494 : g ≤ M := hG.w016201 6 g
  have w624850 : G g ≤ M := hG.up (hG.v073861 (i := 0) le_rfl) (by norm_num)
  have w036296 : 8 * g + 12 ≤ M := hG.up h₄ (by norm_num)
  have w572370 : G (8 * g + 12) ≤ M := hG.up h₅ (by norm_num)
  have w619423 : 1000 ≤ M := hG.up h₂ (by norm_num)
  have h₇ : M ^ 3 ≤ G^[7] g := hG.v049081 le_rfl (le_trans (by norm_num) w619423)
  refine hL.le (i := 7) (le_trans ?_ h₇) (by norm_num)
  have w728137 := Nat.mul_le_mul (Nat.add_le_add_right w572370 1) w572370
  nlinarith [Nat.mul_le_mul_right (M * M) w619423, Nat.mul_le_mul_right M w619423]

theorem w406075 : w465275 := by
  intro G G' hL w051453 w203611 w126156 w862524 w431747 hLP w483739 g F _ _ hF w935923 d f α β hd hf hβ hα0 hfin w266278
    n hn
  classical
  obtain ⟨i, hi, s, hs, w309297⟩ := w126156 F d f β hd w266278
  obtain ⟨P, Q, hsP, w378092, hPQ, hcop⟩ := w862524 F d f β i s (Finset.card_pos.1 (by omega)) w309297
  have hd₁ : 1 ≤ d := by omega
  have hig : i ≤ 8 * g + 12 := by have := hf.1; omega
  have hf₁ : w163568 (8 * g + 12) f := w947707 hf (by omega)
  have hβ₁ : ht β ≤ ((8 * g + 12 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega))
  obtain ⟨hPb, S₁, hS₁, w523915⟩ := hLP (8 * g + 12) F d f β i P hd₁ hf₁ hβ₁ hig w378092
  obtain ⟨S₂, hS₂, w034740⟩ := w483739 (8 * g + 12) F d f β i P Q hd₁ hf₁ hβ₁ hig w378092.1 hPQ hcop
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := ⟨_, rfl⟩
  have w285666 := w200403 hL g
  rw [← hE] at w285666
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  have w415848 : 3 * G g + 2 * E + 4 ≤ N := by omega
  have hlt : (E : ℝ) * (N + 1) < 2 ^ (N - G g) := by exact_mod_cast w125754 w415848
  obtain ⟨hsum, w846333⟩ := w431747 g F d f α hF hd hf hα0 hfin N
  obtain ⟨T, hT, w933533⟩ := w203611 F (f.v718188 α) β N
  obtain ⟨x, hx⟩ : ∃ x, f.v718188 α N = x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v449027 x = a := ⟨_, rfl⟩
  have hxa : w433031 x = ht a := by rw [← ha, w825207]
  have hh : (2 : ℝ) ^ (N - G g) ≤ ht a := hxa ▸ hx ▸ w846333 (by omega)
  have w636585 : (E : ℝ) = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := by exact_mod_cast hE
  have hN₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  have w515585 : (E : ℝ) < ht a := by nlinarith [(Nat.cast_nonneg (α := ℝ) E)]
  have hx₁ : x 1 ≠ 0 := by
    intro h0
    have : ht a = 0 := by simp [← ha, v449027, h0, ht]
    have := (Nat.cast_nonneg (α := ℝ) E)
    linarith
  have hPa : P.eval a ≠ 0 := by
    intro h0
    have w432456 := w051453 F F P P.natDegree (G (8 * g + 12)) a w378092.1.ne_zero le_rfl hPb.2
      (by rwa [Polynomial.coe_aeval_eq_eval])
    have w795580 : (P.natDegree : ℝ) ≤ G (8 * g + 12) := by exact_mod_cast hPb.1
    have hG₀ := Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))), Nat.cast_nonneg (α := ℝ) (G g),
      Nat.cast_nonneg (α := ℝ) g]
  have w725415 : 2 * ht a - G (G (8 * g + 12)) ≤ w137493 P a := by
    have hg₂ : g ≤ G (8 * g + 12) := le_trans (by omega) (hL.1.v269580 (8 * g + 12)).le
    have h₁ := (w935923 (G (8 * g + 12)) P hg₂ hPb w378092.2.1 a hPa).2
    have w795580 : (8 : ℝ) ≤ P.natDegree := by exact_mod_cast hs.trans hsP
    nlinarith [w552000 a]
  obtain ⟨v, ⟨hva, w940719, w814556⟩, w573381⟩ : ∃ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1 ∧
        ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) ∧
      v ∉ S₁ ∪ S₂ ∪ T := by
    by_contra! hno
    have hU := w480125 (U := S₁ ∪ S₂ ∪ T) fun v h₁ h₂ h₃ =>
      hno v ⟨h₁, h₂, h₃⟩
    have hw₁ := w079263 (S₁ ∪ S₂) T
    have hw₂ := w079263 S₁ S₂
    have w917293 : ht β + 1 ≤ g + 1 := by linarith
    have w205049 := mul_le_mul_of_nonneg_left w917293 hN₀
    have w986768 : (N : ℝ) * (G g + g + 1) ≤ N * E := by
      refine mul_le_mul_of_nonneg_left ?_ hN₀
      nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))),
        Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
    rw [hx, hxa] at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
  simp only [Finset.mem_union, not_or] at w573381
  obtain ⟨⟨hv₁, hv₂⟩, w674706⟩ := w573381
  have hxs (s : ℕ) : f.v718188 α (N + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := by
    have hsx : x 1 • ![a, 1] = x := by
      ext e
      fin_cases e <;> simp [← ha, v449027, mul_div_cancel₀ _ hx₁]
    rw [← w736151, hsx, ← hx, v718188, v718188, add_comm, Function.iterate_add_apply]
  have hc (s : ℕ) : x 1 ^ d ^ s ≠ 0 := pow_ne_zero _ hx₁
  have w562577 : w632935 v β (f.v718188 α (N + i)) := by
    rw [hxs, w208109 (hc i)]
    exact w034740 v hv₂ a hva w940719 w814556
  refine ⟨v, ⟨w562577.1, fun m hm w713276 => ?_⟩, w562577⟩
  rcases lt_or_ge m N with hmN | hmN
  · exact w933533 v w674706 m hmN w713276
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [hxs, w406849 (hc s)]
    exact (w523915 v hv₁ a hva w940719).2 s (by omega)

end w387988.w206840
