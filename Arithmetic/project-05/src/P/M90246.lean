module
public import P.M41487
public import P.M18388

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Real Module Polynomial w351061 w439130.V.w618655

variable {F : Type} [Field F] [NumberField F]

private lemma w308801 {f : ℚ[X]} {P q : F[X]} {x : F}
    (hf : aeval x f = P.eval x * q.eval x) (hP : P.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    w372658 f x ≤ w654998 P x + w166684 (q.eval x) := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := w241348 x ∪ w241348 (P.eval x) ∪ w241348 (q.eval x)
  have w937357 (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    simp [s, (w172054 hx0).2 h.ne']
  have w579418 (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s := by
    simp [s, (w172054 hP).2 h.ne]
  have hzero' (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (q.eval x) < 1) : v ∈ s := by
    simp [s, (w172054 hq).2 h.ne]
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      Function.HasFiniteSupport fun v => ∑ᶠ (_ : Q v), A v := by
    refine s.finite_toSet.subset fun v w573381 => ?_
    by_contra h
    have : IsEmpty (Q v) := ⟨fun hv' => h (hQ v hv')⟩
    exact w573381 (finsum_of_isEmpty _)
  have key (v : HeightOneSpectrum (𝓞 F))
      (h : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) :
      (1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1) ∨ v.valuation F (q.eval x) < 1 := by
    rw [hf, map_mul] at h
    by_contra hc
    push Not at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    rcases h with h | h
    · exact absurd h (not_lt.2 h₁)
    · exact absurd h (not_lt.2 (one_le_mul h₂ h₃))
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1)
    fun v h => (key v h).elim (fun h' => h'.elim (w937357 v) (w579418 v)) (hzero' v)
  have hD := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (w937357 v) (w579418 v)
  have w512847 := hfin (fun v => v.valuation F (q.eval x) < 1) hzero'
  have w167635 (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v +
          ∑ᶠ (_ : v.valuation F (q.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs <;> first
      | linarith [hA v]
      | (rcases key v ‹_› with h | h <;> contradiction)
  rw [w372658, w654998, w166684, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hD w512847]
  exact finsum_le_finsum hT (hD.add w512847) w167635

private lemma w941613 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (G (G g) + 1) ^ 2 + G (G g) ≤ G' g ∧
      G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
  have hh : G (G g) ≤ G^[2] g := le_rfl
  have h₀ := hG.1.w877084 2 g
  have h₁ : 1 ≤ G^[2] g := by omega
  have h₂ : 2 ≤ G^[2] g := by omega
  have h₃ : G (G g) + 1 ≤ G^[3] g := hG.1.v707039 hh h₁
  have h₄ : (G (G g) + 1) ^ 2 ≤ G^[4] g := hG.1.v049081 h₃ (hG.1.up h₂ (by norm_num))
  have h₅ : (G (G g) + 1) ^ 2 + G (G g) ≤ G^[5] g := hG.1.v707039 h₄ (hG.1.up hh (by norm_num))
  have h₆ : 2 * (G (G g) + 1) ≤ G^[4] g := hG.1.v904578 (hG.1.up h₂ (by norm_num)) h₃
  have h₇ : 2 * (G (G g) + 1) * G (G g) ≤ G^[5] g := hG.1.v904578 h₆ (hG.1.up hh (by norm_num))
  have h₈ : 2 * (G (G g) + 1) * G (G g) + 1 ≤ G^[6] g :=
    hG.1.v707039 h₇ (hG.1.up h₁ (by norm_num))
  have h₉ : G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G^[7] g :=
    hG.1.v904578 (hG.1.up hh (by norm_num)) h₈
  exact ⟨hG.le h₅ (by norm_num), hG.le h₉ (by norm_num)⟩

theorem w301137 : w658957 := by
  intro G G' hG w107972 w432456 hint w473490 F _ _ g₀ hF w706694 g P hg hP hsep x hx
  have w839725 : g ≤ G g := (hG.1.v269580 g).le
  have w633919 : G g ≤ G (G g) := (hG.1.v269580 (G g)).le
  have hinj : Function.Injective (Int.castRingHom F) := RingHom.injective_int _
  obtain ⟨f, hf, w596599, q, hfq⟩ := hint g F P (hF.trans hg) hP hsep
  have w190203 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, Polynomial.map_eq_zero_iff hinj] at hfq
    exact w596599.ne_zero (by rw [hfq, Polynomial.map_zero])
  have w795580 : (f.map (Int.castRingHom ℚ)).natDegree = P.natDegree + q.natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _),
      ← natDegree_map_eq_of_injective hinj f, hfq, natDegree_mul hsep.ne_zero w190203]
  have heval (y : F) : aeval y (f.map (Int.castRingHom ℚ)) = P.eval y * q.eval y := by
    rw [← eval_mul, ← hfq, eval_map, aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ F).comp (Int.castRingHom ℚ)) (Int.castRingHom F)]
  have w158248 : w499515 (G g) (P * q) := by
    rw [← hfq]
    refine ⟨natDegree_map_le.trans hf.1, fun k => ?_⟩
    rw [coeff_map, eq_intCast, w602686]
    have h₁ : |((f.coeff k : ℤ) : ℝ)| ≤ G g := by exact_mod_cast hf.2 k
    have h₂ : (1 : ℝ) ≤ G g := by
      have := hG.1.w188650 g
      exact_mod_cast (by omega : 1 ≤ G g)
    exact (Real.log_le_self (by positivity)).trans (max_le h₁ h₂)
  have hq := w473490 (G g) F P q hsep.ne_zero (hP.mono w839725) w158248
  have hx0 := w552000 x
  have hε : 1 / ((G g : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
    gcongr
  have hε₀ : 0 ≤ 1 / ((g : ℝ) + 1) := by positivity
  have w157548 : 0 ≤ w654998 P x :=
    div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hC₁ : ((G (G g) : ℝ) + 1) ^ 2 + G (G g) ≤ G' g := by
    exact_mod_cast (w941613 hG g).1
  have hC₂ : (G (G g) : ℝ) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
    exact_mod_cast (w941613 hG g).2
  by_cases w255491 : q.eval x = 0
  · have hxh := w432456 F F q (G (G g)) (G (G g)) x w190203 hq.1 hq.2 (by simpa using w255491)
    have hdP : (P.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hP.1.trans (w839725.trans w633919)
    calc ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ P.natDegree * ht x :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
      _ ≤ G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) := by
          refine mul_le_mul hdP (by exact_mod_cast hxh) hx0 (Nat.cast_nonneg _)
      _ ≤ w654998 P x + G' g := by linarith
  have h₁ := w706694 (G g) f (hg.trans w839725) hf w596599 x (by rw [heval]; exact mul_ne_zero hx w255491)
  rw [w795580, Nat.cast_add] at h₁
  have h₂ := w308801 (heval x) hx w255491
  have h₃ := w581536 F (q.eval x) w255491
  have h₄ := w107972 F q q.natDegree (G (G g)) x le_rfl hq.2
  have w877104 : (q.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hq.1
  have h₅ : ((q.natDegree : ℝ) + 1) * ((G (G g) : ℝ) + 1) ≤ ((G (G g) : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  have h₆ := mul_le_mul_of_nonneg_right hε hx0
  linarith

end w387988.w206840
