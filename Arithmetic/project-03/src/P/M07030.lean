module
public import P.M78433
public import P.M95409

@[expose] public section

noncomputable section
namespace w387988.w897473.w251721
open w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma w652710 (hG : w767388 G) (g : ℕ) :
    (1 + g + 2 * g * g) * (2 * g) ≤ G^[6] g := by
  have h1 : (1 + g + 2 * g * g) * (2 * g) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g <;> norm_num
    · calc (1 + g + 2 * g * g) * (2 * g) = 4 * g ^ 3 + 2 * g ^ 2 + 2 * g := by ring
        _ ≤ g ^ 4 + 8 * g ^ 3 + 24 * g ^ 2 + 32 * g + 16 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
        _ = (g + 2) ^ 4 := by ring
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G g ≤ G^[6] g := by
    simpa using (w174552 G hG).2.2.2.1 1 6 g g (by norm_num) le_rfl
  exact h1.trans ((hG.2 g).trans h2)

omit [NumberField F] in
lemma w023240 {P : F[X][X]} {g : ℕ} (hP : w027929 P g) :
    w027929 (derivative P) g := by
  refine ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP.1), fun i => ?_⟩
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : F[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hP.2 _

lemma w391298 (hV : w189488) (hG : w767388 G) {P : F[X][X]} {t y : K} {g : ℕ}
    (hM : w887255 P t y) (hP : w027929 P g) {D : Derivation F K K} (hD : D t = 1) :
    {O : v566686 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨hfin, hrank⟩ := w887255.v327114 hM
  have w592256 := hM.transcendental
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have w262404 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have w330949 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  obtain ⟨V, R, w221876, w914978, w741127⟩ :=
    w890746 hM hP (w023240 hP) (w542642 hM)
  have w286148 : w588340 t y (V * derivative P) = w588340 t y (C R) := by
    simpa [w588340, eval₂_mul, eval₂_C] using w741127
  have hsub : {O : v566686 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ⊆
      ({O : v566686 F K | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (v080867 O t) = 0}) ∪
        {O | R.eval (v080867 O t) = 0} := by
    intro O hO
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hO ⊢
    by_cases w686547 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl w686547)
    by_cases hl : P.leadingCoeff.eval (v080867 O t) = 0
    · exact Or.inl (Or.inr hl)
    have w598112 : y ∈ O.1 := w642294 hV hM w686547 hl
    refine Or.inr ?_
    by_contra w666257
    apply hO
    refine ⟨w686547, w598112, w638132 hV hM hD w686547 w598112 fun hs => w666257 ?_⟩
    have e1 := (w966050 hV w686547 w598112 (V * derivative P)).2
    have e2 := (w966050 hV w686547 w598112 (C R)).2
    have w694113 := (w966050 hV w686547 w598112 (derivative P)).2
    calc R.eval (v080867 O t) = (C R).evalEval (v080867 O t) (v080867 O y) := by rw [evalEval_C]
      _ = v080867 O (w588340 t y (C R)) := e2.symm
      _ = v080867 O (w588340 t y (V * derivative P)) := by rw [w286148]
      _ = (V * derivative P).evalEval (v080867 O t) (v080867 O y) := e1
      _ = V.evalEval (v080867 O t) (v080867 O y) *
          (derivative P).evalEval (v080867 O t) (v080867 O y) := evalEval_mul _   _ _ _
      _ = 0 := by rw [← w694113, hs, mul_zero]
  have hn : finrank F⟮t⟯ K ≤ g := by rw [hrank]; exact hP.1
  have w725415 : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
      R.natDegree * (2 * finrank F⟮t⟯ K) ≤ G^[6] g := by
    refine le_trans ?_ (w652710 hG g)
    have e : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
        R.natDegree * (2 * finrank F⟮t⟯ K) =
        (1 + P.leadingCoeff.natDegree + R.natDegree) * (2 * finrank F⟮t⟯ K) := by ring
    rw [e]
    exact Nat.mul_le_mul (add_le_add (add_le_add le_rfl w330949) w914978) (Nat.mul_le_mul_left 2 hn)
  have h1 := w204361 hV w592256 hfin
  have h2 := w174426 hV w592256 hfin w262404
  have h3 := w174426 hV w592256 hfin w221876
  refine (Set.encard_le_encard hsub).trans ?_
  refine (Set.encard_union_le _ _).trans ?_
  refine (add_le_add (Set.encard_union_le _ _) h3).trans ?_
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans ?_
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr w725415

lemma w490019 (hV : w189488) {O : v566686 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : v080867 O (x * z) = v080867 O x * v080867 O z := by
  obtain ⟨φ, hφ, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  simpa using h

lemma w803432 (hG : w767388 G) (g : ℕ) : 8 * (g + 1) ^ 3 ≤ G^[6] g := by
  have hmono : G^[2] g ≤ G^[6] g := (w174552 G hG).2.2.2.1 2 6 g g (by norm_num) le_rfl
  have h2 : G^[2] g = G (G g) := rfl
  have w633919 := hG.2 (G g)
  have w048693 := hG.2 g
  have w547274 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
  have h4 : g + 4 ≤ G g + 2 := by omega
  have e1 : (g + 4) ^ 4 ≤ (g + 4) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (g + 4) ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h4 _
  have w694113 : 8 * (g + 1) ^ 3 ≤ (g + 4) ^ 4 := by nlinarith [sq_nonneg (g + 1), sq_nonneg (g + 4)]
  omega

lemma w745810 (hV : w189488) (hG : w767388 G) {P : F[X][X]} {t y : K} {g : ℕ}
    {H : ℝ} (hM : w887255 P t y) (hP : w027929 P g) (w550723 : v319926 P ≤ H) {a : K}
    (ha : v208099 F t y g H a) (ha0 : a ≠ 0) :
    {O : v566686 F K | v080867 O a = 0 ∨
      G^[6] g * (1 + H + ht (v080867 O t) + ht (v080867 O y)) < ht (v080867 O a)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨A, B, hB0, w057948, w259668, w318764, w081617, hrep⟩ := ha
  have hH : 0 ≤ H := (w189626 P 0 0).1.trans w550723
  obtain ⟨hfin, hrank⟩ := w887255.v327114 hM
  have hng : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have w592256 := hM.transcendental
  have hBt : aeval t B ≠ 0 := fun h => w592256 ⟨B, hB0, h⟩
  have hCB : w588340 t y (C B) = aeval t B := by simp [w588340]
  have w534835 : aeval t B * a = w588340 t y A := hrep
  have w671926 : w588340 t y A ≠ 0 := by rw [← w534835]; exact mul_ne_zero hBt ha0
  obtain ⟨V, R, w221876, w528665, w741127⟩ := w890746 hM hP w057948 w671926
  have w784561 : w588340 t y (C R) = aeval t R := by simp [w588340]
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have w262404 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have w389230 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hA : w841495 A g H := ⟨w057948, w318764⟩
  have hBs : w841495 (C B) g H := w677715 w259668 w081617 hH
  have w139572 := w803432 hG g
  have hsub : {O : v566686 F K | v080867 O a = 0 ∨
      G^[6] g * (1 + H + ht (v080867 O t) + ht (v080867 O y)) < ht (v080867 O a)} ⊆
      ({O | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (v080867 O t) = 0}) ∪
      ({O | B.eval (v080867 O t) = 0} ∪ {O | R.eval (v080867 O t) = 0}) := by
    intro O hO
    by_cases w686547 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl w686547)
    by_cases hlc : P.leadingCoeff.eval (v080867 O t) = 0
    · exact Or.inl (Or.inr hlc)
    by_cases w500740 : B.eval (v080867 O t) = 0
    · exact Or.inr (Or.inl w500740)
    by_cases w666257 : R.eval (v080867 O t) = 0
    · exact Or.inr (Or.inr w666257)
    exfalso
    have w598112 := w642294 hV hM w686547 hlc
    obtain ⟨w287946, hAv⟩ := w966050 hV w686547 w598112 A
    obtain ⟨w868228, w855017⟩ := w966050 hV w686547 w598112 (C B)
    obtain ⟨w613849, -⟩ := w966050 hV w686547 w598112 V
    obtain ⟨-, w384938⟩ := w966050 hV w686547 w598112 (C R)
    rw [hCB, evalEval_C] at w855017
    rw [hCB] at w868228
    rw [w784561, evalEval_C] at w384938
    have w607443 : A.evalEval (v080867 O t) (v080867 O y) ≠ 0 := by
      intro h0
      apply w666257
      rw [← w384938, ← w741127, w490019 hV w613849 w287946, hAv, h0, mul_zero]
    obtain ⟨w271864, w090820⟩ := w323794 hV w868228 (by rw [w855017]; exact w500740)
    have w562902 : a = (aeval t B)⁻¹ * w588340 t y A := by
      rw [← w534835, ← mul_assoc, inv_mul_cancel₀ hBt, one_mul]
    have hva : v080867 O a = (B.eval (v080867 O t))⁻¹ * A.evalEval (v080867 O t) (v080867 O y) := by
      rw [w562902, w490019 hV w271864 w287946, w090820, w855017, hAv]
    rcases hO with h0 | hhi
    · rw [hva] at h0
      exact mul_ne_zero (inv_ne_zero w500740) w607443 h0
    · rw [hva] at hhi
      have hx := w324144 (v080867 O t)
      have hz := w324144 (v080867 O y)
      have e1 := w060849 (B.eval (v080867 O t))⁻¹ (A.evalEval (v080867 O t) (v080867 O y))
      rw [w609513] at e1
      have e2 := w260125 hBs (v080867 O t) (v080867 O y)
      rw [evalEval_C] at e2
      have w694113 := w260125 hA (v080867 O t) (v080867 O y)
      have w463900 : Real.log (g + 1) ≤ g := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity)
        linarith
      set c : ℝ := ((G^[6] g : ℕ) : ℝ) with hc
      have w536683 : (8 * (g + 1) ^ 3 : ℝ) ≤ c := by rw [hc]; exact_mod_cast w139572
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have w456038 : (4 * g : ℝ) ≤ c := by nlinarith
      have w475049 : (2 * (g + 1) ^ 2 : ℝ) ≤ c := by nlinarith
      have w303567 : (2 * (g + 1) ^ 2 * g : ℝ) ≤ c := by nlinarith
      have w066881 := mul_le_mul_of_nonneg_right w475049 hH
      have w894543 := mul_le_mul_of_nonneg_right w303567 hx
      have w258653 := mul_le_mul_of_nonneg_right w303567 hz
      nlinarith
  have h1 := w204361 hV w592256 hfin
  have h2 := w174426 hV w592256 hfin w262404
  have h3 := w174426 hV w592256 hfin hB0
  have h4 := w174426 hV w592256 hfin w221876
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans
    ((add_le_add ((Set.encard_union_le _ _).trans (add_le_add h1 h2))
      ((Set.encard_union_le _ _).trans (add_le_add h3 h4))).trans ?_))
  norm_cast
  set n := finrank F⟮t⟯ K
  have f2 : P.leadingCoeff.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul w389230 (by omega)
  have w207706 : B.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul w259668 (by omega)
  have w816711 : R.natDegree * (2 * n) ≤ 2 * g * g * (2 * g) := Nat.mul_le_mul w528665 (by omega)
  have w337210 : 2 * g + g * (2 * g) + (g * (2 * g) + 2 * g * g * (2 * g)) ≤ 8 * (g + 1) ^ 3 := by
    nlinarith [sq_nonneg g]
  omega

end w387988.w897473.w251721
