module
public import P.M95409

@[expose] public section

noncomputable section
namespace w387988.w897473.w251721
open w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma w645148 {t y : K} {g g' : ℕ} {H H' : ℝ} {f : K} (hf : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, he⟩

lemma w654118 : ht (0 : F) ≤ 0 := by
  simpa using w803003 (∅ : Finset ℕ) (fun _ => (0 : F))

lemma w735906 {ι : Type*} (s : Finset ι) (x : ι → F) {M : ℝ}
    (hx : ∀ i ∈ s, ht (x i) ≤ M) : ht (∑ i ∈ s, x i) ≤ Real.log s.card + s.card * M := by
  refine (w803003 s x).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => ht (x i)) M hx
  simp only [nsmul_eq_mul] at this
  linarith

lemma w786570 (g : ℕ) :
    2 * (2 * g + 1) ^ 2 ≤ (g + 2) ^ (g + 2) ∧ 4 * (2 * g + 1) ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    have w306891 : 16 ≤ (g + 2) ^ 2 := by nlinarith
    constructor <;> nlinarith

lemma w654362 (g : ℕ) :
    0 ≤ Real.log (2 * g + 1) ∧ Real.log (2 * g + 1) ≤ 2 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 1 by positivity)
  linarith

lemma w772809 {p q : F[X]} {d : ℕ} {h k : ℝ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hph : ∀ j, ht (p.coeff j) ≤ h) (w348626 : ∀ j, ht (q.coeff j) ≤ k)
    (h0 : 0 ≤ h) (w450000 : 0 ≤ k) (j : ℕ) :
    ht ((p * q).coeff j) ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by
  obtain ⟨w262360, -⟩ := w654362 d
  have hR : 0 ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by positivity
  by_cases hj : j ≤ 2 * d
  · rw [coeff_mul]
    refine (w735906 _ _ (M := h + k) fun x _ =>
      (w060849 _ _).trans (add_le_add (hph _) (w348626 _))).trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((j + 1 : ℕ) : ℝ) ≤ 2 * d + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * d + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc)
      (mul_le_mul_of_nonneg_right hc (by linarith))
  · rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hq)) (by omega))]
    exact w654118.trans hR

lemma w296842 (hG : w767388 G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : v208099 F t y g H a) (hb : v208099 F t y g H b) : v208099 F t y (G g) (G g * (1 + H)) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, w826644, w341292, w779039, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, w584830, w292620, w806614, he₂⟩ := hb
  obtain ⟨w262360, hL⟩ := w654362 g
  obtain ⟨s1, s2⟩ := w786570 g
  have w048693 := hG.2 g
  have w795580 : 2 * g ≤ G g := by nlinarith
  have hβ : (4 * (2 * g + 1) : ℝ) ≤ G g := by exact_mod_cast s2.trans w048693
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨A₁ * C B₂ + A₂ * C B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₁.1.trans (by omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_mul_C, coeff_mul_C]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
    refine (w520024 _ _).trans ?_
    have h1 := w772809 (hA₁.2 i) w584830 (w341292 i) w806614 hH hH j
    have h2 := w772809 (hA₂.2 i) w826644 (w292620 i) w779039 hH hH j
    nlinarith
  · have h1 := w772809 w826644 w584830 w779039 w806614 hH hH j
    nlinarith
  · rw [eval₂_add, eval₂_mul, eval₂_mul, ← he₁, ← he₂, eval₂_C, eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

lemma w374360 {A₁ A₂ : F[X][X]} {g : ℕ} {H : ℝ} (hA₁ : w027929 A₁ g)
    (hA₂ : w027929 A₂ g) (w341292 : ∀ i j, ht ((A₁.coeff i).coeff j) ≤ H)
    (w292620 : ∀ i j, ht ((A₂.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (i j : ℕ) :
    ht (((A₁ * A₂).coeff i).coeff j) ≤
      Real.log (2 * g + 1) + (2 * g + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) := by
  obtain ⟨w262360, -⟩ := w654362 g
  have hR : 0 ≤ Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := by positivity
  by_cases hi : i ≤ 2 * g
  · have w220495 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
        ht ((A₁.coeff x.1 * A₂.coeff x.2).coeff j) ≤
          Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := fun x _ =>
      w772809 (hA₁.2 x.1) (hA₂.2 x.2) (w341292 x.1) (w292620 x.2) hH hH j
    have hs := w735906 _ _ w220495
    rw [coeff_mul, finsetSum_coeff]
    refine hs.trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast (by omega : i + 1 ≤ 2 * g + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc) (mul_le_mul_of_nonneg_right hc hR)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add hA₁.1 hA₂.1)) (by omega)), coeff_zero]
    refine w654118.trans ?_
    positivity

lemma w554532 (hG : w767388 G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : v208099 F t y g H a) (hb : v208099 F t y g H b) : v208099 F t y (G g) (G g * (1 + H)) (a * b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, w826644, w341292, w779039, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, w584830, w292620, w806614, he₂⟩ := hb
  obtain ⟨w262360, hL⟩ := w654362 g
  obtain ⟨s1, s2⟩ := w786570 g
  have w048693 := hG.2 g
  have w795580 : 2 * g ≤ G g := by nlinarith
  have hβ : (2 * (2 * g + 1) ^ 2 : ℝ) ≤ G g := by exact_mod_cast s1.trans w048693
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have p1 := mul_le_mul_of_nonneg_right hβ hH
  have p2 : (2 * g + 1) * Real.log (2 * g + 1) ≤ (2 * g + 1) * (2 * g) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_mul_le.trans (by have := hA₁.1; have := hA₂.1; omega)
  · rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans ?_
    have := hA₁.2 x.1; have := hA₂.2 x.2; omega
  · exact natDegree_mul_le.trans (by omega)
  · refine (w374360 hA₁ hA₂ w341292 w292620 hH i j).trans ?_
    have e : (2 * (g : ℝ) + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) =
        (2 * g + 1) * Real.log (2 * g + 1) + 2 * (2 * g + 1) ^ 2 * H := by ring
    rw [e]
    nlinarith
  · have h1 := w772809 w826644 w584830 w779039 w806614 hH hH j
    have w087246 : (2 * g + 1 : ℝ) ≤ (2 * g + 1) ^ 2 := by nlinarith
    have w105579 : (2 * g + 1 : ℝ) * (H + H) ≤ 2 * (2 * g + 1) ^ 2 * H := by nlinarith
    nlinarith
  · rw [eval₂_mul, ← he₁, ← he₂]
    simp only [map_mul]
    ring

lemma w246178 {G : ℕ → ℕ} (hG : w767388 G) {B : F[X]} {V : F[X][X]}
    {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (w783857 : g ≤ c) (w259668 : B.natDegree ≤ g)
    (w081617 : ∀ j, ht (B.coeff j) ≤ H) (hV : w841495 V c (c * (1 + H))) :
    w841495 (C B * V) (G c) (G c * (1 + H)) := by
  have w462571 : (2 * c + 1) * (c + 2) ≤ G c := by
    refine le_trans ?_ (hG.2 c)
    have h1 : 2 * c + 1 ≤ (c + 2) ^ (c + 1) := by
      rcases c with _ | c
      · simp
      · have : (c + 1 + 2) ^ 2 ≤ (c + 1 + 2) ^ (c + 1 + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    calc (2 * c + 1) * (c + 2) ≤ (c + 2) ^ (c + 1) * (c + 2) := Nat.mul_le_mul_right _ h1
      _ = (c + 2) ^ (c + 2) := by ring
  have w344235 : 2 * c ≤ G c := le_trans (by nlinarith) w462571
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hV.1.1.trans (by omega))
  · rw [coeff_C_mul]
    exact (natDegree_mul_le).trans (by have := hV.1.2 i; omega)
  · rw [coeff_C_mul]
    have w736210 : (0 : ℝ) ≤ G c * (1 + H) := by positivity
    by_cases hj : g + c < j
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le) (by have := hV.1.2 i; omega))]
      have := w422196 (F := F) 0
      simp only [Nat.cast_zero, Real.log_zero] at this
      linarith
    · replace hj := not_lt.mp hj
      rw [coeff_mul]
      refine (w803003 _ _).trans ?_
      have w220495 : ∀ x : ℕ × ℕ,
          ht (B.coeff x.1 * (V.coeff i).coeff x.2) ≤ H + c * (1 + H) := fun x =>
        (w060849 _ _).trans (add_le_add (w081617 _) (hV.2 _ _))
      refine (add_le_add le_rfl (Finset.sum_le_sum fun x _ => w220495 x)).trans ?_
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * c + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * c + 1)
      have w463900 : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
        have := Real.log_le_sub_one_of_pos (x := ((j + 1 : ℕ) : ℝ)) (by positivity)
        linarith
      have w850539 : ((2 * c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) ≤ G c := by exact_mod_cast w462571
      push_cast at w850539 hj1 w463900 ⊢
      have hc : (0 : ℝ) ≤ c := by positivity
      have e1 : Real.log (↑j + 1) + (↑j + 1) * (H + ↑c * (1 + H)) ≤
          (↑j + 1) * ((1 + c) * (1 + H)) := by nlinarith
      have e2 : (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * (c + 2) * (1 + H) := by
        have : (1 + (c : ℝ)) ≤ c + 2 := by linarith
        have w385406 : (0 : ℝ) ≤ 1 + H := by linarith
        calc (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * ((c + 2) * (1 + H)) := by
              apply mul_le_mul hj1 (mul_le_mul_of_nonneg_right this w385406) (by positivity)
                (by positivity)
          _ = (2 * c + 1) * (c + 2) * (1 + H) := by ring
      have w694113 : (2 * (c : ℝ) + 1) * (c + 2) * (1 + H) ≤ G c * (1 + H) :=
        mul_le_mul_of_nonneg_right w850539 (by linarith)
      linarith

lemma w250863 (hG : w767388 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : w887255 P t y)
    (hP : w027929 P g) (w550723 : v319926 P ≤ H) {a : K} (ha : v208099 F t y g H a) :
    v208099 F t y (G^[4] g) (G^[4] g * (1 + H)) a⁻¹ := by
  have hH : 0 ≤ H := (w189626 P 0 0).1.trans w550723
  have hc0 : (0 : ℝ) ≤ G^[4] g * (1 + H) := by positivity
  have hz : ht (0 : F) ≤ 0 := by
    have := w422196 (F := F) 0
    simpa using this
  have ho : ht (1 : F) ≤ 0 := by
    have := w422196 (F := F) 1
    simpa using this
  have mono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    (w174552 G hG).2.2.2.1 i j g g hij le_rfl
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, fun i j => ?_, fun j => ?_,
      by simp⟩
    · simpa using hz.trans hc0
    · rw [coeff_one]
      split_ifs
      · exact ho.trans hc0
      · exact hz.trans hc0
  · have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
    have w671926 : w588340 t y A ≠ 0 := by
      rw [w588340, ← he]
      exact mul_ne_zero hBt ha0
    have hPs : w841495 P g H := ⟨hP, fun i j => (w189626 P i j).2.trans w550723⟩
    have hAs : w841495 A g H := ⟨hA, w318764⟩
    obtain ⟨V, R, hR, hV, w784561, w320070⟩ := v479796 hG hM hPs hAs hH w671926
    have w341115 : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    have key := w246178 hG hH (mono 0 3 (by norm_num)) w259668 w081617 hV
    rw [← w341115] at key
    have w528665 : R.natDegree ≤ G^[3] g := by simpa using w784561.1.2 0
    have w040433 : ((G^[3] g : ℕ) : ℝ) * (1 + H) ≤ G^[4] g * (1 + H) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mono 3 4 (by norm_num)) (by linarith)
    refine ⟨C B * V, R, hR, key.1, w528665.trans (mono 3 4 (by norm_num)), key.2,
      fun j => ?_, ?_⟩
    · have := w784561.2 0 j
      simp only [coeff_C_zero] at this
      exact this.trans w040433
    · have w719115 : w588340 t y V * (aeval t B * a) = aeval t R := by rw [he]; exact w320070
      rw [eval₂_mul, eval₂_C]
      change aeval t R * a⁻¹ = aeval t B * w588340 t y V
      rw [← w719115]
      field_simp

def w283274 (A : F[X][X]) : F[X][X] := A.sum fun n c => monomial n (derivative c)

omit [NumberField F] in
lemma w271154 (A B : F[X][X]) :
    w283274 (A + B) = w283274 A + w283274 B := by
  unfold w283274
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

omit [NumberField F] in
lemma w263726 (n : ℕ) (c : F[X]) :
    w283274 (monomial n c) = monomial n (derivative c) := by
  unfold w283274
  exact Polynomial.sum_monomial_index _ _ (by simp)

omit [NumberField F] in
lemma w466329 (A : F[X][X]) (i : ℕ) :
    (w283274 A).coeff i = derivative (A.coeff i) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [w271154, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n c =>
    rw [w263726, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

omit [NumberField F] in
lemma w795818 {D : Derivation F K K} {t y : K} (hD : D t = 1) (A : F[X][X]) :
    D (w588340 t y A) =
      w588340 t y (w283274 A) + w588340 t y (derivative A) * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [w588340, eval₂_add, map_add, w271154] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n c =>
    simp only [w588340, w263726, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Derivation.map_aeval, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [NumberField F] in
lemma w838979 {P : F[X][X]} {D : Derivation F K K} {t y : K}
    (hM : w887255 P t y) (hD : D t = 1) :
    D y * w588340 t y (derivative P) = -w588340 t y (w283274 P) := by
  have h0 : w588340 t y P = 0 := hM.root
  have := w795818 (D := D) (y := y) hD P
  rw [h0, map_zero] at this
  linear_combination -this

lemma w188942 : ht (0 : F) = 0 := by
  simp [w351061.ht]

lemma w595955 {c : F} {i d : ℕ} {h : ℝ} (hc : ht c ≤ h) (h0 : 0 ≤ h)
    (hcz : d < i + 1 → c = 0) : ht (c * ((i : F) + 1)) ≤ Real.log (d + 1) + h := by
  by_cases hi : i + 1 ≤ d
  · have h1 : ht ((i : F) + 1) ≤ Real.log ((i : ℝ) + 1) := by
      have := w422196 (F := F) (i + 1); push_cast at this; exact this
    have hl : Real.log ((i : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ d + 1))
    linarith [w060849 c ((i : F) + 1)]
  · rw [hcz (by omega), zero_mul, w188942]
    have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    linarith

lemma w355058 {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : w841495 X d h) (h0 : 0 ≤ h) :
    w841495 (derivative X) d (Real.log (d + 1) + h) := by
  have e : ∀ i : ℕ, ((i : F[X]) + 1) = C ((i : F) + 1) := fun i => by simp
  refine ⟨⟨(natDegree_derivative_le X).trans (by have := hX.1.1; omega), fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_derivative, e]
    exact (natDegree_mul_C_le _ _).trans (hX.1.2 (i + 1))
  · rw [coeff_derivative, e, coeff_mul_C]
    refine w595955 (hX.2 (i + 1) j) h0 fun hi => ?_
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 hi), coeff_zero]

lemma w178792 {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : w841495 X d h)
    (h0 : 0 ≤ h) : w841495 (w283274 X) d (Real.log (d + 1) + h) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [w466329,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 (by exact_mod_cast hi)), derivative_zero]
  · rw [w466329]
    exact (natDegree_derivative_le _).trans (by have := hX.1.2 i; omega)
  · rw [w466329, coeff_derivative]
    refine w595955 (hX.2 i (j + 1)) h0 fun hj => ?_
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hX.1.2 i) hj)

lemma w214123 {B : F[X]} {d : ℕ} {h : ℝ} (hB : B.natDegree ≤ d)
    (hh : ∀ j, ht (B.coeff j) ≤ h) (h0 : 0 ≤ h) :
    w841495 (C (derivative B)) d (Real.log (d + 1) + h) := by
  refine w677715 ((natDegree_derivative_le B).trans (by omega)) (fun j => ?_)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
        linarith)
  rw [coeff_derivative]
  exact w595955 (hh (j + 1)) h0 fun hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hj)

lemma w600372 (hG : w767388 G) {X : F[X][X]} {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : w841495 X g (Real.log (g + 1) + H)) : w841495 X (G^[1] g) (G^[1] g * (1 + H)) := by
  have h1 : g + 1 ≤ G^[1] g := by simpa using (w174552 G hG).1 g
  have h1r : (g : ℝ) + 1 ≤ G^[1] g := by exact_mod_cast h1
  refine hX.mono (by omega) ?_
  have hl : Real.log (g + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity); linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1r) (by linarith : (0 : ℝ) ≤ 1 + H),
    mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) hH]

lemma w156328 (hG : w767388 G) {X : F[X][X]} {g k k' : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ k') (hX : w841495 X (G^[k] g) (G^[k] g * (1 + H))) :
    w841495 X (G^[k'] g) (G^[k'] g * (1 + H)) := by
  have hm : G^[k] g ≤ G^[k'] g := (w174552 G hG).2.2.2.1 k k' g g hk le_rfl
  refine hX.mono hm ?_
  have : (G^[k] g : ℝ) ≤ G^[k'] g := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right this (by linarith)

lemma w762478 (hG : w767388 G) {X : F[X][X]} {g k j : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hkj : k < j) (hX : w841495 X (G^[j] g) (G^[j] g * (1 + G^[k] g * (1 + H)))) :
    w841495 X (G^[j + 1] g) (G^[j + 1] g * (1 + H)) := by
  have w283160 := w174552 G hG
  have hj : G^[j] g ≤ G^[j + 1] g := w283160.2.2.2.1 j (j + 1) g g (by omega) le_rfl
  have hk : G^[k] g + 1 ≤ G^[j] g := by
    have h1 : G^[k] g < G (G^[k] g) := w283160.1 _
    have h2 : G (G^[k] g) ≤ G^[j] g := by
      rw [← Function.iterate_succ_apply' G k g]
      exact w283160.2.2.2.1 (k + 1) j g g hkj le_rfl
    omega
  have hsq : G^[j] g * G^[j] g ≤ G^[j + 1] g := (w283160.2.2.2.2.1 j g _ _ le_rfl le_rfl).2.1
  refine hX.mono hj ?_
  have w942730 : (G^[k] g : ℝ) + 1 ≤ G^[j] g := by exact_mod_cast hk
  have w644628 : (G^[j] g : ℝ) * G^[j] g ≤ G^[j + 1] g := by exact_mod_cast hsq
  have w262360 : (0 : ℝ) ≤ G^[k] g := Nat.cast_nonneg _
  have w162880 : (0 : ℝ) ≤ G^[j] g := Nat.cast_nonneg _
  calc (G^[j] g : ℝ) * (1 + G^[k] g * (1 + H))
      ≤ G^[j] g * ((G^[k] g + 1) * (1 + H)) := by gcongr; nlinarith
    _ ≤ G^[j] g * (G^[j] g * (1 + H)) := by gcongr
    _ ≤ G^[j + 1] g * (1 + H) := by rw [← mul_assoc]; gcongr

lemma w111386 (hG : w767388 G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : w841495 X (G^[k] g) (G^[k] g * (1 + H))) (hY : w841495 Y (G^[k] g) (G^[k] g * (1 + H))) :
    w841495 (X * Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := w766343 hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact w762478 hG hH (Nat.lt_succ_self k) this

lemma w572027 (hG : w767388 G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : w841495 X (G^[k] g) (G^[k] g * (1 + H))) (hY : w841495 Y (G^[k] g) (G^[k] g * (1 + H))) :
    w841495 (X + Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := w389108 hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact w762478 hG hH (Nat.lt_succ_self k) this

lemma w460477 (hG : w767388 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : w887255 P t y)
    (hP : w027929 P g) (w550723 : v319926 P ≤ H) {D : Derivation F K K} (hD : D t = 1) {a : K}
    (ha : v208099 F t y g H a) : v208099 F t y (G^[12] g) (G^[12] g * (1 + H)) (D a) := by
  obtain ⟨A, B, hB, w057948, w259668, w318764, w081617, he⟩ := ha
  have hH : 0 ≤ H := (w189626 P 0 0).1.trans w550723
  have hPs : w841495 P g H := ⟨hP, fun i j => (w189626 P i j).2.trans w550723⟩
  have hAs : w841495 A g H := ⟨w057948, w318764⟩
  have hBs : w841495 (C B) g H := w677715 w259668 w081617 hH
  have w463900 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  have base : ∀ {X : F[X][X]}, w841495 X g H → w841495 X (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => w600372 hG hH (hX.mono le_rfl (by linarith))
  have w492105 : ∀ {X : F[X][X]}, w841495 X g H →
      w841495 (derivative X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => w600372 hG hH (w355058 hX hH)
  have w277076 : ∀ {X : F[X][X]}, w841495 X g H →
      w841495 (w283274 X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => w600372 hG hH (w178792 hX hH)
  have hB' : w841495 (C (derivative B)) (G^[1] g) (G^[1] g * (1 + H)) :=
    w600372 hG hH (w214123 w259668 w081617 hH)
  have w778853 : w841495 (derivative P * w283274 A) (G^[3] g) (G^[3] g * (1 + H)) :=
    w111386 hG hH (w492105 hPs) (w277076 hAs)
  have w468464 : w841495 (derivative A * w283274 P) (G^[3] g) (G^[3] g * (1 + H)) :=
    w111386 hG hH (w492105 hAs) (w277076 hPs)
  have w441309 : w841495 (derivative P * w283274 A + -(derivative A * w283274 P))
      (G^[5] g) (G^[5] g * (1 + H)) := w572027 hG hH w778853 (w290176 w468464)
  have w803503 : w841495 (C B * (derivative P * w283274 A +
      -(derivative A * w283274 P))) (G^[7] g) (G^[7] g * (1 + H)) :=
    w111386 hG hH (w156328 hG hH (by norm_num) (base hBs)) w441309
  have w544509 : w841495 (derivative P * A) (G^[3] g) (G^[3] g * (1 + H)) :=
    w111386 hG hH (w492105 hPs) (base hAs)
  have w864864 : w841495 (C (derivative B) * (derivative P * A)) (G^[5] g) (G^[5] g * (1 + H)) :=
    w111386 hG hH (w156328 hG hH (by norm_num) hB') w544509
  have hN : w841495 (C B * (derivative P * w283274 A +
      -(derivative A * w283274 P)) + -(C (derivative B) * (derivative P * A)))
      (G^[9] g) (G^[9] g * (1 + H)) :=
    w572027 hG hH w803503 (w290176 (w156328 hG hH (by norm_num) w864864))
  have M0 : w841495 (C B * C B) (G^[1] g) (G^[1] g * (1 + H)) := by
    simpa using w766343 hG hBs hBs hH
  have hMs : w841495 (C B * C B * derivative P) (G^[3] g) (G^[3] g * (1 + H)) :=
    w111386 hG hH M0 (w492105 hPs)
  have w169846 : w841495 P (G^[3] g) (G^[3] g * (1 + H)) :=
    w156328 hG hH (by norm_num) (base hPs)
  have w717726 : ∀ X Y : F[X][X], w588340 t y (X * Y) = w588340 t y X * w588340 t y Y :=
    fun X Y => eval₂_mul _ _
  have eA : ∀ X Y : F[X][X], w588340 t y (X + Y) = w588340 t y X + w588340 t y Y :=
    fun X Y => eval₂_add _ _
  have w240417 : ∀ X : F[X][X], w588340 t y (-X) = -w588340 t y X := fun X => by simp only [w588340, eval₂_neg]
  have w164545 : ∀ Z : F[X], w588340 t y (C Z) = aeval t Z := fun Z => eval₂_C _ _
  have w055743 : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
  have w395747 : w588340 t y (derivative P) ≠ 0 := w542642 hM
  have w646646 : w588340 t y (C B * C B * derivative P) ≠ 0 := by
    rw [w717726, w717726, w164545]; exact mul_ne_zero (mul_ne_zero w055743 w055743) w395747
  obtain ⟨V, R, hR, hVs, hRs, w790689⟩ := v479796 hG hM w169846 hMs (by positivity) w646646
  rw [← Function.iterate_add_apply] at hVs hRs
  have w596461 := w762478 hG hH (by norm_num : 3 < 3 + 3) hVs
  have w829611 := w762478 hG hH (by norm_num : 3 < 3 + 3) hRs
  have w155041 : w841495 V (G^[9] g) (G^[9] g * (1 + H)) := w156328 hG hH (by norm_num) w596461
  have w805796 := w111386 hG hH w155041 hN
  have w944035 := w156328 hG hH (by norm_num : 9 + 2 ≤ 12) w805796
  have w746614 : w841495 (C R) (G^[12] g) (G^[12] g * (1 + H)) :=
    w156328 hG hH (by norm_num) w829611
  refine ⟨_, R, hR, w944035.1, by simpa using w746614.1.2 0, w944035.2, fun j => by simpa using w746614.2 0 j, ?_⟩
  change aeval t B * a = w588340 t y A at he
  have h2 := congrArg D he
  rw [Derivation.leibniz, Derivation.map_aeval, hD, w795818 hD] at h2
  have h3 := w838979 (D := D) hM hD
  change aeval t R * D a = w588340 t y _
  rw [← w790689]
  simp only [w717726, eA, w240417, w164545, smul_eq_mul, mul_one] at h2 h3 ⊢
  linear_combination (w588340 t y V * aeval t B * w588340 t y (derivative P)) * h2
    - (w588340 t y V * aeval t (derivative B) * w588340 t y (derivative P)) * he
    + (w588340 t y V * aeval t B * w588340 t y (derivative A)) * h3

end w387988.w897473.w251721
