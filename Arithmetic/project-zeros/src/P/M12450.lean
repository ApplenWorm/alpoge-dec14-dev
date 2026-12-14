module

public import P.M80458
public import P.M69489
public import P.M89077
public import P.M21962
public import P.M42036
public import P.M56492
public import P.M27767
public import P.M07387
public import P.M10674
public import P.M50574

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w481474
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w960044 (E : w541013 L) {y z : E.w.W.M.F} (hy : y.v463997 = 0) (hz : z.v463997 = 0) (t : ℝ≥0) :
    w883580.w316019 E.S.v485645 ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (w530770 (E.S.v040221 y) (E.S.v040221 z) - w530770 y z) + 2 * (2 * (t : ℝ)) * w225675 y := by
  have hb := w920300.w379801.w844759 E.S ((2 * t) • y) z (2 * t)
  have w418967 : (E.S.v040221 ((2 * t) • y)).w219048 = (2 * t) • E.S.v040221 y := by
    show (E.S.res.w420401 ((2 * t) • y)).w219048 = (2 * t) • E.S.res.w420401 y
    rw [w883580.Field.w507421.w817772, w560912.w500733, ← w883580.Field.w507421.w767305, w883580.w738729 hy]
  have w100591 : (E.S.v040221 z).w219048 = E.S.v040221 z := by
    show (E.S.res.w420401 z).w219048 = E.S.res.w420401 z
    rw [← w883580.Field.w507421.w767305, w883580.w738729 hz]
  have hyc : w225675 ((2 * t) • y).w219048 = ((2 * t : ℝ≥0) : ℝ) * w225675 y := by
    rw [w560912.w500733, w883580.w738729 hy, w889675]
  rw [w418967, w100591, w126598, hyc] at hb
  have e : w883580.w316019 E.S.v485645 ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.v885041 ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * w530770 y z := by
    unfold w883580.w316019
    rw [w335579]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

theorem w079284 {Z P Q d : ℝ} (w512847 : 100 ≤ Z) (hP1 : 1 ≤ P) (w307765 : 0 < Q) (w579870 : 0 ≤ d)
    (hd : d ≤ Q * P * Z * Z ^ 2) : d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) ≤ Q / 100 := by
  have w019127 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have w846707 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos w307765 hP0) (mul_pos hP0 (pow_pos w019127 7))
  rw [div_le_iff₀ (by linarith)]
  have w469865 : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ w579870 hd 2
  have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
  linarith [w469865, hh]

theorem w457518 {Z P Q ε ny nz Δ : ℝ} (w512847 : 100 ≤ Z) (hP1 : 1 ≤ P) (w307765 : 0 < Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8) := by
  have w019127 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := w019127.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have w846707 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos w307765 hP0) (mul_pos hP0 (pow_pos w019127 7))
  have h1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * ny ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hny (by linarith)
  have h3 : 2 * (2 * (Q * P * (P * Z ^ 7))) * nz ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hnz (by linarith)
  have e1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 8 * (Q ^ 2 / Z ^ 10) := by
    field_simp; ring
  have e2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * Z = 4 * (Q * P ^ 2 * Z ^ 8) := by ring
  rw [e1] at h1
  rw [e2] at h2 h3
  linarith [h1, h2, h3, hΔ]

theorem w486988 {Z P Q Δ : ℝ} (w512847 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) : Δ / (4 * (Q * P * (P * Z ^ 7))) ≤ Q / 50 := by
  have w019127 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have w307765 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos w019127 30)) hQ
  have w846707 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos w307765 hP0) (mul_pos hP0 (pow_pos w019127 7))
  have w461379 : 1600 ≤ Z ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) w512847 10; norm_num at this; linarith
  have w989942 : 200 ≤ Z ^ 29 := by
    have := pow_le_pow_left₀ (by norm_num) w512847 29; norm_num at this; linarith
  have w169846 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have w144009 : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ (by linarith))
  have w692474 : 200 * Z ≤ Q := by
    have ha : 1 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right w169846 (pow_nonneg w019127.le 30)
    have hb : Z * 200 ≤ Z * Z ^ 29 := mul_le_mul_of_nonneg_left w989942 w019127.le
    have e : Z * Z ^ 29 = Z ^ 30 := by ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  have w306891 : 16 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / 100 := by
    have := div_le_div_of_nonneg_left (sq_nonneg Q) (by norm_num : (0 : ℝ) < 1600) w461379
    linarith
  have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h := mul_le_mul_of_nonneg_left w144009 (sq_nonneg Q)
    have := sq_nonneg Q
    have e : Q ^ 2 * (P ^ 2 * Z ^ 7) = Q ^ 2 * P ^ 2 * Z ^ 7 := by ring
    linarith
  have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 w692474)
    have e : Q * P ^ 2 * Z ^ 7 * (Q - 200 * Z) = Q ^ 2 * P ^ 2 * Z ^ 7 - 200 * (Q * P ^ 2 * Z ^ 8) := by ring
    linarith
  have w694113 : Q / 50 * (4 * (Q * P * (P * Z ^ 7))) = 4 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by ring
  rw [w694113]
  linarith

theorem w867131 {Z P Q Δ w131407 : ℝ} (w512847 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) (hns : w131407 ≤ 2 * Z) :
    w131407 * √(Δ / 2) ≤ Q / 25 := by
  have w019127 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := w019127.ne'
  have w307765 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos w019127 30)) hQ
  have w596267 : 40000 ≤ Z ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) w512847 8; norm_num at this; linarith
  have w900214 : 20000 ≤ Z ^ 20 := by
    have := pow_le_pow_left₀ (by norm_num) w512847 20; norm_num at this; linarith
  have w169846 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have w376242 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have ha : P ^ 2 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right w169846 (pow_nonneg w019127.le 30)
    have hb : P ^ 2 * Z ^ 10 * 20000 ≤ P ^ 2 * Z ^ 10 * Z ^ 20 :=
      mul_le_mul_of_nonneg_left w900214 (by positivity)
    have e : P ^ 2 * Z ^ 10 * Z ^ 20 = P ^ 2 * Z ^ 30 := by ring
    linarith
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg w307765.le (by linarith), ?_⟩
    have w376869 : 8 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      have hz : 40000 * Z ^ 2 ≤ Z ^ 10 := by
        have := mul_le_mul_of_nonneg_left w596267 (sq_nonneg Z)
        have e : Z ^ 2 * Z ^ 8 = Z ^ 10 := by ring
        linarith
      have := div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity : (0 : ℝ) < 40000 * Z ^ 2) hz
      have e : 8 * (Q ^ 2 / (40000 * Z ^ 2)) = Q ^ 2 / (5000 * Z ^ 2) := by ring
      linarith
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg w307765.le (by linarith)
      have e : Q * (Q - 20000 * P ^ 2 * Z ^ 10) = Q ^ 2 - 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      have e' : 4 * (Q * P ^ 2 * Z ^ 8) * (5000 * Z ^ 2) = 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      linarith
    have w033666 : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; ring
    rw [w033666]
    linarith
  calc w131407 * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
        mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
    _ = Q / 25 := by field_simp; ring

theorem w499764 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a b : w354910 L) (X : w131897 → w778835 E.w.D q) (n : E.S.X), E.w323743 m a q → E.w323743 m b q →
      w369767 X → w979548 m a b = 0 → w530770 (E.v153280 a q X) (E.v153280 b q X) ≤ (E.Z ^ k')⁻¹ → E.S.w907786 n = 0 →
      dist n v887503.o ≤ E.A * E.Z ^ 2 →
      E.S.b (E.ℛ.w293067 a q X) n + E.S.b (E.ℛ.w293067 b q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X) n := by
  intro k
  obtain ⟨c₀, hc₀⟩ := w776504 (L := L)
  refine ⟨4 * k + 24, max c₀ (4 * k + 30), fun E hE m q _ a b X n ha hb hX w156420 w418967 hvol hdist => ?_⟩
  have w636585 : E.v364617 c₀ := hE.mono (le_max_left _ _)
  have hcR : 4 * k + 30 ≤ E.w229224 := (le_max_right _ _).trans hE.1
  have w512847 := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w081952 : 1 ≤ E.Z := by linarith
  have hZT : E.Z ^ (4 * k + 30) ≤ E.sc.T :=
    (pow_le_pow_right₀ w081952 (le_max_right c₀ (4 * k + 30))).trans hE.2.1
  have w857782 : 1 ≤ E.sc.T := (one_le_pow₀ w081952).trans hZT
  have w404670 : 0 < E.sc.T := by linarith
  have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have hβ : E.Z ^ (4 * k + 30) ≤ E.g.β := hZT.trans ((le_self_pow₀ w857782 (by omega)).trans w874779)
  have w814361 : 0 < E.g.β := lt_of_lt_of_le (pow_pos w019127 _) hβ
  have hmem : ∀ {a' : w354910 L}, E.w323743 m a' q → (E.ℛ.w293067 a' q X, E.ℛ.w293067 a' q X) ∈ w156205 E.ℛ E.g :=
    fun hF => ⟨m, q, inferInstance, _, _, X, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.1, hF.2.2.2.2, hX, rfl⟩
  have w895458 : (E.ℛ.w293067 a q X).v463997 = 0 := (E.indep.size _ _ (hmem ha)).1.1
  have w172296 : (E.ℛ.w293067 b q X).v463997 = 0 := (E.indep.size _ _ (hmem hb)).1.1
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have w254702 : ∀ {a' : w354910 L}, E.w323743 m a' q → w225675 (E.ℛ.w293067 a' q X) ≤ E.Z := fun hF =>
    sq_le (w603083 _) w019127.le (hc₀ E w636585 m q _ X hF hX)
  have w630299 : w733139 E.w E.sc E.w229224 E.B m a := ⟨ha.1, ha.2.1, E.g, E.w654594, E.w989337, ha.2.2.2.1⟩
  have w802162 : w733139 E.w E.sc E.w229224 E.B m b := ⟨hb.1, hb.2.1, E.g, E.w654594, E.w989337, hb.2.2.2.1⟩
  have hip := v476373.w169249 E.ℛ (by omega) (by omega) w630299 w802162 ha.2.2.2.2 hX
  rw [w156420, sub_zero] at hip
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (4 * k + 24))⁻¹ := by
    have hT' : E.sc.T ≠ 0 := w404670.ne'
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg w404670.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos w404670 3) (pow_le_pow_right₀ w857782 (by omega)))
            (pow_nonneg w404670.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (4 * k + 30))⁻¹ := inv_anti₀ (pow_pos w019127 _) hZT
      _ ≤ (E.Z ^ (4 * k + 24))⁻¹ := inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w081952 (by omega))
  have w018517 : (E.Z ^ (4 * k + 24))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w081952)
  have w281819 : |w530770 (E.ℛ.w293067 a q X) (E.ℛ.w293067 b q X)| ≤ (E.Z ^ (4 * k + 24))⁻¹ := hip.trans w251178
  have hny := w254702 ha
  have hnz := w254702 hb
  have hns : w225675 (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X) ≤ 2 * E.Z := by
    have h1 := w909958 (E.ℛ.w293067 a q X) (E.ℛ.w293067 b q X)
    have h0 := w603083 (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X)
    have h2 := pow_le_pow_left₀ (w603083 _) hny 2
    have h3 := pow_le_pow_left₀ (w603083 _) hnz 2
    have h4 := (le_abs_self _).trans (w281819.trans w018517)
    exact sq_le h0 (by linarith) (by nlinarith)
  obtain ⟨P, hP⟩ : ∃ P, P = E.Z ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ w081952
  have hP0 : 0 < P := by linarith
  obtain ⟨Q, w880091⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have w341957 : E.g.β = Q * P := by rw [w880091, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have w853793 : P ^ 3 * E.Z ^ 30 ≤ Q := by
    have w248974 : E.Z ^ (4 * k + 30) = P ^ 3 * E.Z ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [w248974, w341957] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have w586233 : E.g.β * E.Z ^ (k + 7) = Q * P * (P * E.Z ^ 7) := by rw [w341957, pow_add, ← hP]
  have w463324 : E.Z ^ (4 * k + 24) = P ^ 4 * E.Z ^ 24 := by rw [pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * E.Z ^ (k + 7)).toNNReal with ht
  have w733085 : (t : ℝ) = Q * P * (P * E.Z ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg w814361.le (pow_nonneg w019127.le _)), w586233]
  have w846707 : 0 < t := by
    rw [← NNReal.coe_pos, w733085]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos w019127 30)) w853793) hP0)
      (mul_pos hP0 (pow_pos w019127 7))
  have w114966 := w920300.w379801.w337433 E.S.v485645 w895458 w172296 n hvol w846707
  have hD1 := w960044 E w895458 w172296 t
  have w750152 := w960044 E w172296 w895458 t
  rw [w044525 (E.S.v040221 (E.ℛ.w293067 b q X)), w044525 (E.ℛ.w293067 b q X)] at w750152
  try push_cast at w114966
  rw [w733085] at w114966 hD1 w750152
  have w579813 : w530770 (E.S.v040221 (E.ℛ.w293067 a q X)) (E.S.v040221 (E.ℛ.w293067 b q X)) ≤ (E.Z ^ (4 * k + 24))⁻¹ := w418967
  have hε : w530770 (E.S.v040221 (E.ℛ.w293067 a q X)) (E.S.v040221 (E.ℛ.w293067 b q X)) - w530770 (E.ℛ.w293067 a q X) (E.ℛ.w293067 b q X) ≤
      2 / (P ^ 4 * E.Z ^ 24) := by
    rw [← w463324, div_eq_mul_inv]
    linarith [neg_abs_le (w530770 (E.ℛ.w293067 a q X) (E.ℛ.w293067 b q X))]
  have hd : dist n v887503.o ≤ Q * P * E.Z * E.Z ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)
    rw [hA, w341957] at hdist
    exact hdist
  have w555016 : ((2 * t) • E.ℛ.w293067 a q X).v463997 = 0 := by rw [w560912.w064075, w895458, mul_zero]
  have w283573 : ((2 * t) • E.ℛ.w293067 b q X).v463997 = 0 := by rw [w560912.w064075, w172296, mul_zero]
  have w647932 := add_nonneg (w883580.w992500 E.S.v485645 w555016 w283573) (w883580.w992500 E.S.v485645 w283573 w555016)
  have w307765 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos w019127 30)) w853793
  have w777573 := w457518 w512847 hP1 w307765 hε hny hnz (add_le_add hD1 w750152)
  have w456038 := w079284 w512847 hP1 w307765 dist_nonneg hd
  have w475049 := w486988 w512847 hP1 w853793 w777573
  have w303567 := w867131 w512847 hP1 w853793 w777573 hns
  rw [← hP, ← w880091]
  have w948515 : E.S.b (E.ℛ.w293067 a q X) n + E.S.b (E.ℛ.w293067 b q X) n -
      dist n v887503.o ^ 2 / (2 * (Q * P * (P * E.Z ^ 7))) -
      (w883580.w316019 E.S.v485645 ((2 * t) • E.ℛ.w293067 a q X) ((2 * t) • E.ℛ.w293067 b q X) +
        w883580.w316019 E.S.v485645 ((2 * t) • E.ℛ.w293067 b q X) ((2 * t) • E.ℛ.w293067 a q X)) / (4 * (Q * P * (P * E.Z ^ 7))) -
      w225675 (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X) *
        √((w883580.w316019 E.S.v485645 ((2 * t) • E.ℛ.w293067 a q X) ((2 * t) • E.ℛ.w293067 b q X) +
          w883580.w316019 E.S.v485645 ((2 * t) • E.ℛ.w293067 b q X) ((2 * t) • E.ℛ.w293067 a q X)) / 2) ≤
      E.S.b (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X) n := w114966
  linarith [w456038, w475049, w303567, w948515]

end w920300.w541013.w481474

end
