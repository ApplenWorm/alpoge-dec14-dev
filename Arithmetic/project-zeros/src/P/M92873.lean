module

public import P.M92805
public import P.M52190
public import P.M10655
public import P.M11071
public import P.M51302

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961.w080701

def _root_.w883580.w816080.w920945 (sc : w816080) : w816080 where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := sc.e
  τ := sc.τ / 2
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := sc.w746105
  w487912 := sc.w487912
  w935568 := sc.w935568
  w126749 := sc.w126749
  w174030 := sc.w174030
  w282656 := by have := sc.w282656; positivity
  w840497 := by have := sc.w282656; have := sc.w840497; linarith
  w659948 := sc.w659948

def _root_.w883580.w816080.w920846 (sc : w816080) : w816080 := sc.w920945.w920945

theorem w218267.w654594 {c : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hs : w218267 c B x sc h) (g : w566519)
    (hβ : g.β = h) (hK : (g.K : ℝ) ≤ sc.T) (w491383 : Real.exp (g.K * g.η) ≤ sc.T) (m : ℕ) (h1 : 1 ≤ m)
    (hm : m ≤ sc.n) : w111917 c (sc.w436387 m h1 hm) g := by
  subst hβ
  exact ⟨⟨hs.w174030, hs.w669941⟩, hK, w491383, hs.w712866, hs.w406919, hs.w659948, hs.w537392, hs.thin, hs.w272391⟩

theorem _root_.w883580.w178017.w514595.w819275 (w : w178017) {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (m : ℕ) (h1 : 1 ≤ m) (hm : m < sc.n) (ha : w849085 m a) (hY : 4 ≤ sc.Y) :
    ∃ J' : w.w514595 (sc.w436387 m h1 hm.le).w920846 q a, J'.Y = J.Y := by
  have hτ := sc.w282656
  have w597482 : (0 : ℝ) ≤ sc.Y := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w046396 : 10 * sc.Y ^ sc.n ≤ sc.τ * q := J.hat
  have w441764 : 4 * sc.Y ^ m ≤ sc.Y ^ sc.n := by
    obtain ⟨d, hd⟩ : ∃ d, sc.n = m + 1 + d := ⟨sc.n - m - 1, by omega⟩
    rw [hd, pow_add, pow_succ]
    have h1 : 1 ≤ sc.Y ^ d := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ sc.Y ^ m := pow_nonneg w597482 m
    have h3 : 4 * sc.Y ^ m ≤ sc.Y ^ m * sc.Y := by nlinarith
    have h4 : sc.Y ^ m * sc.Y ≤ sc.Y ^ m * sc.Y * sc.Y ^ d := le_mul_of_one_le_right (mul_nonneg h2 w597482) h1
    linarith
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩, ha, J.le_one, J.supp, ?_,
    J.w221366⟩, rfl⟩
  · have h := J.names X hX
    refine v052466.w953472.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
    obtain ⟨E', w745764, w418967⟩ := w920300.w180445.w697802 hX P hm.le hE
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have w773064 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _
    have w032394 : 2 * (sc.τ / 2 / 2) + 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
      have h3 : 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 3 * sc.τ / 10 := by
        rw [div_le_iff₀ hq]
        nlinarith
      linarith
    have w005286 : w239044 sc.τ E' (w136914 X) := w745764.mono w032394
    have hd := hQ E' w005286
    have hcone : w.v439092 P sc.n a E' = w.v439092 P m a E := by
      unfold w178017.v439092
      split_ifs with h7
      · rw [(Cone.w761562 (w.sys P h7) ha hm.le w005286.w405995).2]
        rw [show (v040221 (P : ℕ) m ∘ E') = E from funext w418967]
      · rfl
    rw [hcone] at hd
    exact hd
  · show 10 * sc.Y ^ m ≤ sc.τ / 2 / 2 * q
    nlinarith

theorem _root_.w883580.w178017.w514595.w225257 (w : w178017) {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (J : w.w514595 (sc.w436387 m h1 hm) q a) (ha : w849085 m a)
    (w046396 : 10 * sc.Y ^ sc.n ≤ sc.τ / 2 * q) : ∃ J' : w.w514595 sc.w920945 q a, J'.Y = J.Y := by
  have hτ := sc.w282656
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩,
    Cone.w329844.w650086 ha hm, J.le_one, J.supp, w046396, J.w221366⟩, rfl⟩
  have h := J.names X hX
  refine v052466.w953472.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
  have w636585 : w239044 sc.τ (fun ω => v040221 (P : ℕ) m (E ω)) (w136914 X) := by
    refine ⟨w551233.w185481 hm hE.w405995, le_trans (v724198.w344807 ?_) (le_trans hE.2 (by show sc.τ / 2 ≤ sc.τ; linarith))⟩
    intro ω w713276 heq
    apply w713276
    simp only [w398963] at heq ⊢
    rw [heq]
    exact w798970 hm _
  have hd := hQ _ w636585
  have hcone : w.v439092 P sc.n a E = w.v439092 P m a (fun ω => v040221 (P : ℕ) m (E ω)) := by
    unfold w178017.v439092
    split_ifs with h7
    · rw [(Cone.w761562 (w.sys P h7) ha hm hE.w405995).2]
      rfl
    · rfl
  show dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E) ≤ sc.e
  rw [hcone]
  exact hd


theorem v232698.v113546 {c : ℕ} {B x : ℝ} {sc : w816080} {h h' : ℝ} (hs : v232698 (c + 1) B x sc h) (hx : 1 ≤ x)
    (w420040 : h / 3 ≤ h') (w004599 : h' ≤ h) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) :
    w218267 c B x (sc.w436387 m h1 hm).w920846 h' := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w236722 : sc.T ^ c ≤ sc.T ^ (c + 1) := pow_le_pow_right₀ w857782 (Nat.le_succ c)
  have w735590 : 0 < sc.T ^ c := by positivity
  have hh : sc.T ^ (c + 1) ≤ h := hs.w712866
  have w070245 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ w857782
  have w133326 : 0 < h := by linarith
  have w857741 : 0 < h' := by linarith
  have w646872 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) w857782
  have hmono : (h' * sc.T) ^ c ≤ (h * sc.T) ^ (c + 1) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right w004599 (by linarith)) c).trans
      (pow_le_pow_right₀ w646872 (Nat.le_succ c))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x ^ c ≤ sc.T
    exact (pow_le_pow_right₀ hx (Nat.le_succ c)).trans hs.w487912
  · show m ≤ ⌈x⌉₊
    exact hm.trans hs.n_eq.le
  · show sc.e ≤ (sc.T ^ c)⁻¹
    exact hs.w174030.trans (inv_anti₀ w735590 w236722)
  · show h'⁻¹ ≤ sc.τ / 2 / 2
    have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) w420040
    have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
    have h5 : 0 < h⁻¹ := inv_pos.mpr w133326
    have w911673 := hs.w422166
    have h7 : 100 * h⁻¹ ≤ 100 * sc.T * h⁻¹ := by nlinarith
    linarith
  · show sc.T ^ c ≤ h'
    have h7 : sc.T ^ (c + 1) = sc.T ^ c * sc.T := pow_succ _ _
    nlinarith
  · show (h' * sc.T) ^ c ≤ sc.lo
    exact hmono.trans hs.w406919
  · show (h' * sc.T) ^ c ≤ sc.ω.Λ
    exact hmono.trans hs.w659948
  · exact hs.w537392
  · show sc.ω.v820467 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
    intro P hP
    obtain ⟨ha, hb⟩ := hs.thin P hP
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
    linarith [inv_anti₀ w735590 w236722]
  · exact hs.w272391
  · exact hs.w771002
  · show (h' * sc.T) ^ c ≤ sc.G
    exact hmono.trans hs.w919198
  · show sc.G ^ c ≤ sc.ω.Λ
    have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.w935568]
    exact (pow_le_pow_right₀ hG (Nat.le_succ c)).trans hs.w445622


theorem v232698.w704563 {c : ℕ} {B x : ℝ} {sc : w816080} {h h' : ℝ} (hs : v232698 (c + 1) B x sc h)
    (w420040 : h / 3 ≤ h') : sc.T * h'⁻¹ ≤ sc.τ / 2 / 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w070245 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ w857782
  have w133326 : 0 < h := by linarith [hs.w712866]
  have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) w420040
  have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
  have h5 : 0 < h⁻¹ := inv_pos.mpr w133326
  have w911673 := hs.w422166
  have w376869 : sc.T * h'⁻¹ ≤ sc.T * (3 * h⁻¹) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

def _root_.w883580.w816080.w116905 (sc : w816080) (e' : ℝ) (h0 : 0 < e') (h1 : e' ≤ 1 / sc.T)
    (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ) : w816080 where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := e'
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := sc.w746105
  w487912 := sc.w487912
  w935568 := sc.w935568
  w126749 := h0
  w174030 := h1
  w282656 := sc.w282656
  w840497 := h2
  w659948 := h3

theorem v232698.w116905 {c : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hs : v232698 c B x sc h) (e' : ℝ) (h0 : 0 < e')
    (h1 : e' ≤ 1 / sc.T) (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ)
    (he : e' ≤ (sc.T ^ c)⁻¹) : v232698 c B x (sc.w116905 e' h0 h1 h2 h3) h :=
  ⟨hs.w487912, hs.n_eq, he, hs.w669941, hs.w422166, hs.w712866, hs.w406919, hs.w659948, hs.w537392, hs.thin, hs.w272391,
    hs.w771002, hs.w919198, hs.w445622⟩

end w920300
