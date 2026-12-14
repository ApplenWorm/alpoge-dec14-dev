import P.M26648
import P.M59375
import P.M23577

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v033979
open w357961 w357961.w075803 NumberField w439130.E w439130.E.w541061
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

theorem w316807 (w024938 : w175935) {n a : ℕ} (hna : n ≤ a) :
    w731778 (w397788 n) n a (w223586 n a) := by
  rintro F _ _ T J w143720 h1 hτ rfl hι w513829
  have hk : 1 ≤ T.k := w143720.card.2.2
  have w963490 : T.k + 1 ≤ 20 * T.k ^ 4 := (w910032 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, w211589, hsN, w515400, hs⟩ := w700763 T.dep T.n a (20 * T.k ^ 4) w143720.ne w143720.dep hι hna (by omega)
  obtain ⟨-, w815056, w106705, hmN⟩ :=
    w910032 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN w515400
  have hH : v724991 T s (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) := ⟨w143720, hτ, w815056, w106705, w211589, hsN, hmN⟩
  intro M hM w354958
  have w632629 : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have w532320 : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg w532320 h
    linarith [w735406 M]
  have w426712 : w370835 M ≤ ((2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w815056) w632629)
  obtain ⟨q, hq, w423175, hy⟩ := w024938 F T s (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) J hH h1 w513829 M hM w426712
  have w281186 : 0 < J := w433755 q J hq w632629 w423175
  refine ⟨q, hq, w423175, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, w616357, w635249, hU, w617340, w934649, w205544, hR⟩ :=
    hy y e hV
  obtain ⟨w844260, w360284, hkp, w749022⟩ :=
    w628355 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl w515400 hsN w934649 w205544
  refine ⟨p, hp, w003181 p T.n τ, s.N * σ, hpq, w592668 w616357, hkp, w844260, w360284, fun y' hy' => ?_⟩
  have w166180 : ∀ v l', (q : v608917 p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => w183539 (w143720.dep l').1 (w143720.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have w597482 : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := w166180 T.o l'
    rw [hV.zero, hV.small T.o w143720.zero] at h
    simpa using h
  have w400446 := w132419 L hH (w596125 hτ w281186 hV) ξ Z w σ _ w597482 (hR _ w166180)
  obtain ⟨w308160, w675730⟩ := hs p W ζ ξ σ l Z w y' w635249 hU w617340 w749022 w205544
  intro r hr
  obtain ⟨hS, hK, w241465, w528902, w369475, hlen, w618899⟩ := w727035.w826203 T w143720 (20 * T.k ^ 4) (by omega) r hr
  have w350140 := w596125 hτ w281186 hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w370835 (y r.z f.ϖ) / J * f.g ∧ w370835 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have w860464 := w350140 f hf
    have h2' := w618899 f hf
    refine ⟨mul_nonneg w860464.1 h2'.1, ?_⟩
    have := mul_le_mul w860464.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨w819175, hC⟩ := w483629 r.pl (fun f => w370835 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have w032394 := w534971 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl w308160 w819175 hC w528902 w369475
  have w418078 : 0 < w640548 ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * w640548 ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w735657 : w756867 r.S = 1 := rfl
  have ht := w727035.w733290 r.pl (fun f => w370835 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (w914613 ξ Z w σ s _ r.S) (w914613 ξ Z w σ s _ f.P))
    (fun f => w919496.rel (w914613 ξ Z w σ s _ r.S) (w914613 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w957111 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w957111 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (w919496.rel (w914613 ξ Z w σ s _ r.S) (w914613 ξ Z w σ s _ (r.K T.o)))
    (w957111 p T.dep (s.N * σ) y' r.S (r.K T.o)) (w640548 ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) w418078 (by positivity) (fun f hf => (hc f hf).1)
    (w675730 _ _ hS hK (by rw [w735657]; omega))
    (fun f hf => ⟨w675730 _ _ hS (w618899 f hf).2.2.1 (by have := (w618899 f hf).2.2.2.1; rw [w735657]; omega),
      w675730 _ _ hS (w618899 f hf).2.2.2.2 (by rw [w735657]; show 1 + 1 ≤ _; omega)⟩)
    (w400446 r hr)
  exact ht.trans (add_le_add le_rfl w032394)

end w439130.w906888.v033979
