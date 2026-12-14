import P.M03919
import P.M11843
import P.M39754
import P.M24715
import P.M54510

namespace w439130.w906888
open w357961 w439130.E w439130.E.w541061
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

theorem w763049 : w861263 := by
  intro D P hD hP F _ _ T J w143720 w225198 hτ w513829
  have hk : 1 ≤ T.k := w143720.card.2.2
  have w963490 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, w211589, hsN, w515400, hs⟩ := hD T.dep T.n k' w143720.ne w143720.dep
    (by have := w143720.card.1; omega) (by have := w143720.card.2.1; omega)
  obtain ⟨-, w815056, w106705, hmN⟩ := w910032 T.k (D k') m s.A s.N hk rfl hsA hsN w515400
  have hH : v724991 T s m := ⟨w143720, hτ, w815056, w106705, w211589, hsN, hmN⟩
  intro M hM w354958
  have w632629 : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((w735406 M).trans w354958) (by exact_mod_cast hk)
  have w426712 : w370835 M ≤ (m : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w815056) w632629)
  obtain ⟨q, hq, w423175, hy⟩ := hP F T s m J hH w225198 w513829 M hM w426712
  have w281186 : 0 < J := w433755 q J hq w632629 w423175
  refine ⟨q, hq, w423175, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, w616357, w635249, hU, w617340, w934649, w205544,
    hR⟩ := hy y e hV
  obtain ⟨w844260, w360284, hkp, w498045⟩ := w628355 T.k (D k') m p s.N σ hk rfl w515400 hsN w934649 w205544
  refine ⟨p, hp, w003181 p T.n τ, s.N * σ, hpq, w592668 w616357, hkp, w844260, w360284,
    fun y' hy' => ?_⟩
  have w166180 : ∀ v l', (q : v608917 p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    w183539 (w143720.dep l').1 (w143720.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have w597482 : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := w166180 T.o l'
    rw [hV.zero, hV.small T.o w143720.zero] at h
    simpa using h
  have w535351 := w596125 hτ w281186 hV
  have w400446 := w132419 L hH w535351 ξ Z w σ _ w597482 (hR _ w166180)
  obtain ⟨w308160, w675730⟩ := hs p W ζ ξ σ l Z w y' w635249 hU w617340 w498045 w205544
  have w418078 : 0 < w640548 ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le w308160) (Nat.cast_nonneg _)
  have hatom : ∀ a : w667447 T.ι T.V, w756867 (w689164.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, w241465, w528902, w369475, hlen, w618899⟩ := w727035.w826203 T w143720 k' (by omega) r hr
  have w735657 : w756867 r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ w370835 (y r.z f.ϖ) / J * f.g ∧
      w370835 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨w579870, w110546⟩ := w535351 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := w618899 f hf
    have w809222 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg w579870 hg0,
      ((mul_le_mul w110546 hgk hg0 zero_le_one).trans_eq (one_mul _)).trans w809222⟩
  obtain ⟨w819175, hC⟩ := w483629 r.pl (fun f => w370835 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have w032394 := w534971 T.k (D k') m _ r.γ _ hk rfl w308160 w819175 hC w528902 w369475
  have ht := w727035.w733290 r.pl (fun f => w370835 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (w914613 ξ Z w σ s _ r.S) (w914613 ξ Z w σ s _ f.P))
    (fun f => w919496.rel (w914613 ξ Z w σ s _ r.S)
      (w914613 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w957111 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w957111 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (w919496.rel (w914613 ξ Z w σ s _ r.S) (w914613 ξ Z w σ s _ (r.K T.o)))
    (w957111 p T.dep (s.N * σ) y' r.S (r.K T.o)) (w640548 ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) w418078 (by positivity) (fun f hf => (hc f hf).1)
    (w675730 _ _ hS hK (by rw [w735657]; omega))
    (fun f hf => by
      obtain ⟨-, -, w348334, w595572, w553709⟩ := w618899 f hf
      exact ⟨w675730 _ _ hS w348334 (by rw [w735657]; omega),
        w675730 _ _ hS w553709 (by rw [w735657, hatom]; omega)⟩)
    (w400446 r hr)
  exact ht.trans (add_le_add le_rfl w032394)

end w439130.w906888
