import P.M61789
import P.M05686
import P.M95433
import P.M02305
import P.M98521
import P.M34390
import P.M23852
import P.M50793
import P.M14635
import P.M28875
import P.M02763
import P.M95515
import P.M62478
import P.M91550
import P.M61570
import P.M83964

noncomputable section
namespace w439130.w577750
open NumberField Polynomial D E v849713

def v088870 (a N d : ℕ) : ℕ := w873140.w262951 (w873140.w693083 w873140.w257939) (10 * d) 1 2
  (w735106.w093005 (w210927 a N d))

theorem w166170 (a N d : ℕ) (hd : 1 ≤ d) : w763284 d (Fin 5) (Fin 2) 2 1 (w040448 a N d)
    (max (v088870 a N d) ((10 ^ 4 * w210927 a N d ^ 8 * (v088870 a N d + 1)) ^ 2))
    ((v088870 a N d + 1 + 1) * w210927 a N d) := by
  have w245801 := w873140.w244005 w846084.w550384 _ (w873140.w763049 @w873140.w457980 _
    (w873140.w177196 w873140.w724269 (w873140.w213048 @E.w969710.w323943)))
  have h5 := w319583 a N d
  have w378989 := w407240 a N d
  have w966832 : w040448 a N d ≤ w210927 a N d := le_trans (Nat.le_self_pow (by norm_num) _) (w054233.1 _)
  have w755955 : w210927 a N d ≤ w210927 a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have w121855 : 1000 * w210927 a N d ≤ w735106.w093005 (w210927 a N d) := by unfold w735106.w093005; omega
  have hι : Fintype.card (w735106.w056039 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (w735106.w844196 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := w245801 (w735106.w056039 (Fin 5 × Fin d) Unit 1) (w735106.w844196 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (w735106.w093005 (w210927 a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := w502942 (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (w210927 a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact w054233.2 d (Fin 5) (Fin 2) 2 1 (w040448 a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

section
variable {F : Type} [Field F] [NumberField F]

theorem w552000 (x : F) : 0 ≤ w351061.ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem w564298 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem w777673 (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : 1 ≤ w593161 G α β lam := by
  have h₁ : 0 ≤ v152075 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _
  have h₂ : 0 ≤ v088786 lam := Finset.sum_nonneg fun _ _ => w552000 _
  unfold w593161
  linarith [w552000 α, w552000 β, w564298 F]
end

theorem w423768 : w448908 fun a N d => w183009 a N d + 1 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hlt
  have h1 := w777673 G α β lam
  change (((w183009 a N d + 1) * (J₀ + Q + 1) : ℕ) : ℝ) * w593161 G α β lam < _ at hlt
  refine w195046 w172623 w326318 a N d J₀ Q F hd G α β lam hD s t hst
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul (by omega) (by omega))) (by linarith)) hlt)
    (le_trans ?_ hlt.le)
  refine le_trans (Nat.cast_le.2 ?_) (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem w238596 : v406768 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  refine (w108470 w423768 w017148 w566367 (w166170 a N d w110546) F hd G α β lam hD s t hst).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (w777673 G α β lam)))
  obtain ⟨hK, -, hk⟩ := w336478 a N d ha hN w110546
  have hc := w302783 a N d ha hN w110546
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  rw [cast, ← Nat.cast_pow, Nat.cast_le]
  have hT : w098372 _ _ (v088870 a N d) := w353244 w110546 hX ⟨hk⟩
  generalize 15 * a * N * d = X at hK hc hX hT ⊢
  generalize v088870 a N d = T at hT ⊢
  generalize w210927 a N d = K at hK ⊢
  have h2 : 2 ≤ X := by omega
  have hK' : w098372 X 36 K := ⟨hK⟩
  have w513829 := (((w098372.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hT.v639272 h2)).pow 2
  have hmax : w098372 X (6300000000000000 * d) (max T ((10 ^ 4 * K ^ 8 * (T + 1)) ^ 2)) :=
    ⟨max_le (hT.mono h2 (by omega)).le (w513829.mono h2 (by omega)).le⟩
  have hQ : w098372 X (6300000000000000 * d) ((T + 1 + 1) * K) := (((hT.v639272 h2).v639272 h2).mul hK').mono h2 (by omega)
  exact ((((w098372.mk hc).v639272 h2).mul ((hmax.add h2 hQ).v639272 h2)).mono h2 (by omega)).le

theorem transfer {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (w896554 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L)) (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ w896554).trans (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) := hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

theorem w604577 : w443143 := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf w795580 s t hst
  obtain ⟨G, α, β, lam, hD, hS, w167635⟩ := w174230 N m a F hN ha hm f hf w795580
  have hT := w238596 a N d F hd G α β lam hD s t (w167635 s t hst)
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w944736 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ v074802 f := Finset.sum_nonneg fun _ _ => w552000 _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 7 * 10 ^ 15 * d + 2 * 1 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  refine transfer hX hH (w564298 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e) he
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [w552000 t]) (one_le_pow₀ (by linarith)))

theorem w205797 : w906751 := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, w167635⟩ := w836797 N F hN G hG
  have hT := w238596 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ v088786 G := Finset.sum_nonneg fun _ _ => w552000 _
  have hL := w564298 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have w963372 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast w110546)
  have he : 7 * 10 ^ 15 * d + 2 * 6 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  generalize (15 : ℝ) * N * d = X at hT w963372 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have w713293 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases w167635 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl he (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [w552000 t])))

end w439130.w577750
