import P.M86123
import P.M00169
import P.M92723
import P.M26061
import P.M38066
import P.M72736
import P.M08460
import P.M60108
import P.M30392
import P.M93694
import P.M36610

noncomputable section
namespace w403962.w180618
open w439130 w439130.w180618
open _root_.NumberField Polynomial D E
open v849713 (w371349)

section
variable {F : Type} [Field F] [NumberField F]

theorem w552000 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem w564298 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem w777673 (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : 1 ≤ w897473.w255201 G α β lam := by
  have h₁ : 0 ≤ v152075 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _
  have h₂ : 0 ≤ v088786 lam := Finset.sum_nonneg fun _ _ => w552000 _
  unfold w897473.w255201
  linarith [w552000 α, w552000 β, w564298 F]
end

theorem w222861 {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (w896554 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L))
    (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ w896554).trans
        (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans
        (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) :=
        hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

open w873140 in
theorem w377850 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ)
    (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k)
    (hs : s ≤ k) : E.w157367 ι κ φ n s k (max (w257939 n (w395421 a s n k))
        (w338964 a s n k))
      (w338964 a s n k) :=
  w895625.w749685 w846084.w550384 ι κ φ hι hκ hφ ha hak
      hn hnk hs
    (le_max_left _ _) (le_max_right _ _) fun T w441847 w536135 w630199 wf hτ hc hE sp => by
      have h := w420403 T w441847 _ _ wf hτ hc hE sp
      rw [w536135, w630199] at h
      exact h

def w989985 (a N d : ℕ) : ℕ :=
  w873140.w257939 2 (w395421 (10 * d) 1 2
      (w089526.w871630 (w210927 a N d)))
def w560409 (a N d : ℕ) : ℕ := w338964 (10 * d) 1 2
    (w089526.w871630 (w210927 a N d))

theorem w166170 (a N d : ℕ) (hd : 1 ≤ d) : w763284 d (Fin 5) (Fin 2) 2 1
    (w897473.w231904 a N d)
    (max (max (w989985 a N d) (w560409 a N d))
        ((10 ^ 4 * w210927 a N d ^ 8 * (w560409 a N d + 1)) ^ 2))
    ((w560409 a N d + 1 + 1) * w210927 a N d) := by
  have h5 := w319583 a N d
  have w378989 := w407240 a N d
  have w966832 : w897473.w231904 a N d ≤ w210927 a N d :=
      le_trans (Nat.le_self_pow (by norm_num) _)
      (w693281.w631426.1 _)
  have w755955 : w210927 a N d ≤ w210927 a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have w121855 : 1000 * w210927 a N d ≤ w089526.w871630 (w210927 a N d) := by
    unfold w089526.w871630; omega
  have hι : Fintype.card (w089526.w443265 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (w089526.w866719 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := w377850 (w089526.w443265 (Fin 5 × Fin d) Unit 1)
      (w089526.w866719 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (w089526.w871630 (w210927 a N d)) (by omega) (by omega)
        (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := w089526.w126023 (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1
      (w210927 a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact w693281.w631426.2 d (Fin 5) (Fin 2) 2 1
      (w897473.w231904 a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem w654211 {a N d J₀ Q : ℕ} (hO :
    w763284 d (Fin 5) (Fin 2) 2 1 (w897473.w231904 a N d) J₀ Q) :
    w371349 a N d (w183009 a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (w777673 G α β lam)
  change w351061.ht t ≤ ((w183009 a N d * (Q + 1) : ℕ) : ℝ) * w897473.w255201 G α β lam +
      (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have w513829 : (0 : ℝ) ≤ ((w183009 a N d * (Q + 1) : ℕ) : ℝ) * w897473.w255201 G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have w632629 : (J₀ : ℝ) ≤ w351061.ht t := by linarith
  have hc : ((w183009 a N d * (Q + 1) : ℕ) : ℝ) * w897473.w255201 G α β lam < w351061.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, w452882, m0, z, w796490, M, w303204, w417636, w551961, hz, hρ, hnx, hγ, w646646, hMk, hp⟩ :=
    w249427 a N d J₀ Q F hd G α β lam hD s t hst hc w632629
  obtain ⟨p, hpp, σ, w729626, hkp, -, w573381⟩ := hO F hd J z (w897473.w611698 w452882 m0) (fun _ => 0)
      (fun _ => w897473.w687239 a N + 1)
    (fun l => w796490 * w897473.w303618 a l) (fun _ => d * w897473.w687239 a N * w796490) M w303204
        w417636 hz hρ
    (fun j _ => ⟨le_trans (w669024 a N) (w101412 a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) w551961, hγ⟩)
    w646646 hMk
  have hk : w897473.w427858 a N < p := lt_of_le_of_lt (w101412 a N d) hkp
  obtain ⟨w161820, w779249, w713276⟩ := w897473.w874211 a N d
      (w897473.w231904 a N d) p σ w452882 m0 z w796490 w551961 (w056491 a N d) fun i => by
    obtain ⟨α', β', w952561, w736285, w730030, w254759, hxz, hx, hm, w000881⟩ := hp p (σ i) w729626 hkp
    exact w897473.w017148 a N p hk (w452882.map (MvPolynomial.map (σ i))) (σ i m0)
        (fun l => σ i (z l)) α' β' w952561 w736285 w730030 w254759 hxz
      hx hm w000881
  exact w713276 (w573381 w161820 w779249)

theorem w137123 {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : w098372 X 288 (2 * k + 2)) :
    w098372 X (3100000000000000 * d) (w873140.w257939 2 (w395421 (10 * d) 1 2 k)) ∧
      w098372 X (154000000 * d) (w338964 (10 * d) 1 2 k) := by
  have w687945 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : w098372 X (527040 * d) (w564828.w783123
      (10 * d) 1 2 k) :=
      (hk.pow _).mono h2 (by omega)
  have hE : w098372 X 4608 (w873140.w673512 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := w682212 hd hX hE
  have ho : E.w969710.v533259 2 * 530 = 1198860 := by
    unfold E.w969710.v533259 w847092
    norm_num
  unfold w338964 w395421 w482136 w400066 w873140.w257939
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize w564828.w783123 (10 * d) 1 2 k = R at hR ⊢
  generalize w873140.w885786 (50 * d) 2 (w873140.w673512 1 k) = D at hD ⊢
  have hm := (w098372.const (a := 100) w687945 2 (by norm_num)).mul (((hR.v639272 h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((w098372.const (a := 3) w687945 1 (by norm_num)).pow _)).pow _).mono h2
      (by omega),
    (((hm.pow 12).v639272 h2).mul hR).mono h2 (by omega)⟩

theorem w238596 : v406768 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := w336478 a N d ha hN w110546
  have hc := w302783 a N d ha hN w110546
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨w513829, hQ⟩ : w098372 _ _ (w989985 a N d) ∧ w098372 _ _ (w560409 a N d) :=
      w137123 w110546 hX ⟨hk⟩
  have h := w654211 (w166170 a N d w110546) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX w513829 hQ ⊢
  generalize w989985 a N d = J at w513829 h
  generalize w560409 a N d = Q at hQ h
  generalize w210927 a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : w098372 X 36 K := ⟨hK⟩
  have hS := (((w098372.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul
      (hQ.v639272 h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (w777673 G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((w098372.mk hc).mul ((((hQ.v639272 h2).v639272 h2).mul hK').v639272 h2)).mono h2 (by omega)).le
  · exact max_le (max_le (w513829.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le)
        (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (w896554 : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f')
    (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤
        X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := w222861 (T := T - B) (h := h - X ^ k * B) hX hH hL w896554 hY he hS (by linarith)
      (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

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
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (w564298 F) (by positivity)
      (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [w552000 t])
      (one_le_pow₀ (by linarith)))

theorem w205797 : w906751 := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, w167635⟩ := w836797 N F hN G hG
  have hT := w238596 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ v088786 G := Finset.sum_nonneg fun _ _ => w552000 _
  have hL := w564298 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have w963372 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast w110546)
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT w963372 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have w713293 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases w167635 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith)
        (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans
          (mul_le_mul_of_nonneg_right hc (by linarith [w552000 t])))

end w403962.w180618
