module

public import P.M57599
public import P.M78704
import P.M98439

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def v820467 (e x C C' : ℕ) : Prop := ∀ (V : Val) (w196953 : Frame) (T h i₀ i₁ v₀ K n : ℕ),
  w038836 V w196953 x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z →
    (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v →
    2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    w450218 w196953 T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩
      W (2 ^ (2 * k)) k

private lemma w949211 {a b c l : ℕ} (h : 1 ≤ l) :
    a + 2 * b * (l + 1) + c ≤ (a + 4 * b + c) * l := by
  nlinarith

private lemma w587554 {r l : ℕ} (h : 1 ≤ l) : l * (3 * r + 3 * (l + 1)) ≤ (3 * r + 6) * l ^ 2 := by
  nlinarith [Nat.mul_le_mul_left (r * l) h, Nat.mul_le_mul_left l h]

open w147677 in
theorem v879284 {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C)
    (h4 : x ≤ C) (h5 : 2 ≤ c₂) (H : w234013 x c c₂ C) (H' : w739545 x C C') : ∃ C'', v820467 e x C C'' := by
  have w040329 : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  obtain ⟨r, μ, w575353, μ2, hX, hA⟩ :=
    w127794 (32 * (2 * w383179 C + 1)) (4 * w383179 C + 2) (by omega) (by omega) (by omega) h2
  set A := 32 * (2 * w383179 C + 1) * c ^ r with w057948
  set P := w972846 C μ * 4 * c₂ ^ r with w513159
  set g := 2 * x + (C' + 1) + 11
  set G := g + x ^ r * w383179 C + 1 + 1 with hG
  set D1 := 8 * w972846 C μ * x ^ r * w383179 C with hD1
  set γ := r * C + 1 + P + g with hγ
  set δ := (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * G ^ 3 * D1 with hδ
  set C'' := γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C with hC
  refine ⟨C'', ?_⟩
  intro V w196953 T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi w425870 hk w881811 hz w605702 hk₀ w573381 hv' hv₀ hT'
  set l := Nat.log 2 T + 2 with hl
  set w := n * ((C' + 1) * (7 * T) ^ 5)
  set M := 2 ^ (2 * k) * (k + 1) with w588167
  rw [mul_assoc] at w573381
  obtain ⟨hF, -, w682172, n0, w905124, K0, -⟩ := id E
  have w166225 : 3 ≤ l := by have := Nat.log_pos (b := 2) (n := T) (by norm_num) (by omega); omega
  have hT : T ≤ 2 ^ l :=
    (Nat.lt_pow_succ_log_self (by norm_num) T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have lp : ∀ a ≤ C'', l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans w605702
  have w110838 : 0 < n + l ^ 2 := by omega
  have w839977 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ w110838).trans hk₀
  have hb := w827167 (x := x) (a := C' + 1) w166225 hT w905124
  have hw1 : (C' + 1) * (7 * T) ^ 5 ≤ w := Nat.le_mul_of_pos_left _ n0
  have hP : P + g * l ≤ γ * (n + l ^ 2) := by
    have : l ≤ n + l ^ 2 := (Nat.le_self_pow (n := 2) (by norm_num) l).trans (Nat.le_add_left _ _)
    calc _ ≤ P * (n + l ^ 2) + g * (n + l ^ 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ w110838) (Nat.mul_le_mul_left _ this)
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hy : x ^ (l + 1) * w * (x ^ r * (w383179 C * T)) ≤ 2 ^ ((g + x ^ r * w383179 C + 1) * l) := by
    calc _ ≤ 2 ^ (g * l) * (2 ^ (x ^ r * w383179 C * l) * 2 ^ l) := by
          rw [← mul_assoc (x ^ r)]
          exact Nat.mul_le_mul hb (Nat.mul_le_mul ((Nat.lt_pow_self (by norm_num)).le.trans
            (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by omega)))) hT)
      _ = _ := by ring
  have w505829 : w972846 C μ * (4 * (x ^ (l + 1) * w) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = P * (x ^ (l + 1) * w) := by rw [w513159]; ring
      _ ≤ 2 ^ P * 2 ^ (g * l) := Nat.mul_le_mul (Nat.lt_pow_self (by norm_num)).le hb
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hP
  have w276613 := v538031 (l := l + 1) (w₀ := w) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) H H' E (by omega) w040329 h4 (by omega)
    w575353 (by omega) hX (by omega) (Dvd.intro _ rfl)
    ((Nat.mul_le_mul_right _ (Nat.le_succ C')).trans hw1)
    (((by omega : T ≤ 7 * T).trans (Nat.le_self_pow (n := 5) (by norm_num) _)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hw1))
    (w459166 (by omega) hy)
    (by rw [mul_right_comm]; exact (Nat.mul_le_mul_right _ (by omega)).trans hk₀)
    ((Nat.le_add_right n _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    ((by omega : r * C + 1 ≤ γ).trans (Nat.le_mul_of_pos_right _ w110838)) w505829
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← w057948, ← hG, ← hD1] at w276613
  generalize w296089 : (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * (G ^ 3 * l ^ 3) * D1 = D at w276613
  have hA2 : 2 ≤ A := (by omega : 2 ≤ 32 * (2 * w383179 C + 1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  have w229152 : 4000 * (w383179 C + 1) ≤ D := by
    rw [← w296089, hD1]; unfold w972846
    have : 1 ≤ G ^ 3 * l ^ 3 := Nat.mul_pos (pow_pos (by omega) 3) (pow_pos (by omega) 3)
    have : 1 ≤ x ^ r := Nat.one_le_pow _ _ (by omega)
    calc 4000 * (w383179 C + 1) ≤ 3 * 10 ^ 8 * 1 * (8 * 1 * 1 * w383179 C) := by unfold w383179; omega
      _ ≤ _ := by gcongr <;> omega
  have w785565 : D ≤ lam := by
    rw [← w296089]
    calc _ ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * (G ^ 3 * l ^ 3) * D1 := by
          gcongr; exact w949211 (by omega)
      _ = δ * l ^ 4 := by rw [hδ]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hgr : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := w559141 h0 hA w881811 (by omega) (by omega)
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam := by
    have := (Nat.log_anti_left (n := k) (by norm_num) μ2).trans (Nat.log_mono_right (b := 2) hk)
    calc _ ≤ l * (3 * r + 3 * (l + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (3 * r + 6) * l ^ 2 := w587554 (by omega)
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hM : 0 < M := by positivity
  have w547309 : 2 ^ (T / 2 + k₀) ≤ v / M := (Nat.le_div_iff_mul_le hM).2 (by
    calc _ = 2 ^ (T / 2 + 2 * k + k₀) * (k + 1) := by rw [w588167]; ring
      _ ≤ 2 ^ (T / 2 + 2 * k + k₀) * T ^ C'' := Nat.mul_le_mul_left _
          ((by rw [sq]; have := Nat.mul_le_mul_left T (by omega : 2 ≤ T); omega :
            k + 1 ≤ T ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ v := hv')
  have w624778 : w907786 (v / M) k = v / M * M := by unfold w907786; rw [mul_assoc]
  have w911673 := Nat.div_mul_le_self v M
  have h7 := Nat.lt_div_mul_add (a := v) hM
  have w376869 : M ≤ v / M * M := Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow.trans w547309)
  rw [← w624778] at w911673 h7 w376869
  have w004267 : 2 * ((C' + 1) * v₀) ≤ v := by
    rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ (by omega)).trans hv₀
  have w168011 := Nat.mul_le_mul (Nat.mul_le_mul hgr w785565) w911673
  have w624951 := v005872 w276613 hF (by omega) (by omega) (by omega) hA2 w229152 (Nat.log μ k + 1) i (v / M) k hi
    (by omega) (Nat.lt_pow_succ_log_self (by omega) k) hk w547309 (by omega) (w168011.trans hT')
  have hK : K * _ ≤ z ^ 2 * lam * K * v := (Nat.mul_le_mul_left K w168011).trans_eq (by ring)
  exact w450218.mono w624951 (by unfold w926654.Le; exact ⟨hj, hK, Nat.mul_le_mul_right _ hK, le_rfl, w168011⟩)
    (w831214 hF hi w425870) ((Nat.le_div_iff_mul_le hM).2 w573381) le_rfl
    (Nat.le_mul_of_pos_left _ (by unfold w383179; omega))

end
end w357961.v810778
