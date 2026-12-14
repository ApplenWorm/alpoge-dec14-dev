module

public import P.M33897
public import P.M32845
import P.M60497
import P.M92213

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

def w789624 (C K L v u : ℕ) : w926654 :=
  ⟨3 * L, C * K * L * v * w553964 u, C * K * L * v * w553964 u, 0, C * L * v⟩

def w739545 (x C C' : ℕ) : Prop := ∀ (V : Val) (w196953 : Frame) (T h i₀ i₁ v₀ K n : ℕ), w038836 V w196953 x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → v505362 w196953 T h i (w789624 C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem w717044 {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : w234013 x c c₂ C) :
    ∃ C', w739545 x C C' := by
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  refine ⟨(8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : (8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48 = C'
  intro V w196953 T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW w573381 hv₀ hT
  obtain ⟨hF, -, w744651, -, -, K0, -⟩ := id E
  have hx : 64 * c ≤ x :=
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  rw [← hS] at hw
  have w654594 : ∀ a ≤ C', a * S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have w176785 : C ≤ C * S := Nat.le_mul_of_pos_right _ (by omega)
  have tags : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C' * S ^ 5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr : C * (k + 2 * C + 5 + 6) ≤ w :=
    calc _ ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact w654594 _ (by omega)
  have many : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) w573381
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = K * v * w553964 (x ^ L * w) := ⟨_, rfl⟩
  have w280421 : v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (w714973.w742563 _))
  have all := w714973.v005872 (M := A * y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k + 2 * C + 5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (w654594 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) w280421) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have w353121 : (L + 1) * (A * y) ≤ C' * K * L * v * w553964 (x ^ L * w) :=
    calc (L + 1) * (A * y) ≤ 2 * L * (A * y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A * (L * y) := by ring
      _ ≤ C' * (L * y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact w714973.w746408 all ⟨le_rfl, w353121, w353121, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.v121055 hi (by omega) hi')

def w339253 (x C C' : ℕ) : Prop := ∀ (V : Val) (w196953 : Frame) (T h i₀ i₁ v₀ K n : ℕ), w038836 V w196953 x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    w839467 w196953 T h i (w789624 C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem w425586 {x C C' : ℕ} (h1 : 2 ≤ x) (H : w739545 x C C') : ∃ C'', w339253 x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hC'' : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = C''
  intro V w196953 T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN w573381 hv₀ hT
  obtain ⟨hF, -, w744651, n0, w905124, K0, -⟩ := id E
  have w857491 : ∀ e ≤ C'', (τ + T) ^ e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0 : 0 < u := w857491 0 (by omega)
  have w373012 : v / u * u ≤ v := Nat.div_mul_le_self v u
  have w403459 : v / u ≤ v := Nat.div_le_self v u
  have small : ∀ a ≤ C'', a * v ≤ 2 ^ T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have w641148 : ∀ e ≤ 3 * T / 4 + C'', 2 ^ e * u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans w573381
  obtain ⟨W, k, hk, hW, red⟩ := w714973.w023256 (V := V) (w196953 := w196953) (h := h) (i := i) w744651
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (w641148 _ (by omega)))
    (by have := small 16 (by omega); omega) (w857491 12 (by omega)) w373012 (by have := small 1 (by omega); omega)
  have hL' : Nat.log 2 k + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, w247127, w187560, w850106, w392929⟩ := w714973.w623614 (x := x) (C := C') (u := u) (by omega) (by omega) n0 w905124 (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (w857491 _ (by omega)))
  generalize hl : Nat.log 2 k + 1 = l at hL' w187560 w850106
  have inner := H V w196953 T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans w392929) w247127
    (calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hW w850106
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := by omega)
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ k * (2 * u) := Nat.mul_le_mul_left _ w850106
      _ = 2 ^ (T / 2 + C' + k + 1) * u := by ring
      _ ≤ v := w641148 _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.v121055 hi (by omega) (show i + 3 * l ≤ i₁ by omega)) (w714973.w013334 inner le_rfl le_rfl le_rfl w187560)
  have w280421 : v ≤ K * L * v * w553964 u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (w714973.w742563 u))
  have w353121 : C' * K * l * (49152 * v) * w553964 (x ^ l * w) + 10 ^ 19 * v ≤ C'' * K * L * v * w553964 u + 0 :=
    calc C' * K * l * (49152 * v) * w553964 (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * w553964 u) + 10 ^ 19 * (K * L * v * w553964 u) := by
          gcongr; exact (w714973.w168669 w850106).trans (w714973.w533282 u)
      _ = (393216 * C' + 10 ^ 19) * (K * L * v * w553964 u) := by ring
      _ ≤ C'' * (K * L * v * w553964 u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine w714973.w115250 out ⟨?_, w353121, w353121, le_rfl, ?_⟩ (hF.v121055 hi (by omega) hi')
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  · calc C' * l * (49152 * v) + 0 = 49152 * C' * l * v := by ring
      _ ≤ C'' * L * v := by gcongr; omega

end
end w357961.v810778
