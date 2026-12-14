module
public import P.M77574
public import P.M44782
public import P.M88508
import P.M77479
import P.M43272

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

def w888214 (x C K v w : ℕ) : w926654 := ⟨3, C * K * v * w553964 w, C * K * v * w553964 w, 0, x * v⟩

def w234013 (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (w196953 : Frame) (T h i₀ i₁ v₀ K n : ℕ), w038836 V w196953 x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : w926654), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    v505362 w196953 T h (i + 3) p W' (c₂ * N) (τ + C) w → v505362 w196953 T h i (w888214 x C K (W * N * w) w + p) W N τ (x * w)

private lemma w168299 (a b c : ℕ) : a + (b + c) = a + c + b := by
  omega

theorem v092244 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ w234013 x c c₂ C := by
  obtain ⟨l, hl, w741524⟩ := v155653.w637598
  obtain ⟨x, j, hxj, hx⟩ := v155653.w984360 e l
  obtain ⟨C₁, w527224⟩ := @transfer Val.v509967 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @w122496 Val.v509967 x C₁
  obtain ⟨C, w821773, w221389, w234689⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have w239942 : 1 ≤ l ^ 2 * (j + 1) ^ 5 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have w667311 : 1 ≤ l * (j + 1) * 2 ^ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨x, 64 * l ^ 2 * (j + 1) ^ 5, l * (j + 1) * 2 ^ j * 64, C,
    (by norm_num : 2 ≤ 64 * 1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 64 w239942), hx,
    (by norm_num : 2 ≤ 1 * 64).trans (Nat.mul_le_mul_right 64 w667311),
    w821773.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  intro V w196953 T h i₀ i₁ v₀ K n w579524 i W W' N k τ w p hi₀ hi₁ w624311 w648381 w524708 w653346 w310665 hW w689723 w665134 hv₀ w673740 HP
  obtain ⟨w948087, hΔ, w795835, w143865, w517172, hK0, C₀, C₀', β, φ, w869645, w070144, h1, h2, h3, hD⟩ := w579524
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; simp at w665134; omega)
  have w390048 : W ≤ 2 ^ T := le_trans (calc W = 1 * (W * 1) := by ring
    _ ≤ C * (W * N) := by gcongr; omega) w689723
  have w944431 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans w390048)
  have w734784 : C ≤ W := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
  have hw1 : 1 ≤ w := by omega
  have hlg : 1 ≤ w553964 w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hws : w ≤ K * w * w553964 w := calc w = 1 * w * 1 := by ring
    _ ≤ K * w * w553964 w := by gcongr; omega
  have hQ : ∀ i', i₀ ≤ i' → i' < i₁ → ∀ x' ≤ x + 1, w483981 w196953.D i' (w471669 K (x + 1) C₀ C₀' β w) x' w (K * w * w553964 w) :=
    fun i' a b x' hx' => w869645.2 V w196953.D i' w x' (w070144 i' a b) hD w653346 w310665 hx'
  have hI := HI V w196953.D i _ w _
    (v155653.w892574 (w232564 (hQ i hi₀ (by omega) x (by omega)) hws) (by gcongr; omega))
    fun x' hx' => w527224 V w196953.D (i + 1) _ x' w _ hx' (w023154 (hQ (i + 1) (by omega) (by omega) x' hx') hx' hws)
  have w950536 : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans w524708
  have w376869 : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans w524708
  have w351924 : τ + C₂ + 1 ≤ w := by
    have := Nat.le_mul_of_pos_left τ (show 0 < C by omega)
    rw [Nat.mul_succ] at w524708; omega
  have w744165 : C ≤ 2 ^ T * W * N := w734784.trans (calc W = 1 * W * 1 := by ring
    _ ≤ 2 ^ T * W * N := by gcongr; exact Nat.one_le_two_pow)
  have w318535 := v155653.w352737 (K := K) (β := β) (by omega) hw1 w744165
    (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3
  have w601501 := v155653.w399494 (U := C * K * (W * N * w) * w553964 w) w234689 hw1 hws
    (v155653.v032406 (by omega) hW (by omega) w665134) (by ring)
  intro Q J w613442 Kv _ _ _ _ w894379 w380577 w216465 w284176
  have H := v155653.w278476 (E := C₂ + 1) (σ := 2 ^ T * W * N / (8 * (x + 2))) hI
    (w948087.v121055 hi₀ (by omega) hi₁) Q J w613442 w894379 w380577 w624311 w216465 w648381 (by omega) (by omega) w950536
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans w689723))
    (v155653.w289564 w318535 (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => w741524 (i := i + 3) (τ := τ + C₂) (p := p) Q J' w894379
      (hJ'.trans (Nat.mul_le_mul_right N hxj)) w624311 ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW) w390048
      (by omega) w665134 w351924 (by omega) (by omega) w673740 HP
  refine v155653.w759721 (by simpa using w284176) (v155653.w205863 H (w168299 3 p.f670928 0) ?_ ?_
    (show 0 + (p.α + 0) ≤ 0 + p.α by omega) ?_)
  · exact (w168299 _ _ _).trans_le (Nat.add_le_add_right w601501.1 _)
  · exact (w168299 _ _ _).trans_le (Nat.add_le_add_right w601501.2 _)
  · exact le_of_eq (show W * (N * (x * w)) + (p.S + 0) = x * (W * N * w) + p.S by ring)

end
end w357961.v810778
