module

public import P.M72769
public import P.M75886
import P.M34873
import P.M60069
import P.M42591
import P.M69753

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : w441728 → w049791 → ℕ → Prop}

lemma w737117.v419109 : w737117 hyp D D 0 1 1 := w058090.2 fun c => ⟨c + 1, 0, w359270.v419109 c⟩

lemma w737117.trans {e e' l l' w w'} (h : w737117 hyp D D' e l w) (h' : w737117 hyp D' D'' e' l' w') (w308160 : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : w737117 hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine w058090.2 fun c => ?_
  obtain ⟨a, f, first⟩ := w058090.1 h c
  obtain ⟨b, g, second⟩ := w058090.1 h' a
  obtain ⟨m, t, hc⟩ := w971731 w308160 hl hw0 a b
  exact ⟨t, g + f, first.trans second hc w308160 hw0.le hw⟩

theorem w637586 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : w737117 hyp D (Σ _ : D, Fin r) 0 2 1 :=
  w058090.2 fun c => (w613669 D hr c).imp fun t h => ⟨0, h⟩

theorem w362792 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w679305 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    w737117 hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := w359609 hh D hD
  exact ⟨w557457 D (Fin σ), inferInstance, pos, size, w058090.2 move⟩

theorem w918861 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ v188849 k) {f₁ : G₁ → Equiv.Perm (v188849 k)}
    {fl : G → Equiv.Perm (v188849 k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w619460 𝓕 p j fl β ld)
    (hR : w056596 f₁ (card G) β (ld + 1) lam) : w737117 hyp D (w580425 G₁ G) 1 (192 * lam + 24) 1 :=
  w058090.2 (w573326 D hk port hh hR)

lemma w883369 {e l w} (h : w737117 hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, w565168 hyp D c f e := by
  obtain ⟨c, f, move⟩ := w058090.1 h 0
  obtain ⟨C, hC⟩ := move.w883369 hl hw
  exact ⟨C, f, hC⟩

private lemma w863644 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w679305 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      w737117 hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using w737117.v419109⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', w521622, w632427⟩ := w362792 hh D' pos
    refine ⟨D'', inferInstance, pos', w521622.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans w632427 (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma w688946 {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have w903956 : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact v638756 exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul w903956 hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma w961101 {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ v188849 k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have w420255 : card (Σ _ : D, Fin r) = card D * r := by simp
  have w997379 : card (v188849 k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [w420255]
    nlinarith
  · rw [Fintype.card_prod, w420255, w997379, Fintype.card_bool]
    linarith

theorem w492865 (hC : w162142) : w058635 := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have w755921 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG w654377 hβ w760782 => ?_⟩
  obtain ⟨f₁, w903956⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ w760782
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have w677802 : card (w580425 (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [w965624, Fintype.card_fin]
    ring
  have w587974 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := w863644 (hyp := fun 𝓕 p j => w679305 𝓕 p j ∧ w619460 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (w580425 (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := w961101 pos (w688946 (by norm_num) hk w654377 (w677802 ▸ size))
  have round := (stars.trans (w637586 D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (w918861 _ fill port (fun _ _ _ => And.right) w903956) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := w883369 round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end w357961.v810778.v900361
