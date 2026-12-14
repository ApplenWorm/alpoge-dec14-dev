module

public import P.M97024
public import P.M31428
public import P.M28351
public import P.M85688
public import P.M55193
import P.M46599
import P.M44056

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

structure w655722 (𝓛 : w412838) (V : Val) (w196953 : Frame) (p : w926654)
    (y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186 : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.f670928
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : w196953.H 0 = h
  H1 : w196953.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : w196953.H (r - 1) = h
  Hw : ∀ j, w196953.H j < 2 ^ w
  ok : V.v364617 w196953.D 0 r
  w747348 : card V.w229600 * 2 ^ V.a ≤ 2 ^ b
  w583709 : 2 * w196953.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  w744651 : 10 ^ 8 ≤ 𝓛.T
  w067630 : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (w488929 + 1) * (card 𝓛.w376745 + 1)) * 𝓛.T ^ 5 ≤ x
  w838305 : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.w609625
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.w609625) +
    10 ^ 4 * 2 ^ 𝓛.l * ((w488929 + 𝓛.l + 𝓛.H + 2) * card 𝓛.w376745 + (𝓛.l + 2) * card 𝓛.w836223) ≤ w763186
  w247127 : (10 ^ 5 * (w763186 + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + w196953.D < 2 ^ w
  w917848 : 10 ^ 7 * (10 ^ 5 * (w763186 + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.v921748 + 𝓛.T) ≤ y
  w312839 : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.w342685
  c1 : h / w196953.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.w836223 * 2 ^ (𝓛.l + 1) + card 𝓛.w376745 * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  w021248 : card 𝓛.w464435 * (card 𝓛.w812906 * 2 ^ (𝓛.l + 1) + w383109) * 2 ^ 𝓛.T + m₃ ≤ m₁
  w542764 : (𝓛.H + 3) * (g + m₁) ≤ c
  w737610 : (m + p.cm) * 2 ^ 𝓛.T + h / w196953.D + 1 ≤ m₃
  w676341 : (𝓛.H + 4) * (g + m₃) + w196953.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.w376745 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ w196953.s
  w464261 : 4 * r * (2 * (w196953.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.w836223 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.w376745 * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ w196953.Δ

section
open w545467
variable {𝓛 : w412838} {V : Val} {w196953 : Frame} {p : w926654} {y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186 : ℕ}
  (n : w655722 𝓛 V w196953 p y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186)
include n

private lemma w655722.w917690 (hψ : 𝓛.w473265) (hn : 𝓛.w508093 w488929)
    {w720778 : Fin (𝓛.H + 1) → (v188849 𝓛.T → 𝓛.w775528 ⊕ Bool × 𝓛.w609625 → F) → w654877}
    (hB : ∀ j, w152878 (p.s + card 𝓛.w609625) p.α (w720778 j)) :
    ∃ U : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, @w851932 Val.v509967 _ _ y U ∧ ∀ w682678 : v853187 𝓛 x, ∃ δ : w732442 𝓛, ∀ xl w804753,
      w403448 w196953.H 1 (v317341 h * U (v674623 δ xl w804753)) = v777704 (xl = w804753) / 2 +
        w403448 w196953.H r (v317341 h * w682678.v489398 (w395860 δ) (fun j z a b => w720778 j (v769418 z a b)) xl w804753) := by
  have w925393 := (w826525 hψ hn n.cells n.w744651 n.w067630 n.x1 n.w838305 w720778 hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, w107972⟩ := w099962 (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.w247127
    (by have := n.w583709; omega) (w104455 n.ok n.w747348 n.w583709 w925393)
  obtain ⟨U, hU, hδ⟩ := w814154 (h₀ := h₀) (y := y) hΨ n.w312839 (by
    have h1 := n.w917848
    have h2 := n.w744651
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun w682678 => (hδ w682678).imp fun δ H xl w804753 => ?_⟩
  have h0 := w235106 (H := w196953.H) (by rw [n.H0, n.hh]; omega)
  have h1 := w107972 w682678 (v674623 δ xl w804753)
  simp only [w028228, w015909, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, v317341, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = w804753
  · simp [q]; field_simp
  · simp [q]

private lemma w655722.split {E : (𝓛.w102026 → F) → w654877} (hψ : 𝓛.w473265) {U : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877} {w682678 : v853187 𝓛 x}
    (H : ∀ L : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, (∀ z, w988864 0 1 (L z)) → ∑ z, w225675 w196953.D (L z) ≤ 2 ^ c₁ →
      w217070 (2 * k₀ / 2 ^ w196953.s) (w403448 w196953.H 1 (∑ z, L z * U z))
        (w403448 w196953.H (1 + k₀) (∑ z, L z * ∑ κ, v777704 (w682678.good κ) * (w682678.w758493 κ).val E (𝓛.w343252 z))))
    (δ : w732442 𝓛) (xl w804753 : 𝓛.w421579) :
    w217070 (2 * k₀ / 2 ^ w196953.s) (w403448 w196953.H 1 (v317341 h * U (v674623 δ xl w804753))) (w403448 w196953.H (1 + k₀)
      (v317341 h * w682678.v489398 (w395860 δ) (fun _ z a b => 𝓛.v382616 (w174206 E) z * v777704 (a = b)) xl w804753)) := by
  have h1 := H (fun z => v777704 (z = v674623 δ xl w804753) * v317341 h) (fun z => (w849728.v777704 _).f670928.mul (w185803 h)) (by
    rw [Fintype.sum_eq_single (v674623 δ xl w804753) fun z hz => by simp [hz]]
    simpa using w713432 (w095301 w196953.w975546 h) n.c1)
  simp only [mul_assoc, w967944] at h1
  have hl := w015909 δ xl w804753 0
  have hr := w015909 δ xl w804753 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [w530866 w682678 hψ n.cells, w028228] at h1
  change w217070 _ _ (w403448 _ _ (_ * w682678.v489398 _ _ (𝓛.w755921 0 _) (𝓛.w755921 1 _))) at h1
  rwa [hl, hr] at h1
end

open w545467 in
theorem w400053 {𝓛 : w412838} {V : Val} {w196953 : Frame} {p : w926654} {y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186 : ℕ}
    (n : w655722 𝓛 V w196953 p y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186) {E : (𝓛.w102026 → F) → w654877} (hψ : 𝓛.w473265)
    (hn : 𝓛.w508093 w488929) (hE : ∀ z, w225675 w196953.D (E z) ≤ 2 ^ w383109 ∧ w988864 0 (1 + k₀) (E z))
    (w542889 : ∀ f : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, @w851932 Val.v509967 _ _ y f →
      ∃ w682678 : v853187 𝓛 x, ∀ L : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, (∀ z, w988864 0 1 (L z)) → ∑ z, w225675 w196953.D (L z) ≤ 2 ^ c₁ →
        w217070 (2 * k₀ / 2 ^ w196953.s) (w403448 w196953.H 1 (∑ z, L z * f z))
          (w403448 w196953.H (1 + k₀) (∑ z, L z * ∑ κ, v777704 (w682678.good κ) * (w682678.w758493 κ).val E (𝓛.w343252 z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      w274266 w196953 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid w675626 hmid w460165 using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose w720778 hB w109975 w555291 using fun j : Fin (𝓛.H + 1) =>
    (w460165 j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.f670928) (by omega) (by have := hj j p.f670928; omega)).v758983 𝓛.w609625 n.faces
  obtain ⟨U, hU, hδ⟩ := n.w917690 hψ hn hB
  obtain ⟨w682678, w895930⟩ := w542889 U hU
  obtain ⟨δ, hδ⟩ := hδ w682678
  have g1 := n.g1
  have w021248 := n.w021248
  have w737610 := n.w737610
  have w676341 := n.w676341
  rw [add_mul] at g1 w737610
  have w137912 : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left w737610)
  have hΓ : card 𝓛.w141995 ≤ 2 ^ g := w911398.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.w421579 ≤ 2 ^ g := w927975.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + w196953.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at w676341; omega
  have w070603 : ∀ j z (a b : v188849 𝓛.T → 𝓛.w609625 → F), w225675 w196953.D (mid j z * v777704 (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    w917396 (w713432 (hmid j z).1 (by omega)) (w849728.v777704 _)
  have w873719 : ∀ j z (a b : v188849 𝓛.T → 𝓛.w609625 → F), w988864 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * v777704 (a = b)) :=
    fun j z a b => (hmid j z).2.mul (w849728.v777704 _).f670928
  have w731399 := w222753 w682678 (w395860 δ) h (r := r) (fun j => w422113 (w675626 j)) (by omega) (by omega)
    (fun j z a b => (w657803 (fun z => (hE z).2) z).mul (w849728.v777704 _).f670928) w873719
    (fun j z a b => w917396 (w713432 (w060291 (fun z => (hE z).1) z) (by omega)) (w849728.v777704 _))
    (fun j z a b => w713432 (w070603 j z a b) (by omega)) (by omega) hΓ hS n.w542764
  have pure := w134147 w682678 (w395860 δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (w873719 j z a b).mono le_rfl (by have := hj j k₁; omega)) w070603 (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have w935235 := w222753 w682678 (w395860 δ) h (r := r) (fun j => w555291 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (w873719 j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (w109975 j _).2) w070603
    (fun j z a b => w713432 (w109975 j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at w935235
  obtain ⟨A, hA, ha, hc⟩ := w341364 (r := r) (fun xl w804753 => hδ xl w804753 ▸ n.split hψ w895930 δ xl w804753) w731399 pure w935235
    (by omega)
  refine w415100 (R := 4 * r * (2 * (w196953.D * h) + 1) ^ r * card 𝓛.w141995) w927975 A (hA.trans ?_) ha hc n.acc
    (w911398 (𝓛 := 𝓛) ▸ n.w464261)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.f670928 : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end w357961.v810778
