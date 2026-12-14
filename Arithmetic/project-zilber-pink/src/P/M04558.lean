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
  w917848 : 10 ^ 7 * (10 ^ 5 * (w763186 + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ +
    card 𝓛.v921748 + 𝓛.T) ≤ y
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
variable {𝓛 : w412838} {V : Val} {w196953 : Frame} {p : w926654}
  {y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186 : ℕ}
  (n : w655722 𝓛 V w196953 p y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186)
include n

private lemma w655722.w917690 (hψ : 𝓛.w473265) (hn : 𝓛.w508093 w488929)
    {w720778 : Fin (𝓛.H + 1) → (v188849 𝓛.T → 𝓛.w775528 ⊕ Bool × 𝓛.w609625 → F) → w654877}
    (hB : ∀ j, w152878 (p.s + card 𝓛.w609625) p.α (w720778 j)) :
    ∃ U : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, @w851932 Val.v509967 _ _ y U ∧ ∀ w682678 : v853187 𝓛 x, ∃ δ : w732442 𝓛, ∀ xl w804753,
      w403448 w196953.H 1 (v317341 h * U (v674623 δ xl w804753)) = v777704 (xl = w804753) / 2 +
        w403448 w196953.H r (v317341 h * w682678.v489398 (w395860 δ) (fun j z a b => w720778 j (v769418 z a b)) xl w804753) := by
  obtain ⟨Ψ, hΨ, w381964⟩ := w099962 (H := w196953.H) (h₀ := h₀) (w := w) (by rw [n.hr]; omega)
    (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.w247127 (by have := n.w583709; omega)
    (w104455 n.ok n.w747348 n.w583709 ((w826525 (c := w488929) hψ hn n.cells n.w744651 n.w067630 n.x1 n.w838305 w720778 hB).mono
      n.size le_rfl fun _ _ => rfl))
  obtain ⟨U, hU, w094317⟩ := w814154 (h₀ := h₀) (y := y) hΨ n.w312839
    (by
      have := n.w917848; have := n.w744651
      rw [show 10 ^ 5 * (w763186 + 2 ^ b) * (b + 1) ^ 3 * (b + 1) =
        10 ^ 5 * (w763186 + 2 ^ b) * (b + 1) ^ 4 by ring]
      omega)
  refine ⟨U, hU, fun w682678 => ?_⟩
  obtain ⟨δ, hδ⟩ := w094317 w682678
  refine ⟨δ, fun xl w804753 => ?_⟩
  have hs : v317341 h = w555256 (Finsupp.single 0 (w196953.H 0 : ℤ)) := by rw [n.H0]; rfl
  rw [hδ, hs, w235106 (by rw [n.H0, n.hh]; omega), ← hs]
  push_cast
  rw [w381964, w015909, w015909, if_pos rfl, if_neg one_ne_zero, w028228, ← hs, n.H0, n.hh,
    pow_succ]
  by_cases hx : xl = w804753 <;> simp [hx] <;> field_simp <;> ring

private lemma w655722.split {E : (𝓛.w102026 → F) → w654877} (hψ : 𝓛.w473265) {U : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877}
    {w682678 : v853187 𝓛 x}
    (H : ∀ L : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, (∀ z, w988864 0 1 (L z)) → ∑ z, w225675 w196953.D (L z) ≤ 2 ^ c₁ →
      w217070 (2 * k₀ / 2 ^ w196953.s) (w403448 w196953.H 1 (∑ z, L z * U z))
        (w403448 w196953.H (1 + k₀) (∑ z, L z * ∑ κ, v777704 (w682678.good κ) * (w682678.w758493 κ).val E (𝓛.w343252 z))))
    (δ : w732442 𝓛) (xl w804753 : 𝓛.w421579) :
    w217070 (2 * k₀ / 2 ^ w196953.s) (w403448 w196953.H 1 (v317341 h * U (v674623 δ xl w804753))) (w403448 w196953.H (1 + k₀)
      (v317341 h * w682678.v489398 (w395860 δ) (fun _ z a b => 𝓛.v382616 (w174206 E) z * v777704 (a = b)) xl w804753)) := by
  have hL := H (fun z => v777704 (z = v674623 δ xl w804753) * v317341 h)
    (fun z => (w849728.v777704 _).f670928.mul (w185803 h))
    (by
      rw [Finset.sum_eq_single (v674623 δ xl w804753) (fun z _ hz => by simp [w689352 hz]) (by simp)]
      simpa using w713432 (w095301 w196953.w975546 h) n.c1)
  simp only [mul_assoc, w967944] at hL
  rw [w530866 w682678 hψ n.cells E] at hL
  have e (s : F) : (fun g p => 𝓛.w343252 (v674623 δ xl w804753) (g, .inl p.1) (Fin.cons s p.2)) =
      if s = 0 then xl else w804753 := w015909 δ xl w804753 s
  rwa [e, e, if_pos rfl, if_neg one_ne_zero] at hL
end

open w545467 in
theorem w400053 {𝓛 : w412838} {V : Val} {w196953 : Frame} {p : w926654}
    {y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186 : ℕ}
    (n : w655722 𝓛 V w196953 p y k₀ k₁ r h h₀ x w488929 c₁ c m w383109 g m₁ m₃ b w w763186) {E : (𝓛.w102026 → F) → w654877}
    (hψ : 𝓛.w473265)
    (hn : 𝓛.w508093 w488929) (hE : ∀ z, w225675 w196953.D (E z) ≤ 2 ^ w383109 ∧ w988864 0 (1 + k₀) (E z))
    (w542889 : ∀ f : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, @w851932 Val.v509967 _ _ y f →
      ∃ w682678 : v853187 𝓛 x, ∀ L : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, (∀ z, w988864 0 1 (L z)) →
        ∑ z, w225675 w196953.D (L z) ≤ 2 ^ c₁ →
        w217070 (2 * k₀ / 2 ^ w196953.s) (w403448 w196953.H 1 (∑ z, L z * f z))
          (w403448 w196953.H (1 + k₀) (∑ z, L z * ∑ κ, v777704 (w682678.good κ) * (w682678.w758493 κ).val E (𝓛.w343252 z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      w274266 w196953 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  unfold w274266 at cells
  choose mid hR hM hB using cells
  have hj (j : Fin (𝓛.H + 1)) k : j * k + k ≤ (𝓛.H + 1) * k := by nlinarith [j.2]
  have := n.w737610; have := n.w021248; have := n.w676341; have := Nat.zero_le (h / w196953.D); have := n.hr
  have w434634 := fun j : Fin (𝓛.H + 1) => (hB j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.f670928)
    (Nat.le_add_right _ _) (by have := hj j p.f670928; omega)).v758983 𝓛.w609625 n.faces
  choose w720778 w674354 w109975 w816854 using w434634
  obtain ⟨U, hU, w494636⟩ := n.w917690 hψ hn w674354
  obtain ⟨w682678, w895930⟩ := w542889 U hU
  obtain ⟨δ, hδ⟩ := w494636 w682678
  have hT := Nat.mul_le_mul (Nat.le_add_right m p.cm) (le_refl (2 ^ 𝓛.T))
  have hT' := Nat.mul_le_mul (Nat.le_add_left p.cm m) (le_refl (2 ^ 𝓛.T))
  have w341115 : (𝓛.H + 4) * (g + m₃) = (𝓛.H + 3) * (g + m₃) + (g + m₃) := by ring
  have hg : card 𝓛.w141995 ≤ 2 ^ g :=
    w911398 ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl).trans n.g1)
  have hS : card 𝓛.w421579 ≤ 2 ^ g :=
    w927975 ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl).trans n.g1)
  have nm : ∀ k, m * 2 ^ 𝓛.T ≤ k → ∀ j z (a b : v188849 𝓛.T → 𝓛.w609625 → F),
      w225675 w196953.D (mid j z * v777704 (a = b)) ≤ 2 ^ k := fun k hk j z a b =>
    w917396 (w713432 (hM j z).1 hk) (w849728.v777704 _)
  obtain ⟨A, w447083, w914168, w539986⟩ := w341364 (r := r)
    (fun xl w804753 => by have := n.split hψ w895930 δ xl w804753; rwa [hδ, n.hr] at this)
    (w222753 w682678 (w395860 δ) h (r := r) (fun j => w422113 (hR j)) (by omega) (by omega)
      (fun j z a b => (w657803 (fun z => (hE z).2) z).mul (w849728.v777704 _).f670928)
      (fun j z a b => (hM j z).2.mul (w849728.v777704 _).f670928)
      (fun j z a b => w917396 (w713432 (w060291 (fun z => (hE z).1) z) (by omega))
        (w849728.v777704 _)) (nm _ (by omega)) (by omega) hg hS n.w542764)
    (w134147 w682678 (w395860 δ) h (by omega)
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (w849728.v777704 _).f670928)
      (nm m₃ (by omega)) (by omega) hg hS (by rw [n.H1]; omega))
    (w222753 w682678 (w395860 δ) h (fun j => w816854 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega) n.hr.ge
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (w849728.v777704 _).f670928)
      (fun j z a b => (w109975 j _).2)
      (nm m₃ (by omega))
      (fun j z a b => w713432 (w109975 j _).1 (by omega)) (by omega) hg hS le_rfl)
    (by omega)
  refine w415100 w927975 A (w447083.trans ?_) w914168 w539986 n.acc n.w464261
  unfold Frame.ρ; rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (c := 2 * (r : ℝ)) (by norm_cast; omega)
    (by positivity)).trans (le_of_eq ?_)
  rw [w911398]; push_cast; ring
end
end w357961.v810778
