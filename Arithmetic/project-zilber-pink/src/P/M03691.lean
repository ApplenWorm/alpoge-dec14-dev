module
public import P.M38826
public import P.M58996
public import P.M23836
public import P.M19347

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017)

theorem w724517 {X Y : Type*} [MetricSpace X] [w903466 X] [MetricSpace Y] [w903466 Y] {x x' : X} {y y' : Y}
    (h : w530770 y y' = w530770 x x') (h1 : w225675 y = w225675 x) (h2 : w225675 y' = w225675 x') : dist y y' = dist x x' := by
  have e1 : dist y y' ^ 2 = dist x x' ^ 2 := by
    unfold w530770 at h
    rw [h1, h2] at h
    linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e1

theorem w178017.w904217 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    (hb : w849085 n b) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    w530770 (w.v439092 P n a E) (w.v439092 P n b E) = Cone.v376252 P n a b := by
  unfold w178017.v439092
  rw [dif_pos h7, dif_pos h7, ((w.core P).w870966 _ _).1]
  exact Cone.w789026 (w.sys P h7) ha hb hE

theorem w179718 {p : ℕ} (hW : w356041) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : v036057 p γ = γ := by
  funext μ
  unfold v036057
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem w694499 {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂w099946 p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold w099946
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem w959518 {p : ℕ} [Fact p.Prime] (hW : w356041) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.v376252 p n a b = w081091 n a b := by
  unfold Cone.v376252 w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w179718 hW hlo (ha m), w179718 hW hlo (hb m)]
  unfold w357961.w560388.w025060
  refine w694499 fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

theorem w178017.w941475 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) :
    0 ≤ w530770 (w.v439092 P n a E) (w851296 (w.A.res P) Z) := by
  unfold w178017.v439092
  split_ifs with h
  · rw [← (w.core P).w740514 w512847, ((w.core P).w870966 _ _).1]
    exact w883580.Cone.w086207 (w.sys P h) ha hE ((w866599 w512847).w982659 w512847)
  · simp

theorem w178017.w539985 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (w718680 : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) {Γ : Type}
    {Z : w131897 → Γ} (w512847 : Loc Z) :
    w081091 n b a ≤ w530770 (w.v439092 P n b E) (w.v439092 P n a E ⊞₂ w851296 (w.A.res P) Z) := by
  have h1 := w539883.w828581 (w.v439092 P n b E) (w.v439092 P n a E) (w851296 (w.A.res P) Z)
  have h2 := w.w941475 P hb hE w512847
  have h3 : w530770 (w.v439092 P n b E) (w.v439092 P n a E) = w081091 n b a := by
    rw [w.w904217 P h7 hb ha hE, w959518 w.w012600 hlo w718680 hsa]
  linarith

theorem w178017.w030310 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : w849085 n a) (w350689 : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (w478534 : Indep E Z)
    (w745764 : w369767 E') (w243264 : w369767 fun ω => E ω + κ (Z ω)) :
    dist (w.v439092 P n a E ⊞₂ w851296 (w.A.res P) Z) (w.v439092 P n a E' ⊞₂ w851296 (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have := (w.core P).dense
  have hs := Cone.w465249 (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => w350689 0 μ) hE w478534
  simp only [one_smul] at hs
  have hm := Cone.w575372 (w.sys P h7) ha (ϱ := 1) (fun μ _ => w350689 0 μ) w243264 w745764
  simp only [NNReal.coe_one, mul_one] at hm
  unfold w178017.v439092
  rw [dif_pos h7, dif_pos h7, ← (w.core P).w740514 w512847, ← (w.core P).w046540, ← (w.core P).w046540, ← hs]
  have hd : dist ((w.core P).v133105 (w255659 (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ w851296 (w.core P).W' Z))
      ((w.core P).v133105 (w255659 (w.sys P h7) n a E' ⊞₂ w851296 (w.core P).W' Z)) =
      dist (w255659 (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ w851296 (w.core P).W' Z)
        (w255659 (w.sys P h7) n a E' ⊞₂ w851296 (w.core P).W' Z) :=
    w724517 ((w.core P).w870966 _ _).1 ((w.core P).w870966 _ 0).2 ((w.core P).w870966 _ 0).2
  rw [hd]
  calc _ ≤ dist (w255659 (w.sys P h7) n a (fun ω => E ω + κ (Z ω))) (w255659 (w.sys P h7) n a E') +
        dist (w851296 (w.core P).W' Z) (w851296 (w.core P).W' Z) := w539883.w933315 _ _ _ _
    _ ≤ _ := by rw [dist_self, add_zero]; exact hm

end w883580
