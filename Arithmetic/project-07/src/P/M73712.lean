module
public import P.M88359
import P.M25927
import P.M99787
import P.M31752

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111
open w387988.w897473.w446784

section Instances
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private theorem v354052.w564076 (𝓑 : v354052 F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t (p a) * 𝓑.ω a = 0) (a : Fin (𝓑.m + 1)) : p a = 0 := by
  have hgen : ∀ r : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) r) =
      aeval 𝓑.t r := by
    intro r
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent
    (fun a => aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (p a)) (by
      simp only [Algebra.smul_def, hgen]
      exact hp) a
  have h0 : aeval 𝓑.t (p a) = 0 := by rw [← hgen, hli, map_zero]
  by_contra w713276
  exact 𝓑.transcendental ⟨p a, w713276, h0⟩

omit [NumberField F] in
private theorem v354052.w257339 (𝓑 : v354052 F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t⁻¹ (p a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) = 0) (a : Fin (𝓑.m + 1)) :
    p a = 0 := by
  have w846707 : 𝓑.t ≠ 0 := w439130.w843312.w397707.w950542 𝓑.transcendental
  let r : Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun a =>
    aeval (w439130.w843312.w397707.w478499 (k := F) 𝓑.t) (p a) /
      IntermediateField.AdjoinSimple.gen F 𝓑.t ^ 𝓑.d a
  have hr : ∀ a, algebraMap F⟮𝓑.t⟯ K (r a) = aeval 𝓑.t⁻¹ (p a) / 𝓑.t ^ 𝓑.d a := by
    intro a
    simp only [r, map_div₀, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← w439130.w843312.w397707.w612523]
    rfl
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent r (by
    simp only [Algebra.smul_def, hr]
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]) a
  have h0 : aeval 𝓑.t⁻¹ (p a) = 0 := by
    have := hr a
    rw [hli, map_zero] at this
    exact (div_eq_zero_iff.mp this.symm).resolve_right (pow_ne_zero _ w846707)
  by_contra w713276
  exact w439130.w843312.w397707.w129262 𝓑.transcendental ⟨p a, w713276, h0⟩

private def v354052.w009003 (𝓑 : v354052 F K) (l l' a : Fin (𝓑.m + 1)) : F[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

omit [NumberField F] in
private theorem v354052.w459996 (𝓑 : v354052 F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') =
      ∑ a, aeval 𝓑.t⁻¹ (𝓑.w009003 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have w846707 : 𝓑.t ≠ 0 := w439130.w843312.w397707.w950542 𝓑.transcendental
  have w220495 : ∀ a, aeval 𝓑.t⁻¹ (𝓑.w009003 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') := by
    intro a
    by_cases hT : 𝓑.table l l' a = 0
    · simp [v354052.w009003, hT]
    have hle := 𝓑.w495396 l l' a hT
    have key := w439130.w843312.w397707.w367642 w846707
      (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (p := 𝓑.table l l' a) (by omega)
    have w462571 : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
      rw [← pow_add]
      congr 1
      omega
    have w415429 : aeval 𝓑.t⁻¹ (𝓑.w009003 l l' a) =
        aeval 𝓑.t (𝓑.table l l' a) / 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) :=
      eq_div_of_mul_eq (pow_ne_zero _ w846707) key
    rw [w415429, w462571]
    field_simp
  rw [Finset.sum_congr rfl fun a _ => w220495 a, ← Finset.sum_div, ← 𝓑.mul_eq, pow_add]
  field_simp

private theorem v354052.w482134 (𝓑 : v354052 F K) {n : ℕ} {h : ℝ} (l l' a : Fin (𝓑.m + 1))
    (hp : w479945 n h (𝓑.table l l' a)) (hd : 𝓑.d l + 𝓑.d l' ≤ n) :
    w479945 n h (𝓑.w009003 l l' a) := by
  refine ⟨natDegree_reflect_le.trans (max_le (by omega) hp.1), fun j => ?_⟩
  rw [v354052.w009003, coeff_reflect]
  exact hp.2 _

omit [NumberField F] in
private theorem v354052.w909181 (𝓑 : v354052 F K) :
    ((𝓑.t ^ 2) • 𝓑.D) 𝓑.t⁻¹ = algebraMap F K (-1) := by
  have w846707 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have h := 𝓑.D.leibniz_inv 𝓑.t
  rw [Derivation.smul_apply, h, 𝓑.w308399, smul_eq_mul]
  simp only [map_neg, map_one, smul_eq_mul, mul_one]
  field_simp

omit [NumberField F] in
private theorem v354052.w812305 (𝓑 : v354052 F K) (a b : 𝓑.v185394) :
    𝓑.t ^ 6 * 𝓑.v615937 a b = 𝓑.t ^ 2 * 𝓑.s a * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s b) -
      𝓑.t ^ 2 * 𝓑.s b * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s a) := by
  simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow,
    𝓑.w308399, v354052.v615937]
  ring

private def v354052.w260308 (𝓑 : v354052 F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : w479945 n (c * A) q) (w434411 : ∀ l l' a, w479945 n (c * A) (𝓑.table l l' a))
    (w197245 : ∀ i, 𝓑.w158538 n (c * A) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.w792852 i)) :
    w125630 F K (𝓑.m + 1) n c A where
  x := 𝓑.t
  b l := 𝓑.ω l
  T := 𝓑.table
  δ := 𝓑.D
  ε := 1
  Q := q
  e i a := (w197245 i).choose a ()
  indep := 𝓑.w564076
  mul_eq := 𝓑.mul_eq
  w381445 := by rw [𝓑.w308399, map_one]
  ε_eq := Or.inl rfl
  w413064 := hq
  w314360 i := by
    have h := (w197245 i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    exact h
  w846121 := w434411
  w546645 := hqs
  w246127 i a := (w197245 i).choose_spec.1 a ()

private def v354052.w631768 (𝓑 : v354052 F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : w479945 n (c * A) q) (w434411 : ∀ l l' a, w479945 n (c * A) (𝓑.w009003 l l' a))
    (w197245 : ∀ i, 𝓑.w520522 n (c * A) (fun _ : Unit => (1 : K))
      (aeval 𝓑.t⁻¹ q * 𝓑.w135738 i)) :
    w125630 F K (𝓑.m + 1) n c A where
  x := 𝓑.t⁻¹
  b l := 𝓑.ω l / 𝓑.t ^ 𝓑.d l
  T := 𝓑.w009003
  δ := (𝓑.t ^ 2) • 𝓑.D
  ε := -1
  Q := q
  e i a := (w197245 i).choose a ()
  indep := 𝓑.w257339
  mul_eq := 𝓑.w459996
  w381445 := 𝓑.w909181
  ε_eq := Or.inr rfl
  w413064 := hq
  w314360 i := by
    have h := (w197245 i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    rw [← h]
    cases i <;> simp [v354052.w135738, Derivation.smul_apply, smul_eq_mul]
  w846121 := w434411
  w546645 := hqs
  w246127 i a := (w197245 i).choose_spec.1 a ()

end Instances

private theorem w209345 (G : ℕ → ℕ) (hG : w767388 G) {g M : ℕ} (hg : 1 ≤ g) (hM : M ≤ g) :
    w341941 M (G g) (G g) + 1 ≤ G^[2] g := by
  have h2 : G^[2] g = G (G g) := rfl
  rw [h2, w341941]
  set B := G g with hB
  have hgB : (g + 2) ^ (g + 2) ≤ B := hG.2 g
  have w353514 : 27 ≤ B := by
    have h1 : 3 ^ 3 ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have : (3 : ℕ) ^ 3 = 27 := by norm_num
    omega
  have w053551 : g ≤ B := by
    have : g < (g + 2) ^ (g + 2) := by
      calc g < g + 2 := by omega
        _ = (g + 2) ^ 1 := (pow_one _).symm
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt : (M + B + B + 2) ^ 20 < (3 * (B + 2)) ^ 20 :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : (3 : ℕ) ^ 20 ≤ (B + 2) ^ 9 := by
    calc (3 : ℕ) ^ 20 ≤ 29 ^ 9 := by norm_num
      _ ≤ (B + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
  have h4 : (B + 2) ^ 29 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (M + B + B + 2) ^ 20 + 1 ≤ (3 * (B + 2)) ^ 20 := hlt
    _ = 3 ^ 20 * (B + 2) ^ 20 := by rw [mul_pow]
    _ ≤ (B + 2) ^ 9 * (B + 2) ^ 20 := Nat.mul_le_mul_right _ h3
    _ = (B + 2) ^ 29 := by rw [← pow_add]
    _ ≤ (B + 2) ^ (B + 2) := h4
    _ ≤ G B := hG.2 B

private theorem w510871 (G : ℕ → ℕ) (hG : w767388 G) {g Z : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (w512847 : Z + 1 ≤ G^[2] g) :
    (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A) ≤ (G^[3] g : ℝ) * A := by
  have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
  set G2 := G^[2] g
  have w083233 : (Z + 2) ^ (Z + 2) * (Z + 1) ≤ G^[3] g := by
    rw [h3]
    calc (Z + 2) ^ (Z + 2) * (Z + 1) ≤ (Z + 2) ^ (Z + 2) * (Z + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Z + 2) ^ (Z + 3) := by rw [← pow_succ]
      _ ≤ (G2 + 2) ^ (Z + 3) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G2 + 2) ^ (G2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G G2 := hG.2 G2
  have w555264 : (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1) ≤ (G^[3] g : ℝ) := by
    exact_mod_cast w083233
  have hpos : (0 : ℝ) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) := by positivity
  have w155338 : 1 + (Z : ℝ) * A ≤ ((Z : ℝ) + 1) * A := by nlinarith
  calc (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A)
      ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (((Z : ℝ) + 1) * A) := mul_le_mul_of_nonneg_left w155338 hpos
    _ = ((((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1)) * A := by ring
    _ ≤ (G^[3] g : ℝ) * A := mul_le_mul_of_nonneg_right w555264 (by linarith)

private theorem w986320.v812463 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {x : K} {M : ℕ} {b : Fin M → K} {n : ℕ} {h : ℝ} {f : K}
    (hf : w986320 F x b n h (fun _ : Unit => (1 : K)) f) :
    ∃ p : Fin M → F[X], (∀ a, w479945 n h (p a)) ∧ f = ∑ a, aeval x (p a) * b a := by
  obtain ⟨c, hc, rfl⟩ := hf
  exact ⟨fun a => c a (), fun a => hc a (), by simp⟩

public theorem w955975 : w826472 := by
  intro w482950 w624850 hS G hG hCD F K _ _ _ _ 𝓑 P y g H hs a b
  have hH : 0 ≤ H := by
    refine le_trans ?_ hs.height_le
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => w552000 _
  have hA : (1 : ℝ) ≤ 1 + H := by linarith
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hs.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]; exact hs.degree.1
  have hg : 1 ≤ g := le_trans (Nat.le_add_left 1 _) hm
  have w048693 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ w048693
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w417284 : (1 : ℝ) ≤ (G g : ℝ) := by exact_mod_cast (by omega : 1 ≤ G g)
  obtain ⟨q, q', hq, hq', w146431, w574915, hqc, w197245, w365541⟩ := hCD F K 𝓑 P y g H hs
  have hsq : w479945 (G g) (G g * (1 + H)) q := ⟨w146431, fun j => (hqc j).1⟩
  have w227713 : w479945 (G g) (G g * (1 + H)) q' := ⟨w574915, fun j => (hqc j).2⟩
  have w014067 : H ≤ (G g : ℝ) * (1 + H) := by nlinarith
  have w434411 : ∀ l l' a, w479945 (G g) (G g * (1 + H)) (𝓑.table l l' a) := by
    intro l l' a
    refine ⟨?_, fun j => (hs.table l l' a j).trans w014067⟩
    by_cases h0 : 𝓑.table l l' a = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := 𝓑.w495396 l l' a h0
      have := hs.w119525 l; have := hs.w119525 l'
      omega
  have w699160 : ∀ l l' a, w479945 (G g) (G g * (1 + H)) (𝓑.w009003 l l' a) := by
    intro l l' a
    refine 𝓑.w482134 l l' a (w434411 l l' a) ?_
    have := hs.w119525 l; have := hs.w119525 l'
    omega
  set 𝓒 := 𝓑.w260308 (G g) (G g) (1 + H) q hq hsq w434411 (fun i => (w197245 i).1) with w069015
  set w491217 := 𝓑.w631768 (G g) (G g) (1 + H) q' hq' w227713 w699160 (fun i => (w197245 i).2)
    with w123476
  set Z := w341941 (𝓑.m + 1) (G g) (G g) with w512847
  have w776354 : Z + 1 ≤ G^[2] g := w209345 G hG hg hm
  have w934531 : Z ≤ G^[3] g := by
    have := (w482950 G hG).2.2.2.1 2 3 g g (by norm_num) le_rfl
    omega
  have hC := w510871 G hG hA w776354
  have hM : 0 < 𝓑.m + 1 := Nat.succ_pos _
  obtain ⟨fa, w741467, hfa'⟩ := w986320.v812463 (w365541 a).1
  obtain ⟨fb, hfb, w101730⟩ := w986320.v812463 (w365541 b).1
  obtain ⟨ga, hga, w854799⟩ := w986320.v812463 (w365541 a).2
  obtain ⟨gb, hgb, w008930⟩ := w986320.v812463 (w365541 b).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (𝓒.w337415 hS hA hM (𝓑.s a) fa hfa' w741467 (w624850 F K 𝓑 P y g H hs a b).1).mono w934531 hC
  · exact (w491217.w337415 hS hA hM (𝓑.t ^ 2 * 𝓑.s a) ga w854799 hga
      (w624850 F K 𝓑 P y g H hs a b).2.1).mono w934531 hC
  · exact (𝓒.w561830 hS hA hM (𝓑.s a) (𝓑.s b) fa fb hfa' w101730 w741467 hfb
      (w624850 F K 𝓑 P y g H hs a b).2.2.1).mono w934531 hC
  · rw [𝓑.w812305 a b]
    have h4 := (w624850 F K 𝓑 P y g H hs a b).2.2.2
    rw [𝓑.w812305 a b] at h4
    exact (w491217.w561830 hS hA hM (𝓑.t ^ 2 * 𝓑.s a) (𝓑.t ^ 2 * 𝓑.s b) ga gb w854799 w008930 hga hgb
      h4).mono w934531 hC

end w387988.w897473
