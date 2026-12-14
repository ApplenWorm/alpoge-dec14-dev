module
public import P.M68287
public import P.M85189
public import P.M27585
public import P.M69079
public import P.M09000
public import P.M03472

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w837589

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem w819649 (L : w325693 p n) {w427199 : w228079 r}
    (w518073 : ∀ i j μ, μ ∈ w118222 L.a → w186447 r L.a L.b L.c i j μ ≤ w427199 i j μ) :
    ∀ i j, ∀ μ ∈ v383305 p, w186447 r L.a L.b L.c i j μ ≤ w315448 (w118222 L.a) w427199 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ w118222 (L.a : ℝ)
  · simpa [w315448, Set.indicator_of_mem hμ] using w518073 i j μ hμ
  · simp [w186447, Set.indicator_apply, hμ]

theorem w444480 (L : w325693 p n) {B : Set ℝ} (hB : w129042 L B) {j : ℕ} {μ : ℝ} (w219676 : μ ∉ w118222 L.a)
    (hμB : μ ∈ B) (hj : j < L.w675108) : L.c 0 μ ≠ 0 := by
  intro h0
  have hb : L.b 0 μ = 1 := by rw [hB.2 0 μ w219676, if_pos ⟨by omega, hμB⟩]
  have h := L.w898692 0 μ
  rw [hb, h0] at h
  exact absurd h (not_le.2 (zero_lt_one.trans_le le_self_add))

theorem w335806 (L : w325693 p n) {B : Set ℝ} (hB : w129042 L B) {w427199 : w228079 r}
    (w406952 : ∀ i j μ, μ ∉ w118222 L.a → w427199 i j μ = w427199 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (w116257 : ∀ j μ, μ ∉ w118222 L.a → j < L.w675108 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ w427199 0 j μ)
    (e : ℕ) : ∀ i j, ∀ μ ∈ v383305 p, w130026 r L.a L.c L.w675108 B e i j μ ≤ w315448 (w861882 L.a B e) w427199 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ w861882 (L.a : ℝ) B e
  · have hμB : μ ∈ B := hμ.1.1
    have w219676 : μ ∉ w118222 (L.a : ℝ) := hμ.1.2
    have hlt : |(L.a : ℝ) - e * μ| < μ / 3 := hμ.2
    have hpos : 0 < μ := by linarith [abs_nonneg ((L.a : ℝ) - e * μ)]
    simp only [w130026, w315448, Set.indicator_of_mem hμ]
    split_ifs with hj
    · rw [Real.toNNReal_le_iff_le_coe, w406952 i j μ w219676]
      have hM := w116257 j μ w219676 hj (w444480 L hB w219676 hμB hj)
      have hg0 : 0 ≤ w778375 L.a e μ := le_max_left _ _
      have w304165 : w778375 L.a e μ ≤ μ :=
        max_le hpos.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
      have w712491 : w047857.w687699 r i ≤ r / 2 := by
        simp only [w047857.w687699]
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hgr : w778375 L.a e μ * w047857.w687699 r i ≤ μ * r / 2 := by
        calc w778375 L.a e μ * w047857.w687699 r i ≤ w778375 L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left w712491 hg0
          _ ≤ μ * (r / 2) := mul_le_mul_of_nonneg_right w304165 (by positivity)
          _ = μ * r / 2 := by ring
      have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
      linarith
    · exact zero_le
  · simp [w130026, Set.indicator_apply, hμ]

theorem w960794 (L : w325693 p n) {B : Set ℝ} {w427199 : w228079 r}
    (w406952 : ∀ i j μ, μ ∉ w118222 L.a → w427199 i j μ = w427199 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (w116257 : ∀ j μ, μ ∉ w118222 L.a → j < L.w675108 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ w427199 0 j μ) :
    ∀ i j, ∀ μ ∈ v383305 p, w552469 r L.a L.lo L.b L.c B i j μ ≤ w315448 (w058728 L.a L.lo B) w427199 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ w058728 (L.a : ℝ) L.lo B
  · have w219676 : μ ∉ w118222 (L.a : ℝ) := fun h => hμ (Set.mem_union_left _ h)
    simp only [w552469, w315448, Set.indicator_of_mem hμ]
    have w055743 : ∀ {m}, L.c m μ = 0 → L.b m μ = 0 := fun {m} h =>
      le_antisymm ((le_self_add.trans (L.w898692 m μ)).trans_eq h) zero_le
    by_cases hc : L.c 0 μ = 0
    · have hanti : L.c j μ ≤ L.c 0 μ :=
        antitone_nat_of_succ_le (f := fun m => L.c m μ) (fun m => L.w510227.2.2.1 m μ) (Nat.zero_le j)
      have hcj : L.c j μ = 0 := le_antisymm (hanti.trans_eq hc) zero_le
      simp [hcj, w055743 hcj]
    · by_cases hj : j < L.w675108
      · rw [Real.toNNReal_le_iff_le_coe, w406952 i j μ w219676]
        have hM := w116257 j μ w219676 hj hc
        have hpos : 0 < μ := by linarith [L.w322709, (L.w966450 0 μ hc).1]
        have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.w478416 j μ
        have w877478 : (r : ℝ) * L.b j μ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg r) hb1
        have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * L.b j μ / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
        have h2 : 0 ≤ μ * r / 2 := by positivity
        linarith
      · have hcj : L.c j μ = 0 := by rw [L.w510227.2.2.2 j (by omega)]; rfl
        simp [hcj, w055743 hcj]
  · simp [w552469, Set.indicator_apply, hμ]

end w920300.w651662.w837589

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w170677 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} {Z₁ : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w890806 : w369767 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : w129042 L B) {w427199 : w228079 r}
    (w245137 : w192414 n w427199) (w518073 : ∀ i j μ, μ ∈ w118222 L.a → w186447 r L.a L.b L.c i j μ ≤ w427199 i j μ)
    (w406952 : ∀ i j μ, μ ∉ w118222 L.a → w427199 i j μ = w427199 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (w116257 : ∀ j μ, μ ∉ w118222 L.a → j < L.w675108 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ w427199 0 j μ)
    (s : v617641) (u : ℕ → v617641) :
    (w494603 S L B Z s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ⊞₂ w497057 S n w427199 Z₁ s =
      (w494603 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ⊞₂ w497057 S n w427199 Z₁ s := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have w536209 : MeasurableSet B := hB.1
  have hZ' : w369767 fun ω => (Z ω + Z₁ ω, Z₁ ω) := w188164.w440379 (A := Z) (B := Z₁) w890806
  have w800715 : ∀ e ∈ w884317 L.a L.lo,
      w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e) ⊞₂ w497057 S n (w837589.w315448 (w861882 L.a B e) w427199) Z₁ (u e) =
        w497057 S n (w130026 r L.a L.c L.w675108 B e) (fun ω => Z ω + Z₁ ω) (u e) ⊞₂
          w497057 S n (w837589.w315448 (w861882 L.a B e) w427199) Z₁ (u e) := fun e _ =>
    w837589.w708657 S (w599229.w561073 L w536209 e)
      (w837589.w786418 (w837589.w418294 w536209 e) w245137)
      (w837589.w335806 L hB w406952 hc₀ w116257 e) w890806 (u e)
  rw [w714229.w971349, w903466.w360789, w903466.w360789,
    w837589.w403629 S hW hn L hB w245137 w406952 w890806 s u,
    w837589.w403629 S hW hn L hB w245137 w406952 hZ' s u,
    w837589.w708657 S (w599229.w303855 L)
      (w837589.w786418 (w837589.w008887 _) w245137) (w837589.w819649 L w518073) w890806 s,
    w837589.w708657 S (w599229.w368586 L w536209)
      (w837589.w786418 (w837589.w235003 w536209) w245137)
      (w837589.w960794 L w406952 hc₀ w116257) w890806 s,
    w660159 w800715]

end w920300.w651662
