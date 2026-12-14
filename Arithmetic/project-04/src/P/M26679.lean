module
public import P.M88599
public import P.M73365
public import P.M61091
public import P.M11946
public import P.M46442
public import P.M20841
import P.M29589

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma w431697 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private lemma w766674 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < w698702 v x := by
  have w713276 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold w698702
  rw [neg_pos, WithZero.log_lt_iff_lt_exp w713276, WithZero.exp_zero]
  exact h

private lemma w614220 {a b : ℝ} (h : (2 : ℝ≥0) ^ a ≤ (2 : ℝ≥0) ^ b) : a ≤ b := by
  have h' := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_ofNat] at h'
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h'

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [NumberField F] [NumberField L] [FiniteDimensional F L] [IsGalois F L] in
private lemma w870629 (w513829 : w207341) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : w478571 F L W p ι ζ) :
    w949631 P.τ = ι (algebraMap F L (w420111 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have w870431 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [w432647 w513829 _ w870431 Λ hΛ P.τ hτ]
  simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma w883303 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hwv : w262961 w v) {ι : L →+* ℂ} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K)
    (v' : Valuation K ℝ≥0) (w855606 : w026095 ι w K hK v') {j : F} {c : ℕ}
    (hj : v.valuation F (j - c) < 1) :
    v' ⟨ι (algebraMap F L (j - c)), hK _⟩ ≤ (2 : ℝ≥0) ^ (-(w191320 (F := F) w : ℤ)) := by
  by_cases h0 : j - c = 0
  · have : (⟨ι (algebraMap F L (j - c)), hK _⟩ : K) = 0 := by
      ext
      simp [h0]
    rw [this, map_zero]
    positivity
  rw [w855606 _ ((map_ne_zero _).2 h0), w835629 hwv]
  have h1 : 1 ≤ w698702 v (j - c) := w766674 h0 hj
  apply zpow_le_zpow_right₀ one_le_two
  have : (0 : ℤ) ≤ w191320 (F := F) w := by positivity
  nlinarith

theorem w733235
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w410659 : w210971) (w146387 : w670075)
    (w403273 : w356851) (w376242 : w205310)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (w214667 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : w478571 F L W₁ p ι ζ)
    (P₂ : w478571 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    (w401770 : ρ ≠ 0) {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0) {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hc₁ : v.valuation F (w420111 W₁ - c) < 1) (hc₂ : v.valuation F (w420111 W₂ - c) < 1)
    {g₁ g₂ : SL(2, ℤ)} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (w855606 : w026095 ι w K hK v') (w014942 : w128397 K p c)
    (hm₁ : w565782 ι w p (w944130 c) P₁.τ (w130661 c) g₁ K v')
    (hm₂ : w565782 ι w p (w944130 c) P₂.τ (w130661 c) g₂ K v')
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, w109447 ψ X ∧ w891620 X (g₁ • w130661 c) (g₂ • w130661 c) ∧ -X ∉ s) :
    (N * s.card * w191320 (F := F) w : ℝ) / 3 ≤ w698702 w ρ := by
  classical
  set μ₀ := N * s.card with hμ₀
  set e' : ℕ := if c = 0 then 3 else 2 with w681963
  have w607590 : 0 < e' := by rw [w681963]; split_ifs <;> norm_num
  have w966682 : (e' : ℝ) ≤ 3 := by rw [w681963]; split_ifs <;> norm_num
  obtain ⟨T₁, hl₁, he₁, hv₁, w630998, hu₁⟩ := w795433 w144036 w445303 w328628 w149453
    w513829 w403273 hp hζ hwv w626395 hc K hK v' w855606 w014942 hm₁ μ₀
  obtain ⟨T₂, hl₂, he₂, hv₂, w216612, hu₂⟩ := w795433 w144036 w445303 w328628 w149453
    w513829 w403273 hp hζ hwv w626395 hc K hK v' w855606 w014942 hm₂ μ₀
  obtain ⟨Q, w544475, hQi, w070215, w669174⟩ := w932858 w376242 hζ hR ψ hψ K hK v' w855606 s hs hl₁ hl₂
    he₁ he₂ hv₁ hv₂
  have hj₁ : w949631 P₁.τ ∈ K := (w870629 w513829 hΔ₁ P₁) ▸ hK _
  have hj₂ : w949631 P₂.τ ∈ K := (w870629 w513829 w214667 P₂) ▸ hK _
  have hy : R ψ P₁.τ P₂.τ * T₁ P₁.τ * T₂ P₂.τ ∈ K :=
    mul_mem (mul_mem (hρ ▸ hK ρ) w630998) w216612
  set x : Fin 2 → K := ![⟨_, hj₁⟩, ⟨_, hj₂⟩] with hx
  set y : K := ⟨_, hy⟩ with w198322
  have w432456 := w669174 P₁.τ P₂.τ hj₁ hj₂ hy
  have w337904 : ∀ k, v' (x k - (c : K)) ≤ (2 : ℝ≥0) ^ (-(w191320 (F := F) w : ℤ)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : x 0 - (c : K) = ⟨ι (algebraMap F L (w420111 W₁ - c)), hK _⟩ := by
        ext
        simp [x, w870629 w513829 hΔ₁ P₁]
      rw [e]
      exact w883303 hwv K hK v' w855606 hc₁
    · have e : x 1 - (c : K) = ⟨ι (algebraMap F L (w420111 W₂ - c)), hK _⟩ := by
        ext
        simp [x, w870629 w513829 w214667 P₂]
      rw [e]
      exact w883303 hwv K hK v' w855606 hc₂
  have w032940 : (2 : ℝ≥0) ^ (-(w191320 (F := F) w : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by simp)
  have hint : ∀ k, v' ((fun _ => (c : K)) k) ≤ 1 ∧ v' (x k) ≤ 1 := by
    intro k
    refine ⟨w431697 v' c, ?_⟩
    have e : x k = (x k - (c : K)) + (c : K) := by ring
    rw [e]
    exact (v'.map_add _ _).trans
      (max_le ((w337904 k).trans w032940) (w431697 v' c))
  have w169087 := w410659 K v' μ₀ (fun _ => e') (fun _ => (c : K)) x Q y (fun _ => w607590) w544475 hint
    (fun i m => w759250 v' c _ (hQi i) m)
    (fun i m hm => w323090 w417243 w513829 hc _ g₁ g₂ _ (w070215 i) m hm) w432456
  have hyv : v' y = (2 : ℝ≥0) ^ (-w698702 w ρ) := by
    have e : y = ⟨ι ρ, hK ρ⟩ * ⟨_, w630998⟩ * ⟨_, w216612⟩ := by
      ext
      simp [y, hρ]
    rw [e, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one, w855606 ρ w401770]
  set B : ℝ≥0 := (2 : ℝ≥0) ^ (-(w191320 (F := F) w : ℝ) / e') with hB
  have hsup : (⨆ k, (v' (x k - (fun _ => (c : K)) k) : ℝ≥0) ^ ((1 : ℝ) / e')) ≤ B := by
    refine ciSup_le fun k => ?_
    have h1 := NNReal.rpow_le_rpow (w337904 k) (by positivity : (0 : ℝ) ≤ 1 / e')
    refine h1.trans (le_of_eq ?_)
    rw [hB, ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hfin := w169087.trans (pow_le_pow_left₀ (by positivity) hsup μ₀)
  rw [hyv, hB, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_intCast] at hfin
  have w354342 := w614220 hfin
  have key : (w191320 (F := F) w : ℝ) * μ₀ / e' ≤ w698702 w ρ := by
    have : -(w191320 (F := F) w : ℝ) / e' * μ₀ = -((w191320 (F := F) w : ℝ) *
      μ₀ / e') := by ring
    rw [Int.cast_neg] at w354342
    linarith
  have h3 : (w191320 (F := F) w : ℝ) * μ₀ / 3 ≤ (w191320 (F := F) w : ℝ) * μ₀ / e' :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by exact_mod_cast w607590) w966682
  have w694113 : (N * s.card * w191320 (F := F) w : ℝ) / 3 =
      (w191320 (F := F) w : ℝ) * μ₀ / 3 := by
    rw [hμ₀]
    push_cast
    ring
  rw [w694113]
  exact h3.trans key

end w387988
