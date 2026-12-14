module
public import P.M21684
public import P.M80052
public import P.M05742
public import P.M26364
public import P.M50574

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w209100
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {r n : ℕ}
variable (S : w911996 D) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} {σ : w228079 r}

theorem w684937 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) (hσ : w192414 n σ)
    (w097013 : w948984 p σ) (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g)
    (N : Finset (OnePoint (ZMod p))) (e : OnePoint (ZMod p) → ℕ)
    (he : ∀ v ∈ N, e v ≠ 0 → v482624 f g (v343061 p v) = v343061 p v ∧ e v ≤ w644355 f g (v343061 p v))
    (y y₀ : OnePoint (ZMod p) → w228079 r) (hy : ∀ v, w192414 n (y v)) (hy0 : ∀ v, e v = 0 → y v = 0)
    (hy₀ : ∀ v, w192414 n (y₀ v)) (w516450 : ∀ v, w518834 p (y₀ v))
    (w328243 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + ((e v : ℝ) * μ).toNNReal)
    (ℓ w046085 : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) (w730413 : ∀ v, (w046085 v).v500975 p = v)
    (w649686 : ∀ v, ℓ v = none → w518834 p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, w406324 (u v))
    (s t : v617641) (ht : v343061 (K := w702044 p) p (t.v500975 p) = v482624 f g (v343061 p (s.v500975 p))) :
    ∑ v ∈ N, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ) - w555703 f g * w852782 p n σ ≤
      w530770 (v812354 p N (fun v => w497057 S n (y v) Z (ℓ v) ⊞₂ w497057 S n (y₀ v) Z (w046085 v) ⊞₂ u v) (s.v500975 p))
        (w497057 S n σ Z t) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => w497057 S n (y v) Z (ℓ v) ⊞₂ w497057 S n (y₀ v) Z (w046085 v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ) - (w555703 f g : ℝ) * w852782 p n σ with hL
  set hh : W.M.F := v812354 p N z (s.v500975 p) with w502788
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set E : ℝ := ∑ v ∈ N, ((e v : ℝ) + 1) with hE
  have w076856 : 0 ≤ E := Finset.sum_nonneg fun v _ => by positivity
  have w308160 : (0 : ℝ) ≤ (w555703 f g : ℝ) := by positivity
  have hK : 0 < E + (w555703 f g : ℝ) + w225675 hh + 1 := by
    have := w603083 hh; linarith
  set δ : ℝ := ε / (E + (w555703 f g : ℝ) + w225675 hh + 1) with w930953
  have w472162 : 0 < δ := div_pos hε hK
  have w750954 : (E + (w555703 f g : ℝ) + w225675 hh + 1) * δ = ε := by
    rw [w930953]; field_simp
  set y' : OnePoint (ZMod p) → w228079 r := fun v => ((e v : ℝ≥0)⁻¹) • y v with hy'
  have w273908 : ∀ v, w192414 n (y' v) := fun v i => w883580.w747117.w491507 (hy v i) _
  have hyy' : ∀ v, (e v : ℝ≥0) • y' v = y v := by
    intro v
    show (e v : ℝ≥0) • ((e v : ℝ≥0)⁻¹ • y v) = y v
    by_cases h0 : e v = 0
    · rw [hy0 v h0, h0]; simp
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h0), one_smul]
  have w427851 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y' v i.castSucc l μ ≤ y' v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ w713276
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    by_cases h0 : e v = 0
    · simp [h0]
    · have h := w328243 v i l μ hμ w713276
      have hm : ((e v : ℝ) * μ).toNNReal = (e v : ℝ≥0) * μ.toNNReal := by
        rw [Real.toNNReal_mul (Nat.cast_nonneg _)]; simp
      rw [hm] at h
      calc (e v : ℝ≥0)⁻¹ * y v i.castSucc l μ
          ≤ (e v : ℝ≥0)⁻¹ * (y v i.succ l μ + (e v : ℝ≥0) * μ.toNNReal) := by gcongr
        _ = (e v : ℝ≥0)⁻¹ * y v i.succ l μ + μ.toNNReal := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0), one_mul]
  have w353640 : ∀ v, ℓ v = none → w518834 p (y' v) := by
    intro v w573381 i j μ hμ
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (w649686 v w573381 i j μ hμ) zero_le
  have hgr : ∀ v, w183652 p n (y v) σ = (e v : ℝ) * w183652 p n (y' v) σ := by
    intro v
    rw [← w157749 S (hy v) hσ w512847 (some 0), ← hyy' v, w802653 S (w273908 v) _ w512847, w126598,
      w157749 S (w273908 v) hσ w512847]
    simp
  let w580876 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → w228079 r := Sum.elim y' y₀
  have w315725 : ∀ j, w192414 n (w580876 j) := by
    rintro (v | v)
    · exact w273908 v
    · exact hy₀ v
  obtain ⟨c⟩ := w914063 S hW hn w512847 hσ w097013 w580876 w315725 w472162
  obtain ⟨η, w998002, w916204, w255161, w492177, w437261, -⟩ := w190435 f g hfg hδ c.w361703
  have hinj : Function.Injective (v343061 (K := w702044 p) p) := (v343061 (K := w702044 p) p).injective
  have hcon : ∀ v ∈ N, w183652 p n (y v) σ - (e v : ℝ) * δ ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (w497057 S n (y v) Z (ℓ v)) η := by
    intro v w573381
    by_cases h0 : e v = 0
    · have w579418 : w497057 S n (y v) Z (ℓ v) = 0 := by
        rw [← hyy' v, w802653 S (w273908 v) _ w512847, h0, Nat.cast_zero, w903466.v720974]
      rw [w579418, w628217.w831344, hgr v, h0]; simp
    · obtain ⟨hfix, hle⟩ := he v w573381 h0
      have w221876 : 0 < w644355 f g (v343061 (K := w702044 p) p v) := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have h1 := c.con (Sum.inl v) (w427851 v) (ℓ v) (w353640 v)
      simp only [w580876, Sum.elim_inl] at h1
      rw [hℓ v] at h1
      have w911673 := w492177 (v343061 (K := w702044 p) p v) (w497057 S n (y' v) Z (ℓ v))
      rw [hfix] at w911673
      set R : ℕ := w644355 f g (v343061 (K := w702044 p) p v) with w726349
      set a : ℝ≥0 := (e v : ℝ≥0) / (R : ℝ≥0) with ha
      have w941112 : (R : ℝ≥0) ≠ 0 := by exact_mod_cast w221876.ne'
      have w350689 : a ≤ 1 := by
        rw [ha]; exact div_le_one_of_le₀ (by exact_mod_cast hle) zero_le
      have w350021 : a * (R : ℝ≥0) = (e v : ℝ≥0) := by rw [ha, div_mul_cancel₀ _ w941112]
      have w054050 : (a : ℝ) * (R : ℝ) = (e v : ℝ) := by exact_mod_cast w350021
      have w857340 := w628217.w508263 (ξ := η) (s := v343061 (K := w702044 p) p v) 0
        ((R : ℝ≥0) • w497057 S n (y' v) Z (ℓ v)) (a : ℝ) ⟨a.2, by exact_mod_cast w350689⟩
      beta_reduce at w857340
      rw [w539883.w976422 _ w350689, smul_smul, w350021, w628217.w831344,
        ← w802653 S (w273908 v) (e v : ℝ≥0) w512847, hyy' v] at w857340
      have h7 : (a : ℝ) * ((R : ℝ) * (w183652 p n (y' v) σ - δ)) ≤
          (a : ℝ) * w628217.v748064 (v343061 (K := w702044 p) p v) ((R : ℝ≥0) • w497057 S n (y' v) Z (ℓ v)) η :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) w911673) a.2
      have w376869 : (a : ℝ) * ((R : ℝ) * (w183652 p n (y' v) σ - δ)) =
          (e v : ℝ) * w183652 p n (y' v) σ - (e v : ℝ) * δ := by
        rw [← mul_assoc, w054050]; ring
      rw [hgr v]
      linarith
  have w925635 : ∀ v ∈ N, w183652 p n (y v) σ + w362081 p n (y₀ v) σ - ((e v : ℝ) + 1) * δ ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (z v) η := by
    intro v w573381
    have h1 := hcon v w573381
    have h2 := c.gen (Sum.inr v) (w516450 v) (w046085 v)
    have h3 := c.pos (u v) (hu v)
    simp only [w580876, Sum.elim_inr] at h2
    rw [← w437261] at h2 h3
    have h4 := w628217.w935685 (ξ := η) (s := v343061 (K := w702044 p) p v) (z := w497057 S n (y v) Z (ℓ v))
      (z' := w497057 S n (y₀ v) Z (w046085 v))
    have h5 := w628217.w935685 (ξ := η) (s := v343061 (K := w702044 p) p v)
      (z := w497057 S n (y v) Z (ℓ v) ⊞₂ w497057 S n (y₀ v) Z (w046085 v)) (z' := u v)
    simp only [hz]
    linarith
  set N' : Finset (OnePoint (w702044 p)) := N.map (v343061 (K := w702044 p) p) with hN'
  set z' : OnePoint (w702044 p) → W.M.F := fun w => z (Function.invFun (v343061 (K := w702044 p) p) w) with hz'
  have w808970 : ∀ v, z' (v343061 (K := w702044 p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have w498103 : L - E * δ - (w555703 f g : ℝ) * δ ≤ w628217.w943908 N' z' η := by
    have hsum : ∑ v ∈ N, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ - ((e v : ℝ) + 1) * δ) ≤
        ∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (z v) η := Finset.sum_le_sum w925635
    have w739702 : w628217.w943908 N' z' η = ∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (z v) η - η.v201174 := by
      simp only [w628217.w943908, hN', Finset.sum_map, w808970]
    have w036893 : ∑ v ∈ N, ((e v : ℝ) + 1) * δ = E * δ := by rw [hE, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, w036893] at hsum
    have w375690 : η.v201174 ≤ (w555703 f g : ℝ) * (w852782 p n σ + δ) :=
      le_trans w255161 (mul_le_mul_of_nonneg_left c.w350803 w308160)
    rw [mul_add] at w375690
    rw [w739702, hL]
    linarith
  have hle := (w518792 p N' z').le η w998002
  have w423081 := w628217.w024730 (ξ := η) (η := v090231 p N' z') (s := v343061 (K := w702044 p) p (s.v500975 p))
  have hCf : (v090231 p N' z').v892529 (v343061 (K := w702044 p) p (s.v500975 p)) = hh := by
    rw [w865830]; rfl
  have w887682 : η.v892529 (v343061 (K := w702044 p) p (s.v500975 p)) = c.η.v892529 (v343061 (K := w702044 p) p (t.v500975 p)) := by
    rw [w916204, ← ht]
  rw [hCf, w887682] at w423081
  have w752278 := c.w390840 t
  have hlip := w366186 hh (c.η.v892529 (v343061 (K := w702044 p) p (t.v500975 p))) (w497057 S n σ Z t)
  rw [w044525 hh, w044525 hh] at hlip
  have w760735 := (abs_le.1 hlip).2
  have hm : w225675 hh * dist (c.η.v892529 (v343061 (K := w702044 p) p (t.v500975 p))) (w497057 S n σ Z t) ≤ w225675 hh * δ :=
    mul_le_mul_of_nonneg_left w752278 (w603083 _)
  rw [w044525]
  nlinarith [w750954]

end w920300.w209100
