module
public import P.M90321
public import P.M26960
public import P.M47026
public import P.M43166
public import P.M97998
public import P.M42796
public import P.M14941
public import P.M09622
public import P.M26905
public import P.M12300
public import P.M16674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private lemma w333383 {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : v052466) (w767388 : Θ → Nat.Primes → Prop)
    (w396367 : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ => ¬ w767388 θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if w767388 θ P then w396367 θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if w767388 θ P then w396367 θ P else K) ≤ (1 + K) * o := by
  have w128625 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hc : ∀ P ∈ ω.S, ∑ θ, (if w767388 θ P then w396367 θ P else K) ≤ (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
    intro P hP
    have e1 : ∀ θ, (if w767388 θ P then w396367 θ P else K) =
        (if w767388 θ P then w396367 θ P else 0) + (if ¬ w767388 θ P then K else 0) := by
      intro θ
      by_cases h : w767388 θ P <;> simp [h]
    have e2 : ∑ θ, (if ¬ w767388 θ P then K else 0) =
        ((Finset.univ.filter fun θ => ¬ w767388 θ P).card : ℝ) * K := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun θ _ => e1 θ), Finset.sum_add_distrib, e2]
    have a1 := h1 P hP
    have a2 := h2 P hP
    rw [div_le_iff₀ w128625] at a1 a2
    have a3 := mul_le_mul_of_nonneg_right a1 hK
    nlinarith
  have hsum : ∑ θ, ∑ P ∈ ω.S, ω.w P * (if w767388 θ P then w396367 θ P else K) ≤ ∑ w217599 : Θ, (1 + K) * o := by
    have w694113 : ∑ w217599 : Θ, (1 + K) * o = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [w694113, Finset.sum_comm]
    calc ∑ P ∈ ω.S, ∑ θ, ω.w P * (if w767388 θ P then w396367 θ P else K)
        = ∑ P ∈ ω.S, ω.w P * ∑ θ, (if w767388 θ P then w396367 θ P else K) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ P ∈ ω.S, ω.w P * ((Fintype.card Θ : ℝ) * ((1 + K) * o)) :=
          Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hc P hP) (ω.nonneg P)
      _ = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by rw [← Finset.sum_mul, ω.w654244, one_mul]
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨θ, hθ⟩

set_option maxHeartbeats 800000 in
theorem w178017.w107363 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {V : Fin 2 → w131897 → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ} {o : ℝ} {Hn : ℕ} {t₀ lam σ : ℝ}
    (w424931 : w.w874342 ω S n V γ e i₀ o Hn t₀ lam σ) (ho : o ≤ S⁻¹ ^ 8) (ht₀ : S ^ 4 ≤ t₀) (w486122 : t₀ ≤ lam)
    (w605702 : lam ≤ G)
    (hσ : 1 ≤ σ) (w413779 : σ ≤ S) (w691000 : Real.log Hn ≤ S) (w418518 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e)
    (he : e ≤ 1) (hi₀ : i₀ + 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : w849085 i₀ om) (w766938 : ∀ i μ, (om i μ : ℝ) ≤ S - 1)
    (w328243 : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0)
    (hlip : ∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|)
    (ht : w.w733139 ω S n (fun _ => ![om, om]) V) {B e' : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ G) (w681963 : e' ≤ 3 / 2)
    (h : w.w463243 ω S n (fun _ => ![om, om]) V B e') :
    w.w463243 ω S n (fun _ => ![w883580.w321511 γ e om, w883580.w136937 e om]) V
      (B + S ^ 30 + 4 * w.w809109 * lam * (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) ^ 2 * Real.log (2 * Hn))
      (e' + 2 / S) := by
  classical
  have hq := hreg.1
  obtain ⟨w088852, w903318, w817782, w528228⟩ := hq
  have hω : w.w231743 ω := hreg.2.1
  have w234599 : w.w809109 ≤ S := hreg.w490487
  have hc0 : 0 ≤ w.w809109 := le_trans (Nat.cast_nonneg _) w.w284840
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w417284 : 1 ≤ G := by
    have : (1 : ℝ) ≤ S ^ 50 := one_le_pow₀ hS1
    linarith
  have w736210 : 0 < G := by linarith
  obtain ⟨y, f, hy, w029106, w654999, hf⟩ := h
  set ρ₀ : ℝ := 40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 with w389695
  have w842921 : 0 ≤ Real.log (σ * G ^ 2) := Real.log_nonneg (by nlinarith)
  have w099464 : 4 ≤ ρ₀ := by nlinarith
  have w480889 : ρ₀ ≤ 200 * S ^ 2 := w883580.w635530.w410547 w088852 w417284 w817782 hσ w413779
  have ht' : w.w733139 ω S n (fun _ => ![w883580.w321511 γ e om, w883580.w136937 e om]) V :=
    w988165.w971438 w w418518 hγ he₀ hi₀ hom w766938 ht
  obtain ⟨Θ, _, _, D, hD⟩ := w424931 om hom (fun i μ => by linarith [w766938 i μ]) w328243 hlip
  have w169809 : ∀ P ∈ ω.S, ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n), w.w098394 P n (v918804 S) E V ∧
      (∑ θ, if (D θ).w767388 P then
          dist ((D θ).w747386 P (w.A.res P) (w.v886128.v896483 P n ![om, om] E))
            (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] E)
        else 0) / Fintype.card Θ ≤ o := fun P hP => (hD P hP).2
  choose! w612598 w203611 using w169809
  set K : ℝ := S ^ 3 + ρ₀ + 5 + S ^ 2 with w423438
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨θ, hθ⟩ := w333383 ω (fun θ P => (D θ).w767388 P)
    (fun θ P => dist ((D θ).w747386 P (w.A.res P) (w.v886128.v896483 P n ![om, om] (w612598 P)))
      (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] (w612598 P))) hK0 (fun P hP => (hD P hP).1)
    (fun P hP => (w203611 P hP).2)
  set w993579 := D θ with w460181
  have w958429 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
    linarith
  have w381486 : 0 < t₀ := by linarith
  have w740422 : 0 < lam := by linarith
  have w666504 : (w993579.k : ℝ) * t₀ = lam := w993579.w685644
  have w532320 : 0 < (w993579.k : ℝ) := by
    by_contra hc
    have : (w993579.k : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [this, zero_mul] at w666504
    linarith
  have w578897 : 1 ≤ w993579.k := by exact_mod_cast w532320
  have w009056 : (w993579.k : ℝ) ≤ G := by
    have : (w993579.k : ℝ) ≤ lam := by
      calc (w993579.k : ℝ) = w993579.k * 1 := by ring
        _ ≤ w993579.k * t₀ := by gcongr
        _ = lam := w666504
    linarith
  have w220145 : 1 ≤ Hn := by
    have w254759 := w993579.read ⟨0, w578897⟩
    have hle := w993579.w671160 ⟨0, w578897⟩ 0 1
    by_contra hc
    have w152520 : Hn = 0 := by omega
    have w748104 : (Hn : ℝ) = 0 := by exact_mod_cast w152520
    have hz : NumberField.house ((w993579.w858857 ⟨0, w578897⟩ 0 1 : 𝓞 L) : L) = 0 :=
      le_antisymm (by linarith) (NumberField.house_nonneg _)
    have hz' : ((w993579.w858857 ⟨0, w578897⟩ 0 1 : 𝓞 L) : L) = 0 := by
      unfold NumberField.house at hz
      rw [norm_eq_zero] at hz
      exact (map_eq_zero_iff _ (NumberField.canonicalEmbedding_injective L)).mp hz
    exact w254759 (by exact_mod_cast hz')
  obtain ⟨y', hy', w584954⟩ := w.w122382 hreg w009056 hσ w413779 w993579.w780036 w993579.w491632 w993579.plus
    w993579.w847700 hy le_rfl hB
  set B' : ℝ := B + 2 * w.w809109 * (σ + 1) + 40 * w.w809109 * (S ^ 3 + ρ₀ + 1) * Real.log G with w162204
  have w912534 : ((t₀.toNNReal : ℝ≥0) : ℝ) = t₀ := Real.coe_toNNReal _ w381486.le
  have w332877 : t₀.toNNReal ≠ 0 := by
    intro h0
    rw [h0] at w912534
    simp at w912534
    linarith
  set ℓ : Fin w993579.k → w.W.M.F := fun v => t₀.toNNReal • y' v with w832117
  have hℓ : ∀ v, w.IsRat (ℓ v) (t₀ * (S ^ 3 + ρ₀)) (t₀ * B') := by
    intro v
    have := IsRat.w687812 (hy' v).1 t₀.toNNReal
    rw [w912534] at this
    exact this
  have w667996 : ∀ v a, y.step (a / t₀ + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) ≤ (ℓ v).step a ∧
      (ℓ v).step a ≤ y.step (a / t₀ - (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) := by
    intro v a
    have := (hy' v).2.w927538 w332877 a
    rw [w912534] at this
    exact this
  obtain ⟨w626430, w037486, hδ1, w930318, w502670, -⟩ := w883580.w635530.w209259 w088852 w903318 w817782 hσ w413779 w691000 w532320.le w009056
    w958429 w666504 w605702 w099464 w480889 hB₀ hB
  have w893761 : lam * B' ≤ G ^ 3 :=
    w988165.w270521 w088852 w903318 w817782 hσ w413779 hc0 w234599 w740422.le w605702 w099464 w480889 hB₀ hB
  have w653026 : (1 : ℝ) ≤ 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 := by linarith
  have w421561 : ∑ _v : Fin w993579.k, t₀ * B' ≤ G ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, w666504]
    exact w893761
  have hΛ : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ w417284 (by norm_num)).trans w528228
  have w515050 : w.w809109 ≤ G ^ 3 := by
    have : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) w903318
    have : G ≤ G ^ 3 := le_self_pow₀ w417284 (by norm_num)
    linarith
  obtain ⟨w₁, hw₁, w864584⟩ := w731877 w ω w626430 hω w515050 w037486 hδ1 w578897 w993579.w858857 w993579.det_eq
    (fun v v' hvv' => sub_ne_zero.mpr (w993579.w560302 hvv')) w220145 w993579.w671160 w930318 w993579.read hy.fin hy.range w958429
    w653026 hℓ w667996 w502670 w421561 hΛ
  have w803139 : ((lam.toNNReal⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, Real.coe_toNNReal _ w740422.le]
  have w355929 : 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 + 1 = ρ₀ := by rw [w389695]; ring
  have hk' : (w993579.k : ℝ) = lam / t₀ := by rw [eq_div_iff w381486.ne']; exact w666504
  set w₂ : w.W.M.F := lam.toNNReal⁻¹ • w₁ with w621982
  have hw₂ : w.IsRat w₂ (S ^ 3 + ρ₀ + 5)
      (B + S ^ 30 + 4 * w.w809109 * lam * ρ₀ ^ 2 * Real.log (2 * Hn)) := by
    have h2 := IsRat.w687812 hw₁ lam.toNNReal⁻¹
    rw [w803139, w355929] at h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk'] at h2
    refine ⟨h2.fin, h2.mean, w357961.w080701.w032032.w124723 h2.range ?_, h2.ht.trans ?_⟩
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * (S ^ 3 + ρ₀) + 3) + 2 * (lam / t₀)) = S ^ 3 + ρ₀ + 5 / t₀ := by
        field_simp; ring
      rw [heq]
      have : 5 / t₀ ≤ 5 := div_le_self (by norm_num) w958429
      linarith
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * B') + 4 * w.w809109 * (lam / t₀ * t₀ * ρ₀) ^ 2 * Real.log (2 * Hn) +
          w.w809109 * (lam / t₀ * t₀) * (S ^ 3 + 8 * ρ₀) * Real.log (48 * (lam / t₀ * t₀) * ρ₀)) =
          B' + 4 * w.w809109 * lam * ρ₀ ^ 2 * Real.log (2 * Hn) +
            w.w809109 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
        have : lam / t₀ * t₀ = lam := by field_simp
        rw [this]; field_simp
      rw [heq]
      have := w988165.w683114 w088852 hc0 w234599 w417284 w817782 hσ w413779 (by linarith) w605702 w099464 w480889
      rw [w162204]
      linarith
  have w551961 : 0 ≤ v918804 S := by unfold v918804; positivity
  have w370334 : ∀ P ∈ ω.S, w.w098394 P n (4 * v918804 S) (w612598 P) V := fun P hP =>
    ⟨(w203611 P hP).1.1, fun α => ((w203611 P hP).1.2 α).trans (by linarith)⟩
  set c : Nat.Primes → ℝ := fun P => if w993579.w767388 P then
      dist (w993579.w747386 P (w.A.res P) (w.v886128.v896483 P n ![om, om] (w612598 P)))
        (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] (w612598 P))
    else K with w839225
  have hc0 : ∀ P, 0 ≤ c P := by
    intro P; simp only [w839225]; split_ifs
    · exact dist_nonneg
    · exact hK0
  obtain ⟨w798630, w531659, w740289, w829611⟩ := w883580.w635530.w720658 (k := (w993579.k : ℝ)) w088852 w903318 ho ht₀ w486122 w532320.le
    w009056 w099464 w480889
  have w749115 : w357961.v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
  have w622878 : ∀ P ∈ ω.S, w225675 (w.v040221 P w₂) ≤ S ^ 3 + ρ₀ + 5 := fun P hP => by
    rw [(w.w986725 (hω hP) w₂).2]
    exact w936444.w152656 w749115 (by positivity) hw₂.range
  have w337904 : ω.w953472 (S⁻¹ ^ 9) fun P =>
      dist (w.v040221 P w₂) (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] (w612598 P)) ≤
        (f P + c P) + S⁻¹ ^ 2 := by
    refine v052466.w953472.mono ω (v052466.w953472.v873474 ω w584954 w864584) w531659 ?_
    rintro P hP ⟨h1, h2⟩
    have hSp : P ∈ w.w467740 := hω hP
    by_cases w926297 : w993579.w767388 P
    · set nd := w993579.v272779 P with w407864
      have hinj : Function.Injective nd := w926297.1
      have w493207 : ∀ a, w.w102800 P a = w.ι P hSp a := fun a => by simp [w178017.w102800, hSp]
      have w908846 : ∀ v, w546321 (w.ι P hSp) (w993579.w858857 v) (w904492.v749107 (nd v)) = 0 := by
        intro v
        simp only [w407864, w064777.v272779, w493207]
        split_ifs with w783849
        · simp [w546321, w904492.v749107, w783849]
        · simp [w546321, w904492.v749107]
          field_simp
          ring
      have hs : ((0 : w637941 P) : OnePoint (w637941 P)) ∉ Set.range nd := by
        rintro ⟨v, w573381⟩
        exact w926297.2 v w573381
      have w167635 : (w904492.v749107 ((0 : w637941 P) : OnePoint (w637941 P))).1 = 0 := by simp [w904492.v749107]
      have w525928 : ∀ (w925012 : Fin w993579.k → (w.A.res P).M.F) v,
          (fun x => if h : ∃ v, nd v = x then w925012 h.choose else 0) (nd v) = w925012 v := by
        intro w925012 v
        have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
        simp only [dif_pos hex]
        exact congrArg w925012 (hinj hex.choose_spec)
      set mm := w.v886128.v896483 P n ![om, om] (w612598 P) with w269811
      set L₁ : Fin w993579.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((w.v040221 P y ⊞₂ (w.A.res P).F (w993579.w780036 v)) ⊞₂ (w.A.res P).F (w993579.w491632 v)) with w940441
      set L₂ : Fin w993579.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((mm ⊞₂ (w.A.res P).F (w993579.w780036 v)) ⊞₂ (w.A.res P).F (w993579.w491632 v)) with w875966
      set z₁ : OnePoint (w637941 P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₁ h.choose else 0 with w783758
      set z₂ : OnePoint (w637941 P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₂ h.choose else 0 with w440666
      have w328629 : ∀ v, z₁ (nd v) = L₁ v := w525928 L₁
      have w500037 : ∀ v, z₂ (nd v) = L₂ v := w525928 L₂
      have w256214 : w993579.w747386 P (w.A.res P) mm =
          lam.toNNReal⁻¹ • w926984 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : w637941 P) : OnePoint (w637941 P)) := rfl
      have w423081 := h2 hSp nd hinj w908846 _ hs w167635 z₁
      have hA : ∑ v, dist (w.v040221 P (ℓ v)) (z₁ (nd v)) ≤ ∑ _v : Fin w993579.k, t₀ * (4 * G⁻¹ ^ 2) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [w328629 v]
        simp only [w832117, w940441, w178017.w048352, w903466.v039638, w912534]
        exact mul_le_mul_of_nonneg_left (h1 v) w381486.le
      have hB0 : ∑ v, (z₁ (nd v)).v463997 = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [w328629 v]
        simp only [w940441, w560912.w064075, w560912.w115079, (w.w986725 hSp y).1, hy.mean,
          (w058570.w292090 (w.A.res P) (w993579.plus v).1).1, (w058570.w292090 (w.A.res P) (w993579.plus v).2).1]
        simp
      have hC : dist (w926984 (P : ℕ) (Finset.univ.image nd) z₁ ((0 : w637941 P) : OnePoint (w637941 P)))
          (w926984 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : w637941 P) : OnePoint (w637941 P))) ≤
          ∑ _v : Fin w993579.k, t₀ * f P := by
        refine (w228926 _ _ z₁ z₂ _).trans ?_
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [w328629 v, w500037 v]
        simp only [w940441, w875966]
        refine (w903466.v039638 t₀.toNNReal _ _).le.trans ?_
        rw [w912534]
        refine mul_le_mul_of_nonneg_left ?_ w381486.le
        refine (w933315 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (w933315 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        exact hf P hP (w612598 P) (w203611 P hP).1
      have w703883 : ∑ _v : Fin w993579.k, t₀ * (4 * G⁻¹ ^ 2) = lam * (4 * G⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, w666504]
      have w182475 : ∑ _v : Fin w993579.k, t₀ * f P = lam * f P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, w666504]
      rw [hB0, abs_zero] at w423081
      have w110546 : dist (w.v040221 P w₁)
          (w926984 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : w637941 P) : OnePoint (w637941 P))) ≤
          lam * (4 * G⁻¹ ^ 2) + 2 * w993579.k + S⁻¹ ^ 10 + lam * f P := by
        have := dist_triangle (w.v040221 P w₁)
          (w926984 (P : ℕ) (Finset.univ.image nd) z₁ ((0 : w637941 P) : OnePoint (w637941 P)))
          (w926984 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : w637941 P) : OnePoint (w637941 P)))
        linarith
      have w469865 : dist (w.v040221 P w₂) (w993579.w747386 P (w.A.res P) mm) =
          lam⁻¹ * dist (w.v040221 P w₁)
            (w926984 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : w637941 P) : OnePoint (w637941 P))) := by
        rw [w621982, w178017.w048352, w256214, w903466.v039638, w803139]
      have w999239 : lam⁻¹ * (lam * (4 * G⁻¹ ^ 2) + 2 * w993579.k + S⁻¹ ^ 10 + lam * f P) =
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hk']
        field_simp
      have w780940 : dist (w.v040221 P w₂) (w993579.w747386 P (w.A.res P) mm) ≤
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [w469865, ← w999239]
        exact mul_le_mul_of_nonneg_left w110546 (inv_nonneg.mpr w740422.le)
      have w860387 : c P = dist (w993579.w747386 P (w.A.res P) mm)
          (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] (w612598 P)) := by
        simp only [w839225]
        exact if_pos w926297
      have := dist_triangle (w.v040221 P w₂) (w993579.w747386 P (w.A.res P) mm)
        (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] (w612598 P))
      rw [w860387]
      linarith
    · have hm := w.w826831 ht' hP (w203611 P hP).1.1
      have hd : dist (w.v040221 P w₂) (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] (w612598 P)) ≤
          w225675 (w.v040221 P w₂) + w225675 (w.v886128.v896483 P n ![w883580.w321511 γ e om, w883580.w136937 e om] (w612598 P)) := by
        unfold w225675
        exact (dist_triangle _ 0 _).trans (le_of_eq (by congr 1; exact dist_comm _ _))
      have w860387 : c P = K := by simp only [w839225, w926297, if_false]
      have := w622878 P hP
      have := w029106 P
      have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
      rw [w860387, w423438]
      linarith
  have w112245 : ∑ P ∈ ω.S, ω.w P * (f P + c P) ≤ e' + 1 / S := by
    have hsplit : ∑ P ∈ ω.S, ω.w P * (f P + c P) =
        ∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * c P := by
      rw [← Finset.sum_add_distrib]; congr 1; ext P; ring
    rw [hsplit]
    have : ∑ P ∈ ω.S, ω.w P * c P ≤ (1 + K) * o := hθ
    have w138854 : (1 + K) * o ≤ 1 / S := by rw [w423438]; exact w798630
    linarith
  have w353203 : e' + 1 / S ≤ S + 1 := by
    have : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
    linarith
  have hfin := w.w890109 hreg ht' hw₂ w829611 w612598 w370334 (fun P => add_nonneg (w029106 P) (hc0 P)) w353203 w112245 w337904
  convert hfin using 1
  ring

end w883580.Field.v690086
