module

public import P.M67794
public import P.M14337
public import P.M82046
public import P.M69900
public import P.M46865
public import P.M49835
public import P.M70593
public import P.M33010
public import P.M13603
public import P.M19182
public import P.M66618
public import P.M97998

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem w482450 (w₀ : w178017 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (w925635 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : w178017 L, w.tov166225 = w₀.tov166225 →
    ∀ {ω : v052466} {S G : ℝ}, w.w913560 ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, w875043 ω n k f β₀ h η → S ^ 12 ≤ h → h / c₀ ≤ G →
    ∀ {q₂ : ℕ} [NeZero q₂], w524132 ω S n q₂ →
    w.w323743 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    ∀ {R B e δ ν : ℝ}, 1 ≤ R → R ≤ S ^ 5 → B ≤ G → 0 ≤ e → e ≤ 1 → 0 ≤ δ → δ ≤ S⁻¹ ^ 10 → 0 ≤ ν →
    (∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)),
      w369767 (fun o i => E i o) → w225675 (w855193 w P n (fun β i => c₀ • w305071 (n := k) f h η r β i) (fun _ => s) E) ≤ ν) →
    (∀ v : ℤ, 1 ≤ v → v ≤ 3 →
      w623087 w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • w305071 (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
        R B e δ) →
    ∀ τ : L ≃ₐ[ℚ] L,
      w623087 w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • w599257 (n := k) f h η r h β i) (fun P _ => w.w293067 P n (τ • ϖ))
        (3 * R + 20) (B + C * (h / c₀ * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * h * R / c₀))) (e + 1 / S)
        (3 * δ + S⁻¹ ^ 11) := by
  obtain ⟨C₁, w215285, hC₁⟩ := w925054.w151289 w925635
  obtain ⟨w357067, hHs⟩ := w648490.w479442 ϖ
  obtain ⟨w145145, w557209, w906346⟩ := w704916.w178086 w₀.tov166225 3 3 w357067
  have hCf : 4 * w145145 + 1 ≤ max C₁ (4 * w145145 + 1) := le_max_right _ _
  refine ⟨max C₁ (4 * w145145 + 1) + 8, by linarith, ?_⟩
  intro w hw ω S G hreg w095606 n N k M r f h η c₀ hc₀ w351714 hcard w518737 β₀ w054873 w965514 w739744 q₂ _ w619423 w604799 R B e δ ν
    hR1 hRS w489823 he0 he1 w522544 w386953 w221587 hν w752278 τ
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have w903318 : S ^ 50 ≤ G := hreg.1.2.1
  have w528228 : G ^ 1000 ≤ ω.Λ := hreg.1.2.2.2
  have hIn : w.w231743 ω := hreg.2.1
  have w916902 : w.w809109 ^ 10 ≤ S := hreg.2.2
  have w336675 : (1 : ℝ) ≤ w.w809109 := le_trans (by norm_num) w.w949725.hundred
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w503470 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have w596847 : S ≤ G := w503470.trans w903318
  have w005050 : (100 : ℝ) ≤ G := w088852.trans w596847
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w596815 : w.w809109 ≤ S := (le_self_pow₀ w336675 (by norm_num)).trans w916902
  have w390162 : (1 : ℝ) ≤ S ^ 12 := one_le_pow₀ hS1
  have w420040 : (1 : ℝ) ≤ h := w054873.2.2.2.2.2.2.1
  have w133326 : 0 < h := by linarith
  have hn1 : 1 ≤ n := w054873.2.2.1
  have w291521 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have w721234 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast w351714
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) w088852
    have h2 : S⁻¹ ^ 10 ≤ S⁻¹ := pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)
    linarith [show (100 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]
  set t : ℝ≥0 := ⟨h / c₀, div_nonneg w133326.le w291521.le⟩ with ht
  set t' : ℝ≥0 := ⟨c₀ / (3 * h), div_nonneg w291521.le (by linarith)⟩ with ht'
  set a : ℝ≥0 := ⟨h, w133326.le⟩ with ha
  have w592256 : (t : ℝ) = h / c₀ := rfl
  have w056973 : (t' : ℝ) = c₀ / (3 * h) := rfl
  have w870350 : (a : ℝ) = h := rfl
  have w702062 : 0 < a := NNReal.coe_pos.mp w133326
  have w684549 : t * c₀ = a := NNReal.eq (by push_cast [w592256, w870350]; field_simp)
  have w254317 : t' * (3 * a) = c₀ := NNReal.eq (by push_cast [w056973, w870350]; field_simp)
  have htt' : (t' : ℝ) * t = 1 / 3 := by rw [w592256, w056973]; field_simp; try ring
  have w774704 : h ≤ (t : ℝ) := by rw [w592256]; exact le_div_self w133326.le w291521 w721234
  have w369017 : (100 : ℝ) ≤ S ^ 12 := le_trans w088852 (le_self_pow₀ hS1 (by norm_num))
  have w342257 : (2 : ℝ) ≤ t := by linarith
  have w449538 : (t : ℝ) ≤ G := w739744
  have w710283 : (t' : ℝ) ≤ 1 / 3 := by
    rw [w056973, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  intro Z w512847
  have w031079 : ∀ v : Fin 3, ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.w356504 P n (v918804 S) (E P) fun ν => w.w623945 1 (Z ν)) →
          w728443 w ω y (fun P => w855193 w P n (fun β i => c₀ • w305071 (n := k) f h η r β i)
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)) e δ := fun v =>
    w752278 ((v.val + 1 : ℕ) : ℤ) (by omega) (by have := v.isLt; omega) Z w512847
  choose y hyR w567796 using w031079
  have w076856 : ∀ P ∈ ω.S, ∃ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n (v918804 S) E fun ν => w.w623945 1 (Z ν) := by
    intro P hP
    have hPs : P ∈ w.w467740 := hIn hP
    have w407423 : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₂ := w619423 P hP
    have w912229 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have w864776 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have w903394 : ((P : ℕ) : ℝ) ^ n ≤ q₂ := le_trans (le_mul_of_one_le_right w912229 w864776) w407423
    have hPQ : (P : ℕ) ^ n ≤ q₂ := by exact_mod_cast w903394
    have hq : (0 : ℝ) < q₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q₂))
    have hd : (Fintype.card w.D : ℝ) ≤ S := w.w284840.trans w596815
    have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ v918804 S := by
      show _ ≤ S⁻¹ ^ 20
      rw [div_le_iff₀ hq]
      push_cast
      have w327424 : S ≤ S⁻¹ ^ 20 * S ^ 80 := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc S * S ^ 20 = S ^ 21 := by ring
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hd w912229
        _ ≤ (S⁻¹ ^ 20 * S ^ 80) * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right w327424 w912229
        _ = S⁻¹ ^ 20 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
        _ ≤ S⁻¹ ^ 20 * q₂ := mul_le_mul_of_nonneg_left w407423 (by positivity)
    obtain ⟨E, hE⟩ := w.w715382 hPs n (q := fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) q₂ hPQ
      (fun _ => le_rfl) Z (by convert w512847)
    exact ⟨E, by convert w564933.w390263 w hE w032394⟩
  let E₀ : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n) :=
    fun P => if hP : P ∈ ω.S then (w076856 P hP).choose else fun _ _ => 0
  have w636585 : ∀ P ∈ ω.S, w.w356504 P n (v918804 S) (E₀ P) fun ν => w.w623945 1 (Z ν) := fun P hP => by
    simp only [E₀, dif_pos hP]; exact (w076856 P hP).choose_spec
  have w254702 : ∀ v, w225675 (y v) ≤ ν + 3 * e + δ := fun v =>
    w925054.w078840 w hIn (hyR v) (w567796 v E₀ w636585) hδ1 (fun P hP => hν P hP _ _ (by convert (w636585 P hP).1))
  let w858857 : Fin 3 → Matrix (Fin 2) (Fin 2) (𝓞 L) := w648490.w004295
  have hoff : ∀ v, w858857 v 0 0 * (τ • ϖ) + w858857 v 0 1 ≠ 0 := w648490.w320422 (w925635 τ)
  have w940844 : w704916.w872713 w.tov166225 3 3 w357067 w145145 := by rw [hw]; exact w906346
  have w626430 : (100 : ℝ) ≤ G ^ 3 := le_trans w005050 (le_self_pow₀ w417284 (by norm_num))
  have w889387 : R ≤ G := le_trans hRS (le_trans (pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 50)) w903318)
  have w733085 : (t : ℝ) * R ≤ G * G := mul_le_mul w449538 w889387 (by linarith) (by linarith)
  have w633919 : 9 ≤ G * G := by nlinarith
  have w176155 : 4 * (G * G) ≤ G ^ 3 := by
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ G by linarith) (mul_nonneg (by linarith : (0:ℝ) ≤ G) (by linarith : (0:ℝ) ≤ G))
    calc 4 * (G * G) ≤ G * (G * G) := this
      _ = G ^ 3 := by ring
  have hρ : ((3 : ℕ) : ℝ) * ((t : ℝ) * R + 3) ≤ G ^ 3 := by push_cast; linarith
  have w371273 : (t : ℝ) * B ≤ G * G :=
    le_trans (mul_le_mul_of_nonneg_left w489823 t.2) (mul_le_mul_of_nonneg_right w449538 (by linarith))
  have hBs : ∑ _v : Fin 3, (t : ℝ) * B ≤ G ^ 3 := by simp only [Fin.sum_univ_three]; linarith
  have w886179 : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w417284 (by norm_num)) w528228
  have w317100 : Real.log ((3 : ℕ) : ℝ) ≤ G ^ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)
    push_cast at this ⊢; linarith
  have w926199 : w.w809109 ≤ G ^ 3 := by linarith [le_self_pow₀ w417284 (show 3 ≠ 0 by norm_num)]
  obtain ⟨x, hx, w892596⟩ := w925054.w780510 w ω (S := G ^ 3) (δ := (G ^ 3)⁻¹) (by linarith) hIn
    w926199 (by rw [one_div]) (inv_le_one_of_one_le₀ (by linarith)) w858857 w648490.w734484 w648490.w690579 w648490.w693807 (by norm_num) w317100 (τ • ϖ)
    (hHs τ) hoff w557209 w940844 (y := fun v => t • y v) (R := (t : ℝ) * R) (B := fun _ => (t : ℝ) * B)
    (fun v => IsRat.w687812 (hyR v) t) (by positivity) hρ hBs w886179
  refine ⟨t' • x, ?_, ?_⟩
  · have hx' := IsRat.w687812 hx t'
    refine w553956.mono hx' ?_ ?_
    · push_cast
      have e1 : (t' : ℝ) * (3 * ((t : ℝ) * R + 3) + 2 * 3) = 3 * ((t' : ℝ) * t) * R + 15 * t' := by ring
      rw [e1, htt']; linarith
    · set w201609 := max C₁ (4 * w145145 + 1) + 8 with w042412
      have w125807 : w145145 ≤ w201609 := by linarith
      have w096958 : 8 / 3 * w145145 ≤ w201609 := by linarith
      have w966046 : 0 ≤ (ν + 3 * e + 2) ^ 2 := sq_nonneg _
      have w239453 : ∀ v, w225675 (t • y v) = (t : ℝ) * w225675 (y v) := fun v => by
        have h1 := w925054.w800711 (y v) 0 t
        first
          | rw [w903466.v171606] at h1
          | rw [_root_.v171606] at h1
        exact h1
      have w220495 : ∀ v, (w225675 (t • y v) + 2) ^ 2 ≤ ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := fun v => by
        rw [w239453]
        have h0 : 0 ≤ w225675 (y v) := dist_nonneg
        have h1 := w254702 v
        have h2 : (t : ℝ) * w225675 (y v) ≤ t * (ν + 3 * e + δ) := mul_le_mul_of_nonneg_left h1 t.2
        have h3 : (t : ℝ) * δ ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 t.2
        have h4 : (0 : ℝ) ≤ t * w225675 (y v) := mul_nonneg t.2 h0
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have w182475 : ∑ v : Fin 3, (w225675 ((fun v => t • y v) v) + 2) ^ 2 ≤ 3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := by
        simp only [Fin.sum_univ_three]; linarith [w220495 0, w220495 1, w220495 2]
      have w603828 : (2 : ℝ) ≤ t * R := by
        have := mul_le_mul w342257 hR1 (by norm_num) (by positivity : (0 : ℝ) ≤ t); linarith
      have w463900 : Real.log (2 * ((t : ℝ) * R + 3)) ≤ 2 * Real.log (2 * t * R) := by
        have h1 := Real.log_pow (2 * (t : ℝ) * R) 2
        push_cast at h1
        rw [← h1]
        apply Real.log_le_log (by positivity)
        have hq := mul_le_mul_of_nonneg_right w603828 (by linarith : (0 : ℝ) ≤ t * R)
        linarith
      have w823810 : 0 ≤ Real.log (2 * ((t : ℝ) * R + 3)) := Real.log_nonneg (by linarith)
      have w745081 : ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3)) ≤ (4 * t * R) * (2 * Real.log (2 * t * R)) :=
        mul_le_mul (by linarith) w463900 w823810 (by positivity)
      have w662413 : ∑ _v : Fin 3, (t : ℝ) * B = 3 * (t * B) := by simp only [Fin.sum_univ_three]; ring
      rw [w662413]
      have hA := mul_le_mul_of_nonneg_left w182475 w557209
      have hA' := mul_le_mul_of_nonneg_left w745081 w557209
      have w424931 : (t' : ℝ) * (3 * (t * B) + w145145 * ∑ v : Fin 3, (w225675 ((fun v => t • y v) v) + 2) ^ 2 +
          w145145 * ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3))) ≤
          (t' : ℝ) * (3 * (t * B) + w145145 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            w145145 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) := by
        apply mul_le_mul_of_nonneg_left _ t'.2
        linarith
      have heq : (t' : ℝ) * (3 * (t * B) + w145145 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            w145145 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) =
          B + w145145 * (t * (ν + 3 * e + 2) ^ 2) + 8 / 3 * w145145 * (R * Real.log (2 * t * R)) := by
        have e2 : (t' : ℝ) * (3 * (t * B) + w145145 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            w145145 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) = 3 * ((t' : ℝ) * t) * B +
            3 * ((t' : ℝ) * t) * (w145145 * (t * (ν + 3 * e + 2) ^ 2)) + 8 * ((t' : ℝ) * t) * (w145145 * (R * Real.log (2 * t * R))) := by
          ring
        rw [e2, htt']; ring
      have w033666 : 2 * h * R / c₀ = 2 * t * R := by rw [w592256]; ring
      rw [w033666, ← w592256]
      have w502370 : 0 ≤ Real.log (2 * (t : ℝ) * R) := Real.log_nonneg (by linarith)
      have hc1 := mul_le_mul_of_nonneg_right w125807 (mul_nonneg t.2 w966046)
      have w009678 := mul_le_mul_of_nonneg_right w096958 (mul_nonneg (by linarith : (0 : ℝ) ≤ R) w502370)
      beta_reduce at w424931
      have hfin : B + w145145 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) + 8 / 3 * w145145 * (R * Real.log (2 * t * R)) ≤
          B + w201609 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * t * R)) := by
        have w780043 : w145145 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) ≤ w201609 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) := hc1
        have w730691 : 8 / 3 * w145145 * (R * Real.log (2 * (t : ℝ) * R)) ≤ w201609 * (R * Real.log (2 * (t : ℝ) * R)) := w009678
        linarith only [w780043, w730691]
      exact (w424931.trans_eq heq).trans hfin
  · intro E hE
    choose g hg0 hgs hgm using fun v : Fin 3 => w567796 v E hE
    have hS0 : (0 : ℝ) < S := by linarith
    have w263238 : 100 * S ≤ h := by
      have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right w088852 hS0.le
      linarith
    have w202639 : 7 * (t' : ℝ) ≤ 1 / S := by
      rw [w056973]
      have w234599 := mul_le_mul_of_nonneg_right w721234 hS0.le
      calc 7 * (c₀ / (3 * h)) = 7 * c₀ / (3 * h) := by ring
        _ ≤ 1 / S := by
          rw [div_le_div_iff₀ (by positivity) hS0]; linarith
    have w869659 : (G ^ 3)⁻¹ ≤ S⁻¹ ^ 11 := by
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      calc S ^ 11 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
        _ ≤ G := w903318
        _ ≤ G ^ 3 := le_self_pow₀ w417284 (by norm_num)
    have w638335 : (G ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨fun P => (1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ), fun P =>
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hg0 0 P) (hg0 1 P)) (hg0 2 P)))
        (by positivity), ?_, ?_⟩
    · have hsplit : ∑ P ∈ ω.S, ω.w P * ((1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ)) =
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 0 P) + (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 1 P) +
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 2 P) + 7 * (t' : ℝ) * ∑ P ∈ ω.S, ω.w P := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => by ring
      refine (le_of_eq hsplit).trans ?_
      rw [ω.w654244]
      linarith [hgs 0, hgs 1, hgs 2]
    · refine v052466.w953472.mono ω (v052466.w953472.v873474 ω (v052466.w953472.v873474 ω (v052466.w953472.v873474 ω w892596 (hgm 0))
        (hgm 1)) (hgm 2)) (by linarith) ?_
      rintro P hP ⟨⟨⟨hQ, w307765⟩, w146387⟩, w376242⟩
      beta_reduce
      have hP' : P ∈ w.w467740 := hIn hP
      have w670607 := w095606 P hP
      have w978027 := le_max_right C₁ (4 * w145145 + 1)
      have w122963 := le_max_left C₁ (4 * w145145 + 1)
      have w590603 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      have w134757 : 7 ≤ (P : ℕ) := by exact_mod_cast w590603
      have w141004 : C₁ ≤ ((P : ℕ) : ℝ) := by linarith
      have hU : w369767 (fun o i => E P i o) := by convert (hE P hP).1
      have hrp := w518737 P hP
      have hb : ∀ β : Fin N × Fin k × Fin M, w849085 n (w826752 f h η β) := fun β => w925054.w493063 w054873 β
      have hc : ∀ β : Fin N × Fin k × Fin M, w849085 n (w183593 (n := k) f h η β.1) :=
        fun β => w925054.w399970 w054873 β.1
      have hbs : ∀ (β : Fin N × Fin k × Fin M) j μ, w826752 f h η β j μ ≠ 0 →
          μ ∈ w357961.w560388.v383305 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * (a : ℝ) :=
        fun β j μ w713276 => w925054.w771419 w.w012600 w054873 hP β j μ w713276
      have w644801 : ∀ (β : Fin N × Fin k × Fin M) j μ, w826752 f h η β j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * (a : ℝ) :=
        fun β j μ w713276 => by
          obtain ⟨-, h1, h2⟩ := hbs β j μ w713276
          rw [w870350] at h1 h2 ⊢
          exact ⟨by linarith, by linarith⟩
      let T : Fin 3 → (w.A.res P).M.F := fun v => w855193 w P n (fun β i => c₀ • w305071 (n := k) f h η r β i)
        (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)
      have hst : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)), w849085 n (c₀ • w305071 (n := k) f h η r β i) :=
        fun β i => w925054.w591781 (w925054.w083825 (hb β) (hc β) i) c₀
      have w325942 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          w849085 n ((a • w631223 r (w826752 f h η β) (w183593 (n := k) f h η β.1)) i) :=
        fun β i => w925054.w591781 (w925054.w083825 (hb β) (hc β) i) a
      have hT' : ∀ v : Fin 3, w855193 w P n (fun β i => (a • w631223 r (w826752 f h η β) (w183593 (n := k) f h η β.1)) i)
          (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) = t • T v := by
        intro v
        rw [show t • T v = w855193 w P n (fun β i => t • (c₀ • w305071 (n := k) f h η r β i))
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) from
          (w925054.w447156 w P w134757 n (fun β i => c₀ • w305071 (n := k) f h η r β i) hst t _ (E P) (by convert hU)).symm]
        congr 1
        funext β i
        rw [← w684549, mul_smul]
        rfl
      let nd : Fin 3 → OnePoint (w637941 P) := fun v => ((((v.val + 1 : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P))
      have hnd : Function.Injective nd := w648490.w224038 (P : ℕ) (by omega)
      have w387732 : ∀ v, w.ι P hP' (w858857 v 0 0) * (w904492.v749107 (nd v)).1 + w.ι P hP' (w858857 v 0 1) * (w904492.v749107 (nd v)).2 = 0 := by
        intro v
        simp [w858857, w648490.w004295, nd, w904492.v749107, map_intCast]
      let s : OnePoint (w637941 P) := ((((w.w293067 P n (τ • ϖ)).val : ℕ) : w637941 P) : OnePoint (w637941 P))
      have hs : s ∉ Set.range nd := by
        rintro ⟨v, w573381⟩
        have h1 : (((v.val + 1 : ℕ) : ℤ) : w637941 P) = (((w.w293067 P n (τ • ϖ)).val : ℕ) : w637941 P) :=
          OnePoint.coe_injective w573381
        rw [← w925054.w008963 w hP' hn1] at h1
        have w013595 := v.isLt
        exact hC₁ w P hP' w141004 τ ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega) h1.symm
      have w167635 : (w904492.v749107 s).1 = (w904492.v749107 s).2 * w.ι P hP' (τ • ϖ) := by
        have e1 : w904492.v749107 s = ((((w.w293067 P n (τ • ϖ)).val : ℕ) : w637941 P), 1) := by simp [s, w904492.v749107]
        rw [e1, w925054.w008963 w hP' hn1, one_mul]
      let z : OnePoint (w637941 P) → (w.A.res P).M.F := fun p =>
        if p = nd 0 then t • T 0 else if p = nd 1 then t • T 1 else t • T 2
      have w525928 : ∀ v, z (nd v) = t • T v := by
        intro v
        simp only [z]
        split_ifs with h0 h1
        · rw [hnd h0]
        · rw [hnd h1]
        · revert h0 h1
          fin_cases v
          exacts [fun h0 _ => (h0 rfl).elim, fun _ h1 => (h1 rfl).elim, fun _ _ => rfl]
      have w039994 := w925054.w649094 w P w134757 hn1 hrp (E P) (by convert hU) w702062 (fun β => w826752 f h η β)
        (fun β => w183593 (n := k) f h η β.1) hb hc (fun β j μ => w925054.w328910 f h η β j μ) hbs
        (fun β j μ => w925054.w680516 w054873 β j μ) z (fun v => (w525928 v).trans (hT' v).symm)
        (w.w293067 P n (τ • ϖ))
      have hH : w926984 (P : ℕ) (Finset.univ.image nd) z s = w855193 w P n
          (fun β i => ((3 * a) • w604572 r (a : ℝ) (w826752 f h η β) (w183593 (n := k) f h η β.1)) i)
          (fun _ => w.w293067 P n (τ • ϖ)) (E P) := w039994
      have w216564 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          w849085 n (((3 * a) • w604572 r (a : ℝ) (w826752 f h η β) (w183593 (n := k) f h η β.1)) i) :=
        fun β i => w925054.w591781 (w925054.w836381 w133326 (hb β) (hc β) (w644801 β) i) (3 * a)
      have w007697 : w855193 w P n (fun β i => c₀ • w599257 (n := k) f h η r h β i) (fun _ => w.w293067 P n (τ • ϖ)) (E P) =
          t' • w855193 w P n (fun β i => ((3 * a) • w604572 r (a : ℝ) (w826752 f h η β) (w183593 (n := k) f h η β.1)) i)
            (fun _ => w.w293067 P n (τ • ϖ)) (E P) := by
        rw [← w925054.w447156 w P w134757 n
          (fun β i => ((3 * a) • w604572 r (a : ℝ) (w826752 f h η β) (w183593 (n := k) f h η β.1)) i) w216564 t' _ (E P) (by convert hU)]
        congr 1
        funext β i
        rw [← w254317, mul_smul]
        rfl
      have hm : ∀ v, (z (nd v)).v463997 = 0 := fun v => by
        rw [w525928 v, ← hT' v]
        exact w925054.w991106 w P w134757 n _ w325942 _ (E P) (by convert hU)
      have w672845 : ∀ v, dist (w.v040221 P (t • y v)) (z (nd v)) = (t : ℝ) * dist (w.v040221 P (y v)) (T v) := fun v => by
        rw [w525928 v, w.w048352, w925054.w800711]
      have hQx := hQ hP' nd hnd w387732 s hs w167635 z
      beta_reduce at hQx
      simp only [Fin.sum_univ_three, hm, add_zero, abs_zero, w672845] at hQx
      have hD : dist (w.v040221 P x) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
          (t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹ := by
        have e0 := mul_le_mul_of_nonneg_left w307765 (NNReal.coe_nonneg t)
        have e1 := mul_le_mul_of_nonneg_left w146387 (NNReal.coe_nonneg t)
        have e2 := mul_le_mul_of_nonneg_left w376242 (NNReal.coe_nonneg t)
        push_cast at hQx
        linarith
      rw [w007697, w.w048352, w925054.w800711, ← hH]
      have h1 := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg t')
      have e : (t' : ℝ) * ((t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹) =
          ((t' : ℝ) * t) * (g 0 P + g 1 P + g 2 P) + 3 * ((t' : ℝ) * t) * δ + 6 * t' + t' * (G ^ 3)⁻¹ := by ring
      rw [e, htt'] at h1
      have h2 : (t' : ℝ) * (G ^ 3)⁻¹ ≤ t' := mul_le_of_le_one_right (NNReal.coe_nonneg t') w638335
      have h3 : (0 : ℝ) ≤ S⁻¹ ^ 11 := by positivity
      linarith

end w920300.v493898
