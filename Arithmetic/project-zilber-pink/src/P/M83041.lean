module
public import P.M67883
public import P.M07723

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c : ℕ} {sc : w816080} {g : w566519} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA w563421 : κ → ℕ} {S : κ → v088177 g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, w131897 → w778835 w.D (q α)} {V : ∀ α, w131897 → Θ α} {Ps : Finset (v921748 L)}
  {s : κ → v921748 L → ℝ}

theorem w946605 (Ps : Finset (v921748 L)) (P : Nat.Primes) (hP : w767388 L P) :
    (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcard : Nat.card (𝓞 L →+* w637941 P) = Module.finrank ℚ L :=
    w379014 (L := L) (P : ℕ) hP
  haveI : Finite (𝓞 L →+* w637941 P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  let F : (Ps.filter fun p => p.1.P = P) → (𝓞 L →+* w637941 P) := fun x =>
    cast (congrArg (fun Q => 𝓞 L →+* w637941 Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι
  have hF : Function.Injective F := by
    rintro ⟨⟨⟨w047994, w842246⟩, g1⟩, m1⟩ ⟨⟨⟨w260135, ι2⟩, g2⟩, w066881⟩ he
    have h1 : w047994 = P := (Finset.mem_filter.1 m1).2
    have h2 : w260135 = P := (Finset.mem_filter.1 w066881).2
    subst h1
    subst h2
    have hι : w842246 = ι2 := (cast_inj _).1 he
    subst hι
    rfl
  calc (Ps.filter fun p => p.1.P = P).card = Nat.card (Ps.filter fun p => p.1.P = P) :=
        (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (𝓞 L →+* w637941 P) := Nat.card_le_card_of_injective F hF
    _ = Module.finrank ℚ L := hcard

theorem w136614 (Ps : Finset (v921748 L)) (T : ℝ) (w404670 : 0 ≤ T) (hT : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ T) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * T := by
  classical
  have w423081 : ∀ P ∈ Ps.image (fun p : v921748 L => p.1.P),
      (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
    intro P hP
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hP
    exact w946605 Ps p0.1.P p0.2
  have h1 := Finset.card_le_mul_card_image (f := fun p : v921748 L => p.1.P) Ps (Module.finrank ℚ L) w423081
  have h2 : (Ps.image fun p : v921748 L => p.1.P).card ≤ ⌊T⌋₊ := by
    calc (Ps.image fun p : v921748 L => p.1.P).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
          · intro P hP
            have hP' : P ∈ Ps.image (fun p : v921748 L => p.1.P) := hP
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hP'
            show ((p0.1.P : ℕ)) ∈ Finset.Icc 1 ⌊T⌋₊
            exact Finset.mem_Icc.2 ⟨p0.1.P.2.one_lt.le, Nat.le_floor (hT p0 hp0)⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
      _ = ⌊T⌋₊ := by simp
  have h3 : ((Ps.image fun p : v921748 L => p.1.P).card : ℝ) ≤ T :=
    (Nat.cast_le.2 h2).trans (Nat.floor_le w404670)
  calc (Ps.card : ℝ) ≤ ((Module.finrank ℚ L * (Ps.image fun p : v921748 L => p.1.P).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = Module.finrank ℚ L * ((Ps.image fun p : v921748 L => p.1.P).card : ℝ) := by push_cast; ring
    _ ≤ Module.finrank ℚ L * T := by gcongr

theorem w572497.w775467 (h : w572497 w c sc g σ iA w563421 S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  obtain ⟨-, -, w462571, -⟩ := h.w473136 p hp
  have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  haveI : Nonempty w.D := w.b.index_nonempty
  exact (le_self_pow₀ h1 Fintype.card_ne_zero).trans w462571

theorem w572497.w336922 (h : w572497 w c sc g σ iA w563421 S q X V Ps s) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * sc.T := by
  exact w136614 Ps sc.T ((Nat.cast_nonneg _).trans h.card) h.w775467

theorem w837717 (κ : Type) [Fintype κ] (Ps : Finset (v921748 L)) (n : ℕ) :
    Fintype.card (w820567 κ Ps n) = Fintype.card κ + Ps.card * (Fintype.card κ * (2 * n + 1)) := by
  simp only [w820567, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem w572497.w230057 (h : w572497 w c sc g σ iA w563421 S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (w820567 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w404670 : (0 : ℝ) ≤ sc.T := zero_le_one.trans w857782
  have w579870 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have w633613 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
    have w754179 : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ w579870 hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have w643135 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have w004267 : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) w643135 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left w004267 w579870
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  rw [w837717]
  push_cast
  have hk := h.card
  have w532320 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hm' : (Ps.card : ℝ) ≤ sc.T / 100 * sc.T := h.w336922.trans (mul_le_mul_of_nonneg_right w633613 w404670)
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hA : (Fintype.card κ : ℝ) * (2 * sc.n + 1) ≤ sc.T * (2 * sc.T + 1) :=
    mul_le_mul hk (by linarith) (by positivity) w404670
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤
      (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) :=
    mul_le_mul hm' hA (by positivity) (by positivity)
  have w944431 : (10 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w828013 : 10 * sc.T ^ 3 ≤ sc.T ^ 4 := by
    have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right w944431 (by positivity)
  have w216720 : 10 * sc.T ≤ sc.T ^ 4 := by
    have w977972 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ w857782 (by norm_num)
    linarith
  nlinarith

theorem w572497.w291243 (h : w572497 w c sc g σ iA w563421 S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Module.finrank ℚ L : ℝ) * Fintype.card (w820567 κ Ps sc.n) ≤ sc.T ^ 5 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w404670 : (0 : ℝ) ≤ sc.T := zero_le_one.trans w857782
  have w579870 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have w633613 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
    have w754179 : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ w579870 hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have w643135 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have w004267 : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) w643135 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left w004267 w579870
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  have hN := h.w230057 hT hd hn
  have w595136 : (0 : ℝ) ≤ Fintype.card (w820567 κ Ps sc.n) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
  calc (Module.finrank ℚ L : ℝ) * Fintype.card (w820567 κ Ps sc.n) ≤ (sc.T / 100) * (sc.T ^ 4 / 2) :=
        mul_le_mul w633613 hN w595136 (by positivity)
    _ = sc.T ^ 5 / 200 := by ring
    _ ≤ sc.T ^ 5 := by linarith

end w883580.Field.v690086.w993584
