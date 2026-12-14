module
public import P.M17333
public import P.M63955
public import P.M77118
public import P.M61736
public import P.M75125
public import P.M40264
import P.M52599

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580

open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

theorem w744130 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]


open Classical in
theorem w653926 (w : w178017) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {S t e : ℝ} {k Y N' n i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {w651553 w479881 : w131897 → ZMod ((P : ℕ) ^ n)} {G : Subgroup w328301} [Fintype G] {ε₁ δ' δ η ζ : ℝ}
    (F : w914889 (w.sys P h7) n w651553 w479881 t ((k : ℝ) * t) e S k i₀ om (w000129 Y N') G Y N'
      (w692662.v259673 Y S) ε₁ δ' δ S η (δ ^ 2 / 4) ζ)
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (w980483 : w692662.v259673 Y S ≤ Y) (hk : k ≤ w692662.v259673 Y S) (ht : 0 < t)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1) [NeZero (w692662.v259673 Y S)]
    (w498202 : Y ≤ (P : ℕ)) (w768970 : (P : ℕ) ≤ Y + w692662.v259673 Y S) (w465220 : 4 * w692662.v259673 Y S + k ≤ (P : ℕ))
    (w787951 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w692662.v259673 Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (w031684 : (k : ℝ) * (k + 1) / w692662.v259673 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin (w692662.v259673 Y S)) × G =>
        ¬ (w871523 (G := G) w.A Y N' (w692662.v259673 Y S) t (1 / 2 + e.toNNReal) hY hN w980483 hk ht hθ hθ₁ x).w767388 P).card
        : ℝ) / Fintype.card (Fin k → (Bool × Fin (w692662.v259673 Y S)) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × Fin (w692662.v259673 Y S)) × G,
        if (w871523 (G := G) w.A Y N' (w692662.v259673 Y S) t (1 / 2 + e.toNNReal) hY hN w980483 hk ht hθ hθ₁ x).w767388 P
        then dist ((w871523 (G := G) w.A Y N' (w692662.v259673 Y S) t (1 / 2 + e.toNNReal) hY hN w980483 hk ht hθ hθ₁
            x).w747386 P (w.A.res P) (w.v896483 P n ![om, om] ![w651553, w479881]))
          (w.v896483 P n ![w321511 (w610601 t ((k : ℝ) * t)) e om, w136937 e om] ![w651553, w479881]) else 0) /
      Fintype.card (Fin k → (Bool × Fin (w692662.v259673 Y S)) × G) ≤ S⁻¹ ^ 8 := by
  set H' := w692662.v259673 Y S with w837062
  set D := w871523 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN w980483 hk ht hθ hθ₁ with hD
  set w705812 : (Fin k → (Bool × Fin H') × G) → Prop := fun x => w618067 (w102199 (P : ℕ) Y H' G) (w739813 (P : ℕ) H' k) x
    with w536993
  have w553870 : ∀ x, w705812 x → (D x).w767388 P := fun x hx =>
    (w199137 w.A hY hN w980483 hk ht hθ hθ₁ w498202 w768970 w465220 x).2 (by rw [w252553 hk hx]; exact hx)
  have w531659 := w345553 (G := G) w980483 hk w498202 w768970 w465220
  have w773853 : (0 : ℝ) < Fintype.card (Fin k → (Bool × Fin H') × G) := by
    have : Nonempty (Fin k → (Bool × Fin H') × G) := ⟨w818511 hk⟩
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have w190203 : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have w094685 : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right w190203 hS2
      _ ≤ S⁻¹ ^ 8 / 2 := w031684
  have w729437 : 0 ≤ S⁻¹ ^ 8 := by positivity
  have w487421 : ((Finset.univ.filter fun x => ¬ (D x).w767388 P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ w705812 x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (w553870 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (D x).w767388 P).card : ℝ) / Fintype.card (Fin k → (Bool × Fin H') × G)
        ≤ (Finset.univ.filter fun x => ¬ w705812 x).card / Fintype.card (Fin k → (Bool × Fin H') × G) :=
          div_le_div_of_nonneg_right w487421 w773853.le
      _ ≤ (k : ℝ) * (k + 1) / H' := w531659
      _ ≤ S⁻¹ ^ 8 := by linarith
  · have w291635 : w.v896483 P n ![w321511 (w610601 t ((k : ℝ) * t)) e om, w136937 e om] ![w651553, w479881] =
        (w.core P).v133105 (w255659 (w.sys P h7) n (w218785 t ((k : ℝ) * t) e om) w651553 ⊞₂
          w255659 (w.sys P h7) n (w356057 e om) w479881) := by
      simp only [w178017.v896483, w441121, w178017.v439092, dif_pos h7, Core.w046540, w218785, w356057,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    set w276290 := w255659 (w.sys P h7) n (w218785 t ((k : ℝ) * t) e om) w651553 ⊞₂ w255659 (w.sys P h7) n (w356057 e om) w479881
      with w080178
    set d : (Fin k → (Bool × Fin H') × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (w504988 (P : ℕ) (w102199 (P : ℕ) Y H' G)
          (w733407 (w.sys P h7) n om w651553 w479881 t e Y N' H' (w000129 Y N') G) y).v892529
            ((0 : w702044 (P : ℕ)) : OnePoint (w702044 (P : ℕ)))) w276290 with hd
    have w424931 : ∀ x, (D x).w767388 P → dist ((D x).w747386 P (w.A.res P) (w.v896483 P n ![om, om] ![w651553, w479881]))
        (w.v896483 P n ![w321511 (w610601 t ((k : ℝ) * t)) e om, w136937 e om] ![w651553, w479881]) = d (w837065 Y H' hk x) := by
      intro x hx
      rw [w740125 w h7 ![w651553, w479881] hY hN w980483 hk ht hθ hθ₁ x hx, w291635, (w.core P).w188693.dist_eq]
      rfl
    have w347446 : ∀ y, d y ≤ 20 * S ^ 2 := fun y => w034479 F y
    have w579870 : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have w264161 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have w220495 : ∀ x, (if (D x).w767388 P then dist ((D x).w747386 P (w.A.res P) (w.v896483 P n ![om, om] ![w651553, w479881]))
        (w.v896483 P n ![w321511 (w610601 t ((k : ℝ) * t)) e om, w136937 e om] ![w651553, w479881]) else 0) ≤
        (if w705812 x then d x else 0) + (if w705812 x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (D x).w767388 P <;> by_cases hx : w705812 x
      · rw [if_pos hg, if_pos hx, if_pos hx, w424931 x hg, w252553 hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, w424931 x hg, zero_add]; exact w347446 _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact w579870 x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact w264161
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × Fin H') × G))) => w220495 x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × Fin H') × G, if w705812 x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ w705812 x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have w359813 := w650813 F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at w359813
    have hj := w744130 (fun x => if w705812 x then d x else 0)
      (fun x => by by_cases hx : w705812 x <;> simp only [hx, if_true, if_false] <;> [exact w579870 x; exact le_rfl])
    have hsq : ∀ x, (if w705812 x then d x else 0) ^ 2 = if w705812 x then d x ^ 2 else 0 := fun x => by
      by_cases hx : w705812 x <;> simp [hx]
    simp only [hsq] at hj
    have hA : (∑ x, if w705812 x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) ≤ S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans w787951)
      simpa only [one_div] using w359813
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ w705812 x).card : ℝ) /
        Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ w705812 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left w531659 w264161
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := w031684
    calc _ ≤ ((∑ x, if w705812 x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ w705812 x).card) /
          Fintype.card (Fin k → (Bool × Fin H') × G) := div_le_div_of_nonneg_right hsum w773853.le
      _ = (∑ x, if w705812 x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ w705812 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring


theorem w331626 : w903334 := by
  refine ⟨300, ?_⟩
  intro w ω S G hR t k Y B i₀ n N' _ ht hk hY w223238 w347809 hBS hn hq hlq
  have hS : (100 : ℝ) ≤ S := hR.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.w654244
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have w226118 : Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have w406659 : ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) := fun P hP => by
    have h1 := w223238 P hP
    rwa [← inv_pow] at h1
  have num := fun P (hP : P ∈ ω.S) =>
    w692662.w515679 hS ht hk hY (w406659 P hP).1 (w406659 P hP).2 hq' w226118
  obtain ⟨⟨hnS, -, w038255, w809222, -, -, w463900⟩, ⟨w119855, -, w980483, -, -, -⟩, ⟨w594193, hN2, w121855, w246507⟩, -, -, -⟩ := num P₀ hP₀
  have hζ1 : (S ^ 300)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  refine ⟨?_, w791049 w594193 hN2 hS1 w246507 w223238 hζ1 hq⟩
  intro om hom hle w424931 _
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast w347809
  have he0 : 0 < e := by positivity
  have w908112 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hyps : w464998 t ((k : ℝ) * t) e S k i₀ n om :=
    { w162176 := by linarith
      k_pos := by omega
      w193262 := rfl
      w126749 := he0
      w174030 := w908112
      w917391 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      w321324 := hom
      w856438 := hle
      w538826 := w424931 }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (w406659 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hex : ∀ P (hP : P ∈ ω.S), ∃ w651553 w479881 : w131897 → ZMod ((P : ℕ) ^ n),
      w098394 (w692662.w099884 P n N') ![w651553, w479881] (w545922 Y N') ∧
      ∀ᶠ I in Filter.atTop, ∀ [Fintype (Lift.w790105 (w886509 (w000129 Y N')) I)],
        Nonempty (w914889 (w.sys P (h7 P hP)) n w651553 w479881 t ((k : ℝ) * t) e S k i₀ om (w000129 Y N')
          (Lift.w790105 (w886509 (w000129 Y N')) I) Y N' (w692662.v259673 Y S) (w692662.w759922 S k) (1 / k)
          (S⁻¹ ^ 30) S (w692662.w187482 S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) := by
    intro P hP
    obtain ⟨⟨w621268, hnp, w833424, w471488, w666504, w439650, w406896⟩, ⟨w813697, w968852, w865109, w768970, w465220, w395747⟩, ⟨w284667, w193780, -, -⟩,
      ⟨w237598, hQ, -, hτ, -, -, w355395⟩, ⟨w604525, w482615, hδ1, w045549⟩, -⟩ := num P hP
    exact w270177 (w.sys P (h7 P hP)) w.w012600 hyps w284667 w193780 w439650 hQ w237598 hS1 w621268 hnp w406896 w833424
      (by omega) w865109 w395747 w045549 (by positivity) w465220 w471488 w666504 hτ w355395 w604525 w482615 hδ1 (by positivity)
  choose w651553 w479881 hE hI using hex
  have w000881 : ∀ᶠ I in Filter.atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.w790105 (w886509 (w000129 Y N')) I)],
        Nonempty (w914889 (w.sys P (h7 P hP)) n (w651553 P hP) (w479881 P hP) t ((k : ℝ) * t) e S k i₀ om
          (w000129 Y N') (Lift.w790105 (w886509 (w000129 Y N')) I) Y N' (w692662.v259673 Y S) (w692662.w759922 S k)
          (1 / k) (S⁻¹ ^ 30) S (w692662.w187482 S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) :=
    (Filter.eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ => hx
  obtain ⟨I, w293986⟩ := w000881.exists
  haveI : Finite (Lift.w790105 (w886509 (w000129 Y N')) I) := Lift.w107745 _ _
  letI : Fintype (Lift.w790105 (w886509 (w000129 Y N')) I) := Fintype.ofFinite _
  haveI : NeZero (w692662.v259673 Y S) := ⟨by omega⟩
  have w846707 : 0 < t := by linarith
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  refine ⟨Fin k → (Bool × Fin (w692662.v259673 Y S)) × Lift.w790105 (w886509 (w000129 Y N')) I, inferInstance,
    ⟨w818511 w121855⟩, w871523 w.A Y N' (w692662.v259673 Y S) t (1 / 2 + e.toNNReal) w594193 hN2 w980483 w121855 w846707 hθ hθ₁, ?_⟩
  intro P hP
  obtain ⟨F⟩ := w293986 P hP hP
  obtain ⟨⟨-, -, -, -, -, w498202, -⟩, ⟨-, -, -, w768970, w465220, -⟩, -, ⟨-, -, -, -, w438600, -, -⟩, -, ⟨w787951, w031684⟩⟩ := num P hP
  have w424931 := w653926 w (h7 P hP) F w594193 hN2 w980483 w121855 w846707 hθ hθ₁ w498202 w768970 w465220 w787951 w031684 hS1
  refine ⟨w424931.1, ![w651553 P hP, w479881 P hP], ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans w438600⟩, w424931.2⟩

end w883580
