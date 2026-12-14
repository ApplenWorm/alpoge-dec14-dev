module
public import P.M00268
import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height Module w121505

private lemma w631641 (q : ℚ) :
    Real.log q.den ≤ logHeight ![(1 : ℚ), q] ∧
      Real.log (max 1 |(q.num : ℝ)|) ≤ logHeight ![(1 : ℚ), q] := by
  have h : logHeight ![(1 : ℚ), q] = Real.log (max (q.num.natAbs : ℝ) q.den) := by
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
    push_cast
    rfl
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [h]
  constructor
  · exact Real.log_le_log (by linarith) (le_max_right _ _)
  · have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hmax : max 1 |(q.num : ℝ)| ≤ max (q.num.natAbs : ℝ) q.den := by
      rw [habs]
      exact max_le (hden.trans (le_max_right _ _)) (le_max_left _ _)
    exact Real.log_le_log (by positivity) hmax

private lemma w291279 (a b : ℤ) : w439130.v023688 (a * b) ≤ w439130.v023688 a + w439130.v023688 b := by
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [abs_mul]
  refine max_le ?_ ?_
  · nlinarith [le_max_left (1 : ℝ) |(a : ℝ)|, le_max_left (1 : ℝ) |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private lemma w387302 {ι : Type} [Fintype ι] (c : ι → ℚ) (B : ℝ)
    (hc : ∀ i, logHeight ![(1 : ℚ), c i] ≤ B) :
    ∃ (n : ℤ) (N : ι → ℤ), 0 < n ∧ (∀ i, c i = (N i : ℚ) / n) ∧
      w439130.v023688 n ≤ Fintype.card ι * B ∧ ∀ i, w439130.v023688 (N i) ≤ (Fintype.card ι + 1) * B := by
  set n : ℤ := ∏ i, ((c i).den : ℤ) with w910356
  have hn : 0 < n := Finset.prod_pos fun i _ => by exact_mod_cast (c i).den_pos
  have hdvd : ∀ i, ((c i).den : ℤ) ∣ n := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have w555781 : w439130.v023688 n ≤ Fintype.card ι * B := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold w439130.v023688
    rw [abs_of_pos (by exact_mod_cast hn), max_eq_right hn1, w910356]
    push_cast
    rw [Real.log_prod (fun i _ => by have := (c i).den_pos; positivity)]
    calc ∑ i, Real.log ((c i).den : ℝ) ≤ ∑ _i : ι, B :=
          Finset.sum_le_sum fun i _ => (w631641 (c i)).1.trans (hc i)
      _ = Fintype.card ι * B := by simp
  refine ⟨n, fun i => (c i).num * (n / (c i).den), hn, fun i => ?_, w555781, fun i => ?_⟩
  · have w567160 : (((c i).den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (c i).den_nz
    have w143865 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Int.cast_mul, Int.cast_div (hdvd i) w567160]
    conv_lhs => rw [← Rat.num_div_den (c i)]
    field_simp
    push_cast
    ring
  · have hq : 0 < (n / (c i).den : ℤ) :=
      Int.ediv_pos_of_pos_of_dvd hn (by exact_mod_cast (c i).den_pos.le) (hdvd i)
    have hle : w439130.v023688 (n / (c i).den) ≤ w439130.v023688 n := by
      unfold w439130.v023688
      refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
      rw [abs_of_pos (by exact_mod_cast hq), abs_of_pos (by exact_mod_cast hn)]
      exact_mod_cast Int.ediv_le_self _ hn.le
    calc w439130.v023688 ((c i).num * (n / (c i).den))
        ≤ w439130.v023688 (c i).num + w439130.v023688 (n / (c i).den) := w291279 _ _
      _ ≤ B + Fintype.card ι * B :=
          add_le_add ((w631641 (c i)).2.trans (hc i)) (hle.trans w555781)
      _ = (Fintype.card ι + 1) * B := by ring

private lemma w393994 {K : Type} [Field K] [CharZero K] {m : ℕ} {θ α : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hc : ∀ k, c k = (N k : ℚ) / n) : w457685 θ n N α := by
  unfold w457685
  rw [hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k]
  push_cast
  rfl

private def w052014 {𝒞 : Cone} {d₀ d' : ℕ} (n : ℤ)
    (N : Fin d' ⊕ Fin d' ⊕ Fin d₀ → ℤ) : w121505 𝒞 d₀ d' → ℤ
  | Sum.inr (Sum.inl (Sum.inl _)) => n
  | Sum.inr (Sum.inl (Sum.inr i)) => N i
  | _ => 0

private lemma w059954 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] : finrank ℚ L ≤ finrank ℚ L' :=
  LinearMap.finrank_le_finrank_of_injective (f := (algebraMap L L').toRatAlgHom.toLinearMap)
    (algebraMap L L').injective

private lemma w417345 {F : Type} [Field F] [NumberField F] {d : ℕ} {C₀ J : ℝ}
    (w513829 : 0 ≤ J) (hF : finrank ℚ F ≤ d) (x : F)
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ C₀ * (J + 1)) :
    logHeight ![(1 : F), x] ≤ d * max C₀ 0 * (J + 1) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hpos] at hx
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (0 : ℝ) ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  have hd : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hF
  calc logHeight ![(1 : F), x] ≤ C₀ * (J + 1) * finrank ℚ F := hx
    _ ≤ max C₀ 0 * (J + 1) * finrank ℚ F := mul_le_mul_of_nonneg_right h1 hpos.le
    _ ≤ max C₀ 0 * (J + 1) * d := mul_le_mul_of_nonneg_left hd h2
    _ = d * max C₀ 0 * (J + 1) := by ring

private lemma w293110 {d : ℕ} {C₀ C₁ J : ℝ} (w513829 : 0 ≤ J)
    (hC₁ : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
      ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
        (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
          C₁ * (logHeight ![(1 : L), θ] + 1)) ∧
        ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, logHeight ![(1 : ℚ), c k] ≤
            C₁ * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1))
    {F : Type} [Field F] [NumberField F] (hF : finrank ℚ F ≤ d) (θ α : F)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (w196146 : logHeight ![(1 : F), θ] / finrank ℚ F ≤ C₀ * (J + 1))
    (w066438 : logHeight ![(1 : F), α] / finrank ℚ F ≤ C₀ * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₁ 0 * (2 * d * max C₀ 0 + 1) * (J + 1) := by
  obtain ⟨c, hc, hk⟩ := (hC₁ F hF θ hθ).2 α
  refine ⟨c, hc, fun k => (hk k).trans ?_⟩
  have e1 := w417345 w513829 hF θ w196146
  have e2 := w417345 w513829 hF α w066438
  have n1 := logHeight_nonneg ![(1 : F), θ]
  have w570428 := logHeight_nonneg ![(1 : F), α]
  have hM : (0 : ℝ) ≤ d * max C₀ 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hX : logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 ≤
      (2 * d * max C₀ 0 + 1) * (J + 1) := by nlinarith
  calc C₁ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1)
      ≤ max C₁ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max C₁ 0 * ((2 * d * max C₀ 0 + 1) * (J + 1)) :=
        mul_le_mul_of_nonneg_left hX (le_max_right _ _)
    _ = max C₁ 0 * (2 * d * max C₀ 0 + 1) * (J + 1) := by ring

private lemma w995350 {x J : ℝ} {C₀ N : ℕ} (w513829 : 0 ≤ J) (hC : C₀ ≤ N)
    (hx : x ≤ C₀ * (J + 1)) : x ≤ N * (J + 1) :=
  hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by linarith))

private lemma w855049 {F₁ : ℕ → ℕ} (hF₁ : Computable F₁) :
    Computable fun N : ℕ => (3 * N + 1) * (F₁ N * (2 * N * N + 1)) := by
  have h3 : Computable fun N : ℕ => 3 * N + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
      (Primrec.const 1)).to_comp
  have h2 : Computable fun N : ℕ => 2 * N * N + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      Primrec.id) Primrec.id) (Primrec.const 1)).to_comp
  exact Primrec.nat_mul.to_comp.comp h3 (Primrec.nat_mul.to_comp.comp hF₁ h2)

theorem w549955 : w051993 := by
  rintro ⟨F₁, w950894, hF₁⟩
  refine ⟨fun N => (3 * N + 1) * (F₁ N * (2 * N * N + 1)), w855049 w950894, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α _ _ w490760 _ w170541 L L' _ _ _ _ _ t y D w557457 w926297 hD w868476 h1 h2 h3 h4
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have w834145 : finrank ℚ L' ≤ N := w926297.1.trans w490760
  have w718289 : finrank ℚ L ≤ N := (w059954 L L').trans w834145
  have w860464 := w995350 w513829 w170541 h1
  have h2' := w995350 w513829 w170541 h2
  have w977972 := w995350 w513829 w170541 h3
  have w110434 := w995350 w513829 w170541 h4
  have hC₁ := hF₁ N N le_rfl
  set B := max (F₁ N : ℝ) 0 * (2 * N * max (N : ℝ) 0 + 1) * (w256841 t + 1) with w575850
  have hB : 0 ≤ B := by
    have : (0 : ℝ) ≤ N * max (N : ℝ) 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
  obtain ⟨c₁, hc₁, hk₁⟩ := w293110 w513829 hC₁ w834145 D.w554041 w557457.w554041 hD.1 w860464 h2'
  obtain ⟨c₂, hc₂, hk₂⟩ := w293110 w513829 hC₁ w834145 w557457.w554041 D.w554041 w868476.1 h2' w860464
  obtain ⟨c₃, hc₃, hk₃⟩ := w293110 w513829 hC₁ w718289 D.w456816 (w557457.s / D.s) hD.2.1 w977972 w110434
  obtain ⟨n, M, hn, hcM, w080108, w840199⟩ :=
    w387302 (Sum.elim c₁ (Sum.elim c₂ c₃)) B
      (by rintro (k | k | k); exacts [hk₁ k, hk₂ k, hk₃ k])
  have hcard :
      (Fintype.card (Fin (finrank ℚ L') ⊕ Fin (finrank ℚ L') ⊕ Fin (finrank ℚ L)) : ℝ) + 1 ≤
        3 * N + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have a1 : (finrank ℚ L' : ℝ) ≤ N := by exact_mod_cast w834145
    have a2 : (finrank ℚ L : ℝ) ≤ N := by exact_mod_cast w718289
    linarith
  refine ⟨w052014 n M, ⟨hn, ?_, ?_, ?_⟩, ?_⟩
  · exact w393994 hc₁ fun k => hcM (Sum.inl k)
  · exact w393994 hc₂ fun k => hcM (Sum.inr (Sum.inl k))
  · exact w393994 hc₃ fun k => hcM (Sum.inr (Sum.inr k))
  · have hfin : (3 * N + 1 : ℝ) * B =
        (((3 * N + 1) * (F₁ N * (2 * N * N + 1)) : ℕ) : ℝ) * (w256841 t + 1) := by
      rw [w575850, max_eq_left (Nat.cast_nonneg _), max_eq_left (Nat.cast_nonneg _)]
      push_cast
      ring
    rintro (u | i)
    · calc w439130.v023688 n ≤ _ := w080108
        _ ≤ (3 * N + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB
        _ = _ := hfin
    · calc w439130.v023688 (M i) ≤ _ := w840199 i
        _ ≤ (3 * N + 1) * B := mul_le_mul_of_nonneg_right hcard hB
        _ = _ := hfin

end w439130.w611278
