import P.M34108
import P.M89165
import P.M69347
import P.M31345

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain
open w357961.w080701 (w702044)

namespace w072243

theorem w740957 (r : ℕ) : Fintype.card (v943885 r) ≤ Fintype.card (w667447 r) := by
  simp only [w667447, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem w405602 (r : ℕ) (hr : 1 ≤ r) : 8 * (r + 1) ^ 3 ≤ v440608 r * w807820 r + 1 := by
  simp only [v440608, w807820]
  have h : 1 ≤ 10 ^ 5 * r := by omega
  calc 8 * (r + 1) ^ 3 = 1 * (8 * (r + 1) ^ 3) := by ring
    _ ≤ 10 ^ 5 * r * (8 * (r + 1) ^ 3) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_succ _

theorem w831523 (r : ℕ) (hr : 1 ≤ r) : Fintype.card (w667447 r) ≤ w696125 r := by
  have hq := w405602 r hr
  have w911673 : (v440608 r * w807820 r + 1) ^ 2 ≤ w696125 r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (8 * (r + 1) ^ 3) ^ 2 ≤ (v440608 r * w807820 r + 1) ^ 2 := Nat.pow_le_pow_left hq 2
  have hc : Fintype.card (w667447 r) ≤ (8 * (r + 1) ^ 3) ^ 2 := by
    simp only [w667447, v943885, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring_nf
    nlinarith [Nat.zero_le (r ^ 6), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 3), Nat.zero_le r]
  omega

theorem w489969 (r : ℕ) (hr : 1 ≤ r) : 3 ≤ w696125 r := by
  have hq := w405602 r hr
  have h1 : (v440608 r * w807820 r + 1) ^ 1 ≤ w696125 r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at h1
  omega

theorem w325835 {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : v696127 x θ a b) :
    w370835 (a * b * (a + b)) ≤ 3 * θ := by
  have h1 := (w042895.w732037 F (a * b * (a + b)) 1).2
  have h2 := (w042895.w732037 F (a * b) (a + b)).1
  have h3 := (w042895.w732037 F a b).1
  obtain ⟨ha, hb', hab, -⟩ := hb.le
  linarith

theorem v734543 {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : v696127 x θ a b) :
    0 ≤ θ :=
  le_trans (Real.log_nonneg (le_max_left _ _)) hb.le.1


theorem w345193 (t : ℕ) : ((w484530 t : ℕ) : ℝ) = 30 * ((t : ℝ) + 1) := by
  simp [w484530]

theorem w066411 (t : ℕ) (h N L l X c : ℝ) (hN : 0 ≤ N) (hL : 0 ≤ L) (hl : 1 ≤ l) (hX : l ^ 2 ≤ X) (hc : 0 ≤ c)
    (hlt : (2 + 1 / ((t : ℝ) + 1)) * N + (2 + 1 / ((t : ℝ) + 1)) * L + (c + 40 * ((w484530 t : ℕ) : ℝ) ^ 2) * X < h) :
    h + 320 * (l ^ 2 + L) ≤ 500 * h ∧ 40 * ((w484530 t : ℕ) : ℝ) ^ 2 ≤ h ∧
    N + (1 + 2 / ((w484530 t : ℕ) : ℝ)) * L ≤ (1 / 2 - 4 / ((w484530 t : ℕ) : ℝ)) * h ∧ c * X ≤ h := by
  rw [w345193] at hlt ⊢
  set s : ℝ := 1 / ((t : ℝ) + 1) with hs
  have w038255 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact w038255
  have e2 : 2 / (30 * ((t : ℝ) + 1)) = s / 15 := by rw [hs]; field_simp; ring
  have w033666 : 4 / (30 * ((t : ℝ) + 1)) = 2 * s / 15 := by rw [hs]; field_simp; ring
  rw [e2, w033666]
  have hm : (36000 : ℝ) ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 := by nlinarith
  have w667311 : (1 : ℝ) ≤ l ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ X := le_trans w667311 hX
  have w562137 : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have w290392 : 36000 * l ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hm1 : 40 * (30 * ((t : ℝ) + 1)) ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have w679712 : 0 ≤ (2 + s) * N := mul_nonneg (by linarith) hN
  have w068228 : 0 ≤ (2 + s) * L := mul_nonneg (by linarith) hL
  have hsum : (c + 40 * (30 * ((t : ℝ) + 1)) ^ 2) * X = c * X + 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by ring
  rw [hsum] at hlt
  refine ⟨by nlinarith, by linarith, ?_, by linarith⟩
  have hH : 0 ≤ h - (2 + s) * N - (2 + s) * L := by linarith
  have ha : 0 ≤ 1 / 2 - 2 * s / 15 := by linarith
  have w456038 := mul_nonneg ha hH
  have w475049 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 7 - 4 * s)) hN
  have w303567 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 5 - 4 * s)) hL
  nlinarith

theorem w322082 (p : ℕ) [Fact p.Prime] {r : ℕ} (f : v943885 r) :
    symbol p 2 f.v206528 = ![symbol p 2 (X (.inl 0) : MvPolynomial (w667447 r) ℤ), symbol p 2 (X (.inl 1)),
      symbol p 2 (X (.inl 0) : MvPolynomial (w667447 r) ℤ) + symbol p 2 (X (.inl 1))] f.v761929 ∧
    symbol p 2 f.snd = ![symbol p 2 (X (.inl 1) : MvPolynomial (w667447 r) ℤ), symbol p 2 (X (.inl 0)),
      symbol p 2 (X (.inl 0))] f.v761929 := by
  simp only [v943885.v206528, v943885.snd]
  generalize f.v761929 = j
  fin_cases j <;> simp [symbol]

theorem w682133 (w640775 : w098176) {p : ℕ} [Fact p.Prime] {ι : Type} (B A : MvPolynomial (Fin 2) (w702044 p))
    (z : ι → v608917 p) (i j : ι) :
    ev (w702044 p) (fun _ : ι => 2) z (v449027 B A (symbol p 2 (X i : MvPolynomial ι ℤ)) (symbol p 2 (X j))) =
      v449027 B A (z i) (z j) := by
  have w573381 := (w640775 p 2 0 ι Empty (fun e => e.elim) z (by norm_num)).2.1
  have c0 : ∀ l, ev (w702044 p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0) = (z l).coeff 0 :=
    fun l => by simpa using w573381 (X l) 0 (by norm_num)
  have c1 : ∀ l, ev (w702044 p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1) = (z l).coeff 1 :=
    fun l => by simpa using w573381 (X l) 1 (by norm_num)
  have hae : ∀ (Q : MvPolynomial (Fin 2) (w702044 p)) (x y : w090445 p 2 ι),
      ev (w702044 p) (fun _ : ι => 2) z (aeval ![x, y] Q) =
        aeval ![ev (w702044 p) (fun _ : ι => 2) z x, ev (w702044 p) (fun _ : ι => 2) z y] Q := by
    intro Q x y
    have hf : (fun k => ev (w702044 p) (fun _ : ι => 2) z (![x, y] k)) =
        ![ev (w702044 p) (fun _ : ι => 2) z x, ev (w702044 p) (fun _ : ι => 2) z y] := by
      funext k
      fin_cases k <;> rfl
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
  simp only [v449027, w616948, map_add, map_mul, map_sub, map_pow, hae, c0, c1]

end w072243

open w072243 in
theorem w560253 : w072243 := by
  intro w640775 hbase hcov w632393 E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hr : 10 ≤ w484530 t := by simp only [w484530]; omega
  have w053404 : 3 ≤ w696125 (w484530 t) := w489969 _ (by omega)
  obtain ⟨a, b, hb⟩ := hbase F x hx0 hx1
  have hN := w293640 x
  have hL := w904142 F
  have hd : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (1 + Real.log (finrank ℚ F)) ^ E := pow_le_pow_right₀ hd hE
  have hcast : ((w185777 C t : ℕ) : ℝ) =
      (C (w696125 (w484530 t)) (w696125 (w484530 t)) : ℝ) + 40 * ((w484530 t : ℕ) : ℝ) ^ 2 := by
    simp [w185777]
  rw [hcast] at hlt
  obtain ⟨h1, h2, h3, h4⟩ := w066411 t (w351061.ht x) (w351061.w647290 x) (w836812 F) _ _ _ hN hL hd hX
    (Nat.cast_nonneg _) hlt
  have w947021 : w399445 2 F = 320 * ((1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F) := by
    simp only [w399445]; norm_num
  have w375789 : 0 ≤ w399445 2 F := by rw [w947021]; positivity
  obtain ⟨c, w703197, hcz, hadm⟩ := hcov F x _ a b (w484530 t) hr hb (by rw [w947021]; linarith) h2 h3
  have w965683 := v734543 hb
  obtain ⟨p, hp, σ, u, hu, w573236, w344882, w000881⟩ := hC _ w053404 F (w667447 (w484530 t)) (v943885 (w484530 t)) (v943885 (w484530 t))
    (Fin 6 → Fin (v440608 (w484530 t) * w807820 (w484530 t) + 1)) _ c (a * b * (a + b))
    (w831523 _ (by omega)) (le_trans (w740957 _) (w831523 _ (by omega)))
    (le_trans (w740957 _) (w831523 _ (by omega)))
    (by simp [Fintype.card_fun, w696125]) le_rfl hb.eq.2
    (by
      rw [w703197]
      have hK : (3 : ℝ) ≤ w696125 (w484530 t) := by exact_mod_cast w053404
      nlinarith [w325835 hb])
    (by rw [w703197]; linarith)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨B, A, w117673, hframe, hnz⟩ := w632393 p hp2
  have hz : ∀ i : Fin 2, u ^ c.w (.inl i) * σ (c.z (.inl i)) = u * σ (![a, b] i) := fun i => by
    rw [(hcz i).1, (hcz i).2, pow_one]
  have hunit : IsUnit (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) * (u ^ c.w (.inl 1) * σ (c.z (.inl 1))) *
      (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) + u ^ c.w (.inl 1) * σ (c.z (.inl 1)))) := by
    rw [hz 0, hz 1]
    have e : u * σ (![a, b] 0) * (u * σ (![a, b] 1)) * (u * σ (![a, b] 0) + u * σ (![a, b] 1)) =
        u ^ 3 * σ (a * b * (a + b)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_add]; ring
    rw [e]
    exact (hu.pow 3).mul w573236
  obtain ⟨i, hi⟩ := hnz _ _ hunit
  have hP : ∀ f : v943885 (w484530 t), v449027 (B i f.v761929) (A i f.v761929) (symbol p 2 f.v206528) (symbol p 2 f.snd) =
      v449027 (B i 0) (A i 0) (symbol p 2 (X (.inl 0) : MvPolynomial (w667447 (w484530 t)) ℤ))
        (symbol p 2 (X (.inl 1))) := fun f => by
    obtain ⟨e1, e2⟩ := w322082 p f
    rw [e1, e2]
    exact hframe _ _ _ i f.v761929
  have w579418 := w000881 _ (hadm p w344882 (B i) (A i) _ (fun v => w117673 i v) hP)
  rw [map_pow, w682133 w640775] at w579418
  exact hi (pow_eq_zero_iff (by simp [v440608]; omega) |>.mp w579418)

end w439130.Flat.v033979
