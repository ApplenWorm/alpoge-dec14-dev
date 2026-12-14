module

public import P.M48366
public import P.M08298
import P.M88703
import P.M38123
import P.M07097
import P.M65294
import P.M84051
import P.M02445
import P.M10674
import P.M88122
import P.M07387
import P.M71103
import P.M26432
import P.M78171
import P.M89781
import P.M74183
import P.M68071
import P.M99878
import P.M59505
import P.M65340

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}
variable {w342320 Γ w809348 : Type} [Fintype w342320] [Fintype Γ] [Fintype w809348] {k : ℕ} {ν : Fin k → ℤ}

private theorem w894996 (u x F : w.A.M.F) :
    dist u (x ⊞₂ F) ^ 2 ≤ dist u x ^ 2 + w225675 F ^ 2 + 2 * w530770 x F - 2 * w530770 u F := by
  have h1 := v758105 u (x ⊞₂ F)
  have h2 := v758105 u x
  have h3 := w909958 x F
  have h4 := w828581 u x F
  nlinarith

private theorem w729761 {Δ : Type} {Z : w131897 → Δ} {y : w.A.M.F} (h : v050344 Z y) (R : ℕ) (t : ℝ≥0) :
    v050344 Z (w904492.w381057 R (t • y)) := by
  intro g hg
  rw [w058570.v050755, w058570.v481252, w194274.w445771, ← w058570.v481252,
    ← w058570.v050755, smul_comm g t y, h g hg]

private theorem w814101 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : w904492.w327685 L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
      (fun _ => L) R (fun _ => hL)).v565840.v892529 p = (k : ℝ≥0) • L := by
  set D := w348812 (A := w.A) (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.v296260 = 1 := w280452 w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with w902749
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = w904492.w004295 (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, w348812, w004295, w904492.w004295, N, ]
  have w254702 : w225675 (D.v565840.v892529 p) ≤ k * w225675 L := by
    have h1 := (w075803.w621401 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [w075803.w942439 hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, w530770 (D.z v) L ≤ w530770 (D.v565840.v892529 p) L := w904492.v585129 D p hp L
  have hsum : ∑ v, w530770 (D.z v) L = k * w225675 L ^ 2 := by
    have hz : ∀ v, w530770 (D.z v) L = w225675 L ^ 2 := fun _ => w206583 L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := v758105 (D.v565840.v892529 p) ((k : ℝ≥0) • L)
  rw [w889675, w659468] at hd
  have hF0 := w603083 (D.v565840.v892529 p)
  have w262360 := w603083 L
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : w225675 (D.v565840.v892529 p) ^ 2 ≤ (k * w225675 L) ^ 2 := pow_le_pow_left₀ hF0 w254702 2
  have hle : dist (D.v565840.v892529 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.v565840.v892529 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.v565840.v892529 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem w133277 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : w032032 u (R / t)) : (t • u).v311397 (R : ℝ≥0) = t • u := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324, w560912.w927538 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ w846707, neg_mul, div_mul_cancel₀ _ w846707.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) w846707

private theorem w632172 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u x ≤ o) :
    dist (w904492.w381057 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have w316332 : dist ((t • x).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • x)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • x).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).v311397 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [w133277 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)), dist_comm (t • u) (t • x)]


private theorem w592777 (x : w.A.M.F) (t : ℝ≥0) :
    ∃ R' : ℕ, dist (w904492.w381057 R' (t • x)) (t • x) ≤ 2 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  obtain ⟨n, hn⟩ := ((w560912.w829514 (t • x)).eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, ?_⟩
  have w316332 : dist ((t • x).v311397 (n : ℝ≥0)) (w904492.w381057 n (t • x)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • x).v311397 (n : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h3 := dist_triangle (w904492.w381057 n (t • x)) ((t • x).v311397 (n : ℝ≥0)) (t • x)
  linarith [dist_comm (w904492.w381057 n (t • x)) ((t • x).v311397 (n : ℝ≥0)),
    dist_comm ((t • x).v311397 (n : ℝ≥0)) (t • x)]

private theorem w785592 {D d w824006 e₀ e₁ o t : ℝ} (hD : 0 ≤ D) (w484146 : 0 ≤ w824006) (he₀ : 0 ≤ e₀) (ho : 0 ≤ o)
    (ht : 0 < t) (w579870 : 0 ≤ d) (hd : d ≤ w824006 + (e₀ + 4 * o + 16 / t))
    (hsq : D ^ 2 ≤ d ^ 2 + w824006 ^ 2 + 2 * e₁ - 2 * w824006 ^ 2) :
    D ≤ 100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (w824006 + 1)) + o + 1 / t) := by
  set b := e₀ + o + 1 / t with hb
  set a := e₀ + 4 * o + 16 / t with ha
  have w038255 : 0 < 1 / t := by positivity
  have w055743 : 0 < b := by rw [hb]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hab : a ≤ 16 * b := by
    rw [ha, hb]
    have : 16 / t = 16 * (1 / t) := by ring
    linarith
  set S1 := √e₁ with hS1
  set w649985 := √(b * (w824006 + 1)) with hS2
  have w639091 : 0 ≤ S1 := Real.sqrt_nonneg _
  have w264161 : 0 ≤ w649985 := Real.sqrt_nonneg _
  have he1 : e₁ ≤ S1 ^ 2 := by
    rcases le_or_gt 0 e₁ with h | h
    · rw [hS1, Real.sq_sqrt h]
    · nlinarith [sq_nonneg S1]
  have w608064 : w649985 ^ 2 = b * (w824006 + 1) := by
    rw [hS2, Real.sq_sqrt]
    positivity
  have w502324 : d ^ 2 ≤ (w824006 + a) ^ 2 := pow_le_pow_left₀ w579870 hd 2
  have w750152 : D ^ 2 ≤ (100 * (b + S1 + w649985)) ^ 2 := by
    have h1 : D ^ 2 ≤ 2 * a * w824006 + a ^ 2 + 2 * S1 ^ 2 := by nlinarith
    have h2 : 2 * a * w824006 ≤ 32 * (b * w824006) := by nlinarith
    have h3 : a ^ 2 ≤ 256 * b ^ 2 := by nlinarith
    have h4 : b * w824006 ≤ w649985 ^ 2 := by rw [w608064]; nlinarith
    nlinarith [mul_nonneg w055743.le w639091, mul_nonneg w055743.le w264161, mul_nonneg w639091 w264161]
  have w221876 : 0 ≤ 100 * (b + S1 + w649985) := by positivity
  have w348618 : D ≤ 100 * (b + S1 + w649985) := by
    by_contra h
    have h' : 100 * (b + S1 + w649985) < D := lt_of_not_ge h
    nlinarith
  have w214820 : 100 * (e₀ + S1 + w649985 + o + 1 / t) = 100 * (b + S1 + w649985) := by rw [hb]; ring
  rw [w214820]
  exact w348618

theorem w928772 (hk : 0 < k) (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (ξ : Fin k → w889322 w w342320) (w988070 : Fin k → w889322 w Γ) (j : w809348 × Γ → w342320)
    (hj : v527728 j) {e₀ e₁ o : ℝ} (he₀ : 0 ≤ e₀) (ho : 0 ≤ o) (hξ : ∀ v, w790130 (ξ v) (R / t) o)
    (w218222 : ∀ v, w790130 (w988070 v) (R / t) o) {B : w131897 → w809348} {X : w131897 → Γ} (hBX : w369767 fun o => (B o, X o))
    (h₀ : ∀ v, dist ((ξ v).Y (fun o => j (B o, X o)) ⊞₂ w851296 w.A.tow058570 B)
      ((w988070 v).Y X ⊞₂ w851296 w.A.tow058570 B) ≤ e₀)
    (h₁ : w530770 ((w482450 hν pt t R ξ).Y fun o => j (B o, X o)) (w851296 w.A.tow058570 B) ≤ e₁) :
    dist ((w482450 hν pt t R ξ).Y (fun o => j (B o, X o)) ⊞₂ w851296 w.A.tow058570 B)
      ((w482450 hν pt t R w988070).Y X ⊞₂ w851296 w.A.tow058570 B) ≤
      100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (w225675 (w851296 w.A.tow058570 B) + 1)) + o + 1 / t) := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hB, hX, w418712⟩ := w250976.1 hBX
  have w512847 : w369767 fun o => j (B o, X o) := w723595 hj _ hBX
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := w167635.1
    rw [e1, e2] at hg
    norm_num at hg
  set F := w851296 w.A.tow058570 B with w517647
  set Z : w131897 → w342320 := fun o => j (B o, X o) with w508491
  obtain ⟨R', hR'⟩ := w592777 F t
  set w441269 := w904492.w381057 R' (t • F) with w513735
  set w763331 : Fin k → w.A.M.F := fun v => w904492.w381057 R (t • (w988070 v).Y X) with w525469
  have hL : ∀ v, dist (w904492.w381057 R (t • (ξ v).Y Z)) (t • (ξ v).Y Z) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hξ v Z w512847
    exact w632172 ht hu hud
  have w262360 : ∀ v, dist (w763331 v) (t • (w988070 v).Y X) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := w218222 v X hX
    exact w632172 ht hu hud
  have w833458 : ∀ v, dist (w904492.w381057 R (t • (ξ v).Y Z)) (w441269 ⊞₂ w763331 v) ≤
      t * (w225675 F + e₀) + 4 * (t * o) + 4 := by
    intro v
    have a1 : dist ((ξ v).Y Z) (F ⊞₂ (w988070 v).Y X) ≤ w225675 F + e₀ := by
      have h := dist_triangle ((ξ v).Y Z) ((ξ v).Y Z ⊞₂ F) (F ⊞₂ (w988070 v).Y X)
      rw [w809199, w661912 F] at h
      rw [w661912 F]
      linarith [h₀ v]
    have a2 : dist (t • (ξ v).Y Z) (t • F ⊞₂ t • (w988070 v).Y X) ≤ t * (w225675 F + e₀) := by
      rw [← w658576, w903466.v039638]
      exact mul_le_mul_of_nonneg_left a1 t.2
    have a3 : dist (t • F ⊞₂ t • (w988070 v).Y X) (w441269 ⊞₂ w763331 v) ≤ 2 + (2 * (t * o) + 1) := by
      refine (w933315 _ _ _ _).trans ?_
      rw [dist_comm (t • F), dist_comm (t • (w988070 v).Y X)]
      exact add_le_add hR' (w262360 v)
    have h4 := dist_triangle4 (w904492.w381057 R (t • (ξ v).Y Z)) (t • (ξ v).Y Z)
      (t • F ⊞₂ t • (w988070 v).Y X) (w441269 ⊞₂ w763331 v)
    linarith [hL v]

  have hsL : ∀ v, w904492.w327685 (w441269 ⊞₂ w763331 v) (R' + R) := fun v =>
    w224411.w585592 (w904492.w179018 R' _) (w904492.w179018 R _)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with w072005
  set f := (w143472 hν t R ξ Z).v565840.v892529 q with w388461
  set w085608 := (w143472 hν t R w988070 X).v565840.v892529 q with w595623
  have w819012 := w904492.w477901 (w143472 hν t R ξ Z)
    (w480057 hν (fun v => w441269 ⊞₂ w763331 v) (R' + R) hsL) rfl q w190203
  have w081924 := w259364 hν w167635 (A := B) (X := X) hBX (y := fun _ => w441269) (y' := w763331)
    (R := R') (R' := R) (fun _ => w904492.w179018 R' _) (fun v => w904492.w179018 R _) hsL
    (fun _ => w729761 (w866599 hB.1) R' t) (fun v => w729761 ((w988070 v).fix X hX) R t)
  have hconst : (w480057 hν (fun _ => w441269) R' (fun _ => w904492.w179018 R' _)).v565840.v892529 q =
      (k : ℝ≥0) • w441269 := w814101 hν w441269 R' (w904492.w179018 R' _) w190203
  rw [hconst] at w081924
  have hsum : ∑ v, dist (w904492.w381057 R (t • (ξ v).Y Z)) (w441269 ⊞₂ w763331 v) ≤
      k * (t * (w225675 F + e₀) + 4 * (t * o) + 4) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => w833458 v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have w280207 : dist f ((w480057 hν (fun v => w441269 ⊞₂ w763331 v) (R' + R) hsL).v565840.v892529 q) ≤
      k * (t * (w225675 F + e₀) + 4 * (t * o) + 4) := le_trans w819012 hsum
  have w423081 : dist f ((k : ℝ≥0) • w441269 ⊞₂ w085608) ≤ k * (t * (w225675 F + e₀) + 4 * (t * o) + 4) + 10 * k := by
    have h := dist_triangle f ((w480057 hν (fun v => w441269 ⊞₂ w763331 v) (R' + R) hsL).v565840.v892529 q)
      ((k : ℝ≥0) • w441269 ⊞₂ w085608)
    have h' : dist ((w480057 hν (fun v => w441269 ⊞₂ w763331 v) (R' + R) hsL).v565840.v892529 q) ((k : ℝ≥0) • w441269 ⊞₂ w085608) ≤ 10 * k :=
      w081924
    linarith

  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with w039754
  set c := (w482450 hν pt t R ξ).Y Z with w839225
  set c0 := (w482450 hν pt t R w988070).Y X with w312233
  have hc : c = s • f.w219048 := rfl
  have hc0 : c0 = s • w085608.w219048 := rfl
  have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have hsk : s * (k : ℝ≥0) = t⁻¹ := by
    rw [w039754, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hM : s • ((k : ℝ≥0) • w441269 ⊞₂ w085608) = t⁻¹ • w441269 ⊞₂ s • w085608 := by
    rw [w658576, smul_smul, hsk]
  have h5 : dist c (t⁻¹ • w441269 ⊞₂ s • w085608).w219048 ≤ s * dist f ((k : ℝ≥0) • w441269 ⊞₂ w085608) := by
    rw [hc, ← w560912.w500733, ← hM]
    refine (w560912.w473092 hm _ _).trans ?_
    rw [w903466.v039638]
  have w697155 : c0 = (s • w085608).v933416 (-(s • w085608).v463997) := by
    rw [hc0, ← w560912.w500733]
    rfl
  have w829029 : (t⁻¹ • w441269 ⊞₂ s • w085608).w219048 = (t⁻¹ • w441269 ⊞₂ c0).w219048 := by
    rw [w697155, w661912 (t⁻¹ • w441269) ((s • w085608).v933416 _), w560912.w861523, w560912.w859308 hm,
      w661912 (t⁻¹ • w441269) (s • w085608)]
  have w156383 : (c0 ⊞₂ F).v463997 = 0 := by
    rw [w560912.w115079, (w482450 hν pt t R w988070).mean X hX, w517647, w101841.w250815 _ hB.1]
    ring
  have hT : (c0 ⊞₂ F).w219048 = c0 ⊞₂ F := by
    have h := w080701.v645675.w979750 hm (c0 ⊞₂ F)
    rw [w156383, abs_zero] at h
    exact dist_eq_zero.1 h
  have w653367 : dist (t⁻¹ • w441269) F ≤ 2 / t := by
    have hF' : F = t⁻¹ • (t • F) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hF', w903466.v039638]
    calc ((t⁻¹ : ℝ≥0) : ℝ) * dist w441269 (t • F) ≤ ((t⁻¹ : ℝ≥0) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = 2 / t := by push_cast; ring
  have w911673 : dist (t⁻¹ • w441269 ⊞₂ s • w085608).w219048 (c0 ⊞₂ F) ≤ 2 / t := by
    rw [w829029, ← hT, w661912 c0 F]
    refine (w560912.w473092 hm _ _).trans ?_
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact w653367
  have w251034 : dist c (c0 ⊞₂ F) ≤ w225675 F + (e₀ + 4 * o + 16 / t) := by
    have h7 : (s : ℝ) * dist f ((k : ℝ≥0) • w441269 ⊞₂ w085608) ≤ w225675 F + e₀ + 4 * o + 14 / t := by
      calc (s : ℝ) * dist f ((k : ℝ≥0) • w441269 ⊞₂ w085608)
          ≤ (s : ℝ) * (k * (t * (w225675 F + e₀) + 4 * (t * o) + 4) + 10 * k) :=
            mul_le_mul_of_nonneg_left w423081 s.2
        _ = w225675 F + e₀ + 4 * o + 14 / t := by
            rw [w039754]
            push_cast
            field_simp
            ring
    have w306891 : (16 : ℝ) / t = 14 / t + 2 / t := by ring
    linarith [dist_triangle c (t⁻¹ • w441269 ⊞₂ s • w085608).w219048 (c0 ⊞₂ F)]
  have w772130 : w530770 c0 F = 0 := (w075432 w418712.symm ((w482450 hν pt t R w988070).fix X hX)).2
  have w451263 : w225675 F ^ 2 ≤ w530770 (c0 ⊞₂ F) F := by
    have h := w828581 F c0 F
    rw [w044525 F c0, w772130, w206583, w044525 F (c0 ⊞₂ F)] at h
    linarith
  have hcone := w894996 (c0 ⊞₂ F) c F
  rw [dist_comm]
  exact w785592 (D := dist (c0 ⊞₂ F) (c ⊞₂ F)) (d := dist (c0 ⊞₂ F) c) dist_nonneg (w603083 F)
    he₀ ho w846707 dist_nonneg (by rw [dist_comm]; exact w251034) (by linarith)

end w920300.w648824
