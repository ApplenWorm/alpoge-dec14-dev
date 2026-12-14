module
public import P.M60676
public import P.M32859
public import P.M42384
public import P.M88703
public import P.M75497
import P.M07097
import P.M65294
import P.M88122
import P.M71103
import P.M65838
import P.M99878
import P.M10674
import P.M89781
import P.M62551
import P.M94378
import P.M73837
import P.M30268
import P.M16567
import P.M34102
import P.M59505
import P.M52114

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w616456

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.w703644

theorem w000120 {w : w883580.w178017} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : w131897 → Γ} {Z : w131897 → Δ} (w182151 : w369767 (v908891 B Z))
    (D D₁ : w904492.v999155 w.A.M K) (w105040 : ∀ u, D.g u = w320320 (ν u)) (w211838 : ∀ u, D₁.g u = w320320 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, v050344 Z (P u)) (hQ : ∀ u, v050344 B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (w230147 : v050344 Z c) (hc0 : c.v463997 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ w851296 w.A.tow058570 B) (c ⊞₂ w851296 w.A.tow058570 B) ≤ ε) :
    w530770 (D₁.v565840.v892529 ((s : ℚ), 1)) x ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) c +
      w225675 x * ((∑ u, δ₁ u + 14 * K)) + w225675 c * (K * (δ₀ + 2)) +
      (w225675 (D₁.v565840.v892529 ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * K))) * ε := by
  classical
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  have hB : w369767 B := w369767.comp w182151 (v477383.w668252 (Γ := Γ) (Φ := Δ))
  have hind : Indep B Z := w369767.v255836 w182151
  choose w575353 hr0 using fun u => w407366.w878390 w (P u)
  choose r1 hr1 using fun u => w407366.w878390 w (Q u)
  set R₀ : ℕ := Finset.univ.sup w575353 with hR₀
  set R₁ : ℕ := Finset.univ.sup r1 with hR₁
  have ha : ∀ u, dist (P u) (w904492.w381057 R₀ (P u)) ≤ 2 := fun u =>
    hr0 u R₀ (Finset.le_sup (Finset.mem_univ u))
  have hb : ∀ u, dist (Q u) (w904492.w381057 R₁ (Q u)) ≤ 2 := fun u =>
    hr1 u R₁ (Finset.le_sup (Finset.mem_univ u))
  set a : Fin K → w.A.M.F := fun u => w904492.w381057 R₀ (P u) with w692773
  set b : Fin K → w.A.M.F := fun u => w904492.w381057 R₁ (Q u) with w860044
  have hia : ∀ u, w904492.w327685 (a u) R₀ := fun u => w904492.w179018 R₀ _
  have hib : ∀ u, w904492.w327685 (b u) R₁ := fun u => w904492.w179018 R₁ _
  have w784532 : ∀ u, w904492.w327685 (b u ⊞₂ a u) (R₁ + R₀) := fun u => w904492.w327685.box (hib u) (hia u)
  have w741467 : ∀ u, v050344 Z (a u) := fun u => w186259 (hP u) R₀
  have hfb : ∀ u, v050344 B (b u) := fun u => w186259 (hQ u) R₁
  have w167635 : v477383.w318935 ν (s, 1) := ⟨by simp, fun v => by simpa using sub_ne_zero.2 (hs v)⟩
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have w081924 : dist ((v477383.w480057 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532).v565840.v892529 ((s : ℚ), 1))
      ((v477383.w480057 hν b R₁ hib).v565840.v892529 ((s : ℚ), 1) ⊞₂ (v477383.w480057 hν a R₀ hia).v565840.v892529 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using v477383.w259364 hν w167635 w182151 hib hia w784532 hfb w741467
  set F₁ := D₁.v565840.v892529 ((s : ℚ), 1) with hF₁
  set F := D.v565840.v892529 ((s : ℚ), 1) with hF
  set F₂ := (v477383.w480057 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532).v565840.v892529 ((s : ℚ), 1) with hF₂
  set F' := (v477383.w480057 hν b R₁ hib).v565840.v892529 ((s : ℚ), 1) with hF'
  set F₀ := (v477383.w480057 hν a R₀ hia).v565840.v892529 ((s : ℚ), 1) with hF₀
  set y := w851296 w.A.tow058570 B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := w904492.w477901 D₁ (v477383.w480057 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532)
      (by rw [w109630]; funext u; exact w211838 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((v477383.w480057 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532).z u) ≤ δ₁ u + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ u + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := w903466.w933315 (P u) (Q u) (a u) (b u)
      rw [w903466.w661912 (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ u : Fin K, (δ₁ u + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = ∑ u, δ₁ u + 4 * K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have w036517 : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := w904492.w477901 (v477383.w480057 hν a R₀ hia) D
      (by rw [w109630]; funext u; exact (w105040 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((v477383.w480057 hν a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
      intro u
      show dist (a u) (D.z u) ≤ δ₀ + 2
      have e1 := dist_triangle (a u) (P u) (D.z u)
      have e2 := dist_comm (a u) (P u)
      have w694113 := dist_comm (P u) (D.z u)
      linarith [h0 u, ha u]
    calc dist F₀ F ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₀ + 2) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₀ + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set z₂ := F' ⊞₂ F₀ with hz₂
  have hz : dist F₁ z₂ ≤ (∑ u, δ₁ u + 14 * K) := by
    linarith [dist_triangle F₁ F₂ z₂]
  have w380541 : v050344 B F' := w854676 hν b R₁ hib hfb hp0
  have w782902 : v050344 Z F₀ := w854676 hν a R₀ hia w741467 hp0
  have hy0 : y.v463997 = 0 := by simpa using w920300.w889322.w187570 (w := w) 1 B hB
  have hfy : v050344 B y := by simpa using w920300.w889322.w750315 (w := w) 1 B hB
  have hN := w986775 (W := w.A.tow058570) hind (x := F'.w219048) (x' := y) (y := F₀.w219048) (y' := c)
    (w518011 (w560912.w432460 hm F')) (w518011 hy0)
    (w518011 (by rw [w560912.w115079, w560912.w432460 hm, hy0]; ring)) (w727859 w380541) hfy (w727859 w782902) w230147
  have w829029 : (F' ⊞₂ F₀).w219048 = F'.w219048 ⊞₂ F₀.w219048 := by
    show (F' ⊞₂ F₀).v933416 (-(F' ⊞₂ F₀).v463997) = F'.v933416 (-F'.v463997) ⊞₂ F₀.v933416 (-F₀.v463997)
    rw [w560912.w861523, w903466.w661912 F' (F₀.v933416 _), w560912.w861523, w903466.w661912 F₀ F',
      w560912.w028171, w560912.w115079]
    congr 1
    ring
  have w927315 : (y ⊞₂ c).v463997 = 0 := by rw [w560912.w115079, hy0, hc0]; ring
  have h4 : w530770 z₂ (c ⊞₂ y) = w530770 F₀ c + w530770 F' y := by
    have e1 : w530770 z₂ (c ⊞₂ y) = w530770 z₂.w219048 (y ⊞₂ c) := by
      rw [w903466.w661912 c y]
      show w530770 z₂ (y ⊞₂ c) = w530770 (z₂.v933416 (-z₂.v463997)) (y ⊞₂ c)
      rw [w560912.w129695, w927315]; ring
    have e2 : w530770 F'.w219048 y = w530770 F' y := by
      show w530770 (F'.v933416 (-F'.v463997)) y = w530770 F' y
      rw [w560912.w129695, hy0]; ring
    have w694113 : w530770 F₀.w219048 c = w530770 F₀ c := by
      show w530770 (F₀.v933416 (-F₀.v463997)) c = w530770 F₀ c
      rw [w560912.w129695, hc0]; ring
    rw [e1, hz₂, w829029, hN.2.1, e2, w694113]; ring
  have h5 : w530770 F' y + w530770 F₀ y ≤ w530770 z₂ y := by
    have e := w903466.w828581 y F' F₀
    rw [w903466.w044525 y F', w903466.w044525 y F₀, w903466.w044525 y] at e
    exact e
  have w911673 : w530770 F₀ y = 0 := (w075432 (W := w.A.tow058570) hind.symm w782902).2
  have h2 := w903466.w828581 z₂ x y
  have h3 : w530770 z₂ (x ⊞₂ y) ≤ w530770 z₂ (c ⊞₂ y) + w225675 z₂ * ε := by
    have e := w903466.w366186 z₂ (x ⊞₂ y) (c ⊞₂ y)
    have e' := mul_le_mul_of_nonneg_left hε (w603083 z₂)
    linarith [le_abs_self (w530770 z₂ (x ⊞₂ y) - w530770 z₂ (c ⊞₂ y))]
  have w860464 : w530770 F₁ x ≤ w530770 z₂ x + w225675 x * ((∑ u, δ₁ u + 14 * K)) := by
    have e := w903466.w366186 x F₁ z₂
    rw [w903466.w044525 x F₁, w903466.w044525 x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (w603083 x)
    linarith [le_abs_self (w530770 F₁ x - w530770 z₂ x)]
  have h7 : w530770 F₀ c ≤ w530770 F c + w225675 c * (K * (δ₀ + 2)) := by
    have e := w903466.w366186 c F₀ F
    rw [w903466.w044525 c F₀, w903466.w044525 c F] at e
    have e' := mul_le_mul_of_nonneg_left w036517 (w603083 c)
    linarith [le_abs_self (w530770 F₀ c - w530770 F c)]
  have w376869 : w225675 z₂ ≤ w225675 F₁ + ((∑ u, δ₁ u + 14 * K)) := by
    have e := v887503.w572884 z₂ F₁
    rw [dist_comm] at e
    linarith
  have w004267 := mul_le_mul_of_nonneg_right w376869 hε0
  linarith


theorem w358945 {k K a ε σ' T e₀ M Θ c w733626 w824006 S sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (w404379 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (w888522 : 0 ≤ M * Θ ^ 2) (w905498 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (w118499 : D ≤ 5) (w978878 : 0 ≤ w733626) (hnx : w733626 ≤ a + ε) (hS : S ≤ K + D * k * σ' * ε)
    (w484146 : w824006 ≤ S + 3 * k * σ' * T) :
    w733626 * (S + 14 * K) + a * (K * (e₀ + 2)) + (w824006 + (S + 14 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  have w532320 : 0 ≤ k := by linarith
  have w732630 : 0 ≤ σ' := by linarith
  have w404670 : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have w193860 : w733626 * (S + 14 * K) ≤ w733626 * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) w978878
  have w701209 : w733626 * (15 * K + D * (k * σ' * ε)) ≤ (a + ε) * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_right hnx (by positivity)
  have f1 : D * (k * σ' * ε) * a ≤ 5 * (k * σ' * ε) * T :=
    mul_le_mul (mul_le_mul_of_nonneg_right w118499 hP) w404379 ha0 (by positivity)
  have f2 : D * (k * σ' * ε) * ε ≤ 5 * (k * σ' * ε) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right w118499 hP) w316566 hε0 (by positivity)
  have w207706 : K * ε ≤ 2 * k * σ' * ε := by
    have h1 : K * ε ≤ 2 * k * ε := mul_le_mul_of_nonneg_right hK2 hε0
    have h2 : 2 * k * ε * 1 ≤ 2 * k * ε * σ' := mul_le_mul_of_nonneg_left hσ (by positivity)
    linarith
  have w816711 : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have w337210 : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have w182488 : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 w532320
  have w544219 : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have w075745 : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have w769193 : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have w287759 : k * σ' * ε * (8 * T + 77) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have w554925 : w824006 * ε ≤ (S + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right w484146 hε0
  have w885901 : S * ε ≤ (K + D * k * σ' * ε) * ε := mul_le_mul_of_nonneg_right hS hε0
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg w532320 w888522
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  have w555566 : 0 ≤ k * σ' * ε * T ^ 2 := by positivity
  linarith [w193860, w701209, f1, f2, w207706, w816711, w337210, w182488, w544219, w075745, w769193, w287759, w554925, w885901]

end w920300.v307400.w616456
