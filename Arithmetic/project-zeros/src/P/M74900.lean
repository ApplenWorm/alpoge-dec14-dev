module

public import P.M30458
import P.M60676
import P.M42384
import P.M88703
import P.M75497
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
import P.M64645

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w360827

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

namespace w998334

open w920300.w703644

theorem w487307 {w : w883580.w178017} {K : ℕ} (w858857 : Fin K → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {Γ : Type}
    {Z : w131897 → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, w904492.w327685 (y u) R) (w512847 : ∀ u, v050344 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : v050344 Z ((w348812 w858857 w557112 hap y R hy).v565840.v892529 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => w512847 u g hg
  have hgy : ∀ u, w904492.w327685 (g • y u) R := fun u => by rw [w512847 u g hg]; exact hy u
  have h := w920300.w788333.w008348 w858857 w557112 hap g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, w904492.w327685 (y' u) R), y' = y →
      (w348812 w858857 w557112 hap y' R h').v565840.v892529 p = (w348812 w858857 w557112 hap y R hy).v565840.v892529 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem w621303 {w : w883580.w178017} {K : ℕ} (w858857 : Fin K → Matrix (Fin 2) (Fin 2) ℤ)
    (w557112 : ∀ v, (w858857 v).det = 1) (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0)
    {s : ℤ} (hoff : ∀ v, w858857 v 0 0 * s + w858857 v 0 1 * 1 ≠ 0) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : w131897 → Γ}
    {Z : w131897 → Δ} (w182151 : w369767 (v908891 B Z))
    (D D₁ : w904492.v999155 w.A.M K) (w105040 : ∀ u, D.g u = w837720 ℚ (w858857 u)) (w211838 : ∀ u, D₁.g u = w837720 ℚ (w858857 u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, v050344 Z (P u)) (hQ : ∀ u, v050344 B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (w230147 : v050344 Z c) (hc0 : c.v463997 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ w851296 w.A.tow058570 B) (c ⊞₂ w851296 w.A.tow058570 B) ≤ ε) :
    w530770 (D₁.v565840.v892529 ((s : ℚ), 1)) x ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) c +
      w225675 x * ((∑ u, δ₁ u + 14 * (K : ℝ))) + w225675 c * ((K : ℝ) * (δ₀ + 2)) +
      (w225675 (D₁.v565840.v892529 ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * (K : ℝ)))) * ε := by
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
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have w081924 : dist ((w348812 w858857 w557112 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532).v565840.v892529 ((s : ℚ), 1))
      ((w348812 w858857 w557112 hap b R₁ hib).v565840.v892529 ((s : ℚ), 1) ⊞₂ (w348812 w858857 w557112 hap a R₀ hia).v565840.v892529 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using v477383.w763769 w858857 w557112 hap (pt := (s, 1)) ⟨by simp, hoff⟩ w182151 hib hia w784532 hfb w741467
  set F₁ := D₁.v565840.v892529 ((s : ℚ), 1) with hF₁
  set F := D.v565840.v892529 ((s : ℚ), 1) with hF
  set F₂ := (w348812 w858857 w557112 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532).v565840.v892529 ((s : ℚ), 1) with hF₂
  set F' := (w348812 w858857 w557112 hap b R₁ hib).v565840.v892529 ((s : ℚ), 1) with hF'
  set F₀ := (w348812 w858857 w557112 hap a R₀ hia).v565840.v892529 ((s : ℚ), 1) with hF₀
  set y := w851296 w.A.tow058570 B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := w904492.w477901 D₁ (w348812 w858857 w557112 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532)
      (by funext u; exact w211838 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((w348812 w858857 w557112 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532).z u) ≤ δ₁ u + 4 := by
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
    have hd := w904492.w477901 (w348812 w858857 w557112 hap a R₀ hia) D
      (by funext u; exact (w105040 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((w348812 w858857 w557112 hap a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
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
  have w380541 : v050344 B F' := w487307 w858857 w557112 hap b R₁ hib hfb hp0
  have w782902 : v050344 Z F₀ := w487307 w858857 w557112 hap a R₀ hia w741467 hp0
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

end w998334

open w998334

theorem w757492 {w : w883580.w178017} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : w131897 → Γ} {Z : w131897 → Δ} (w182151 : w369767 (v908891 B Z))
    (D D₁ : w904492.v999155 w.A.M (k + 1)) (w105040 : ∀ u : Fin k, D.g u.castSucc = w320320 (ν u))
    (w211838 : ∀ u : Fin k, D₁.g u.castSucc = w320320 (ν u)) (w785565 : D.g (Fin.last k) = w904492.w004295 OnePoint.infty)
    (w196898 : D₁.g (Fin.last k) = w904492.w004295 OnePoint.infty)
    (P Q : Fin (k + 1) → w.A.M.F) (hP : ∀ u, v050344 Z (P u)) (hQ : ∀ u, v050344 B (Q u)) {δ₀ : ℝ}
    {δ₁ : Fin (k + 1) → ℝ} (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (w230147 : v050344 Z c) (hc0 : c.v463997 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ w851296 w.A.tow058570 B) (c ⊞₂ w851296 w.A.tow058570 B) ≤ ε) :
    w530770 (D₁.v565840.v892529 ((s : ℚ), 1)) x ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) c +
      w225675 x * (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ)) + w225675 c * (((k + 1 : ℕ) : ℝ) * (δ₀ + 2)) +
      (w225675 (D₁.v565840.v892529 ((s : ℚ), 1)) + (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ))) * ε := by
  classical
  set w858857 : Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.lastCases !![0, 1; -1, 0] (fun u => v477383.w004295 (ν u)) with w101753
  have w557112 : ∀ v, (w858857 v).det = 1 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [w101753, Matrix.det_fin_two_of]
    | cast u => simpa [w101753] using v477383.w734484 (ν u)
  have hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast u' => simp [w101753, v477383.w004295]
    | cast u =>
      induction v' using Fin.lastCases with
      | last => simp [w101753, v477383.w004295]
      | cast u' =>
        have h := v477383.w318072 hν (fun h : u = u' => hvv' (by rw [h]))
        simpa [w101753] using h
  have hoff : ∀ v, w858857 v 0 0 * s + w858857 v 0 1 * 1 ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [w101753]
    | cast u =>
      have := hs u
      simp [w101753, v477383.w004295]
      omega
  have hg : ∀ (E : w904492.v999155 w.A.M (k + 1)), (∀ u : Fin k, E.g u.castSucc = w320320 (ν u)) →
      E.g (Fin.last k) = w904492.w004295 OnePoint.infty → ∀ u, E.g u = w837720 ℚ (w858857 u) := by
    intro E hE w076789 u
    induction u using Fin.lastCases with
    | last =>
      rw [w076789]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w101753, w904492.w004295, w837720]
    | cast u =>
      rw [hE u]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w101753, v477383.w004295, w320320, w837720]
  exact w621303 w858857 w557112 hap hoff w182151 D D₁ (hg D w105040 w785565) (hg D₁ w211838 w196898) P Q hP hQ h0 h1 x c w230147 hc0 hε

end w920300.v307400.w360827
