module
public import P.M60676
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

namespace w920300.w703644

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w186259 {w : w883580.w178017} {Γ : Type} {Z : w131897 → Γ} {y : w.A.M.F} (h : v050344 Z y) (A : ℕ) :
    v050344 Z (w904492.w381057 A y) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [w058570.v050755] at e ⊢
  calc w.A.tow058570.v481252 g (w904492.w381057 A y) = w904492.w381057 A (w.A.tow058570.v481252 g y) :=
        w194274.w445771 _ _ A _
    _ = w904492.w381057 A y := by rw [e]

theorem w727859 {w : w883580.w178017} {Γ : Type} {Z : w131897 → Γ} {y : w.A.M.F} (h : v050344 Z y) : v050344 Z y.w219048 := by
  intro g hg
  have e : g • y = y := h g hg
  rw [w058570.v050755] at e ⊢
  show w.A.tow058570.v481252 g (y.v933416 (-y.v463997)) = y.v933416 (-y.v463997)
  rw [w058570.w136304, e]

theorem w109630 {w : w883580.w178017} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν)
    (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, w904492.w327685 (y u) R) :
    (v477383.w480057 hν y R hy).g = fun u => w320320 (ν u) := by
  funext u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v477383.w480057, w348812, v477383.w004295, w320320, w837720]

theorem w854676 {w : w883580.w178017} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {Γ : Type}
    {Z : w131897 → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, w904492.w327685 (y u) R) (w512847 : ∀ u, v050344 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : v050344 Z ((v477383.w480057 hν y R hy).v565840.v892529 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => w512847 u g hg
  have hgy : ∀ u, w904492.w327685 (g • y u) R := fun u => by rw [w512847 u g hg]; exact hy u
  have h := w920300.w788333.w008348 (fun u => v477383.w004295 (ν u)) (fun u => v477383.w734484 (ν u))
    (v477383.w318072 hν) g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, w904492.w327685 (y' u) R), y' = y →
      (w348812 (fun u => v477383.w004295 (ν u)) (fun u => v477383.w734484 (ν u)) (v477383.w318072 hν) y' R h').v565840.v892529 p =
        (w348812 (fun u => v477383.w004295 (ν u)) (fun u => v477383.w734484 (ν u)) (v477383.w318072 hν) y R hy).v565840.v892529 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem w531932 {w : w883580.w178017} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : w131897 → Γ} {Z : w131897 → Δ} (w182151 : w369767 (v908891 B Z))
    (D D₁ : w904492.v999155 w.A.M K) (w105040 : ∀ u, D.g u = w320320 (ν u)) (w211838 : ∀ u, D₁.g u = w320320 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, v050344 Z (P u)) (hQ : ∀ u, v050344 B (Q u)) {δ₀ δ₁ : ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁)
    (x c : w.A.M.F) (w230147 : v050344 Z c) (hc0 : c.v463997 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ w851296 w.A.tow058570 B) (c ⊞₂ w851296 w.A.tow058570 B) ≤ ε) :
    w530770 (D₁.v565840.v892529 ((s : ℚ), 1)) x ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) c +
      w225675 x * (K * (δ₁ + 4) + 10 * K) + w225675 c * (K * (δ₀ + 2)) +
      (w225675 (D₁.v565840.v892529 ((s : ℚ), 1)) + (K * (δ₁ + 4) + 10 * K)) * ε := by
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
  have h12 : dist F₁ F₂ ≤ K * (δ₁ + 4) := by
    have hd := w904492.w477901 D₁ (v477383.w480057 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532)
      (by rw [w109630]; funext u; exact w211838 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((v477383.w480057 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) w784532).z u) ≤ δ₁ + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := w903466.w933315 (P u) (Q u) (a u) (b u)
      rw [w903466.w661912 (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₁ + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₁ + 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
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
  have hz : dist F₁ z₂ ≤ K * (δ₁ + 4) + 10 * K := by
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
  have w860464 : w530770 F₁ x ≤ w530770 z₂ x + w225675 x * (K * (δ₁ + 4) + 10 * K) := by
    have e := w903466.w366186 x F₁ z₂
    rw [w903466.w044525 x F₁, w903466.w044525 x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (w603083 x)
    linarith [le_abs_self (w530770 F₁ x - w530770 z₂ x)]
  have h7 : w530770 F₀ c ≤ w530770 F c + w225675 c * (K * (δ₀ + 2)) := by
    have e := w903466.w366186 c F₀ F
    rw [w903466.w044525 c F₀, w903466.w044525 c F] at e
    have e' := mul_le_mul_of_nonneg_left w036517 (w603083 c)
    linarith [le_abs_self (w530770 F₀ c - w530770 F c)]
  have w376869 : w225675 z₂ ≤ w225675 F₁ + (K * (δ₁ + 4) + 10 * K) := by
    have e := v887503.w572884 z₂ F₁
    rw [dist_comm] at e
    linarith
  have w004267 := mul_le_mul_of_nonneg_right w376869 hε0
  linarith

theorem w055404 {A : v746865} {k : ℕ} (D : w904492.v999155 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    w225675 (D.v565840.v892529 p) ≤ ∑ v, w225675 (D.z v) := by
  let D' : w904492.v999155 A.M k :=
    { g := D.g, det := D.det, w560302 := D.w560302, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => w080701.w936444.w253190 }
  have w181890 : D'.w492462 = 0 := by simp [w904492.v999155.w492462, D']
  have hm : v296260 (A.M.Sub Unit) = 1 := w080701.w280452 A
  have w829029 : w225675 (D'.v565840.v892529 p).w219048 ≤ 0 := by
    have h := w668174.w257955 (D'.w093978 hp)
    rwa [w181890, Nat.cast_zero] at h
  have w850081 : (D'.v565840.v892529 p).v463997 = 0 := by
    rw [D'.w818702 hp]
    simp [D', w560912.w745794]
  have hsq := w560912.w643623 hm (D'.v565840.v892529 p)
  have h0 : w225675 (D'.v565840.v892529 p) = 0 := by
    have hc0 : w225675 (D'.v565840.v892529 p).w219048 = 0 := le_antisymm w829029 (w603083 _)
    rw [hc0, w850081] at hsq
    have h2 : w225675 (D'.v565840.v892529 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := w904492.w477901 D D' rfl p hp
  calc w225675 (D.v565840.v892529 p) ≤ dist (D.v565840.v892529 p) (D'.v565840.v892529 p) + w225675 (D'.v565840.v892529 p) := w080701.w565168.w881970 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, w225675 (D.z v) := rfl

theorem w156876 {w : w883580.w178017} (a b : w.A.M.F) : w225675 (a ⊞₂ b) ≤ w225675 a + w225675 b := by
  have h := w903466.w933315 a b 0 0
  rw [w903466.w360789] at h
  exact h

theorem w853689 {w : w883580.w178017} (x c y : w.A.M.F) : w225675 x ≤ w225675 c + dist (x ⊞₂ y) (c ⊞₂ y) := by
  have h1 : w225675 x = dist y (x ⊞₂ y) := by rw [w903466.w661912 x y, w903466.w809199]
  have h2 : w225675 c = dist y (c ⊞₂ y) := by rw [w903466.w661912 c y, w903466.w809199]
  have h3 := dist_triangle y (c ⊞₂ y) (x ⊞₂ y)
  rw [dist_comm (c ⊞₂ y)] at h3
  linarith

theorem w709604 {w : w883580.w178017} {x p : w.A.M.F} {A : ℕ} (hp : w032032 p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (w904492.w381057 A x) x ≤ 2 * e + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have h1 : dist (x.v311397 (A : ℝ≥0)) (w904492.w381057 A x) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos (x.v311397 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : w032032 p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.v311397 (A : ℝ≥0) = p := w032032.w630759 hp'
  have h2 : dist (x.v311397 (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.v311397 (A : ℝ≥0)) p = dist (x.v311397 (A : ℝ≥0)) (p.v311397 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (w560912.w743507 (A : ℝ≥0)).dist_le_mul x p
  have h3 := dist_triangle (w904492.w381057 A x) (x.v311397 (A : ℝ≥0)) p
  have h4 := dist_triangle (w904492.w381057 A x) p x
  rw [dist_comm (w904492.w381057 A x) (x.v311397 _)] at h3
  rw [dist_comm p x] at h4
  linarith

end w920300.w703644
