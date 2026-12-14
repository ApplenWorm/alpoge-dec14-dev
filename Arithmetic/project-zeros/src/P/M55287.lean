module

public import P.M53687
public import P.M54296
public import P.M24607
public import P.M88703
public import P.M78171
import P.M67128
import P.M30227
import P.M10674
import P.M99878
import P.M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w703644

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {Γ : Type} [Fintype Γ]

theorem w519454 {u : w.A.M.F} {R : ℕ} (hu : w032032 u (R : ℝ)) :
    u.v311397 (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

theorem w950193 {u : w.A.M.F} {R : ℝ} (hu : w032032 u R) {t : ℝ≥0} (ht : t ≠ 0) :
    w032032 (t • u) (t * R) := by
  have w846707 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [w560912.w927538 ht, neg_div, mul_div_cancel_left₀ _ w846707.ne']
    exact h1
  · rw [w560912.w927538 ht]
    apply h2
    rw [gt_iff_lt, lt_div_iff₀ w846707, mul_comm]
    exact ha

theorem w344604 {u x : w.A.M.F} {R : ℕ} (hu : w032032 u (R : ℝ)) :
    dist x (x.v311397 (R : ℝ≥0)) ≤ 2 * dist x u := by
  have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul u x
  rw [w519454 hu] at h
  simp only [NNReal.coe_one, one_mul] at h
  linarith [dist_triangle x u (x.v311397 (R : ℝ≥0)), dist_comm x u]

theorem w785821 (R : ℕ) (x : w.A.M.F) :
    dist x (w904492.w381057 R x) ≤ dist x (x.v311397 (R : ℝ≥0)) + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w316332 : dist (x.v311397 (R : ℝ≥0)) (w904492.w381057 R x) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos (x.v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  linarith [dist_triangle x (x.v311397 (R : ℝ≥0)) (w904492.w381057 R x)]

theorem w975970 (y : w889322 w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hy : w790130 y ((R : ℝ) / t) (t : ℝ)⁻¹) (X : w131897 → Γ) (hX : w369767 X) :
    dist (t • y.Y X) (w904492.w381057 R (t • y.Y X)) ≤ 3 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have w846707 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have w592256 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : w032032 (t • u) (R : ℝ) := by
    have := w950193 hu w846707
    rwa [mul_div_cancel₀ _ w592256.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ 1 := by
    rw [w903466.v039638, dist_comm]
    calc (t : ℝ) * dist u (y.Y X) ≤ t * (t : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ w592256.ne'
  have h1 := w344604 (x := t • y.Y X) hu'
  have h2 := w785821 R (t • y.Y X)
  linarith


open w920300.w502244 w920300.v307400

theorem w675633 {w : w883580.w178017} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F)
    (R : ℕ) (hy : ∀ v, w904492.w327685 (y v) R) (D : w904492.v999155 w.A.M k) (hD : ∀ u, D.g u = w320320 (ν u)) :
    (v477383.w480057 hν y R hy).g = D.g := by
  funext u
  rw [hD u]
  simp only [v477383.w480057]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v477383.w004295, w320320, w348812]

theorem w674215 {k : ℕ} {ν : Fin k → ℤ} {s : ℤ} (hs : ∀ u, s ≠ ν u) : v477383.w318935 ν (s, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  simpa [sub_eq_zero] using hs v

theorem w290082 {w : w883580.w178017} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : w131897 → Γ} {X : w131897 → Δ} (w611673 : w369767 (v908891 A X))
    (D₁ : w904492.v999155 w.A.M k) (hg : ∀ u, D₁.g u = w320320 (ν u)) {y y' : Fin k → w.A.M.F} {R R' : ℕ}
    (hy : ∀ v, w904492.w327685 (y v) R) (hy' : ∀ v, w904492.w327685 (y' v) R') (hA : ∀ v, v050344 A (y v))
    (hX : ∀ v, v050344 X (y' v)) :
    dist (D₁.v565840.v892529 ((s : ℚ), 1)) ((v477383.w480057 hν y R hy).v565840.v892529 ((s : ℚ), 1) ⊞₂
        (v477383.w480057 hν y' R' hy').v565840.v892529 ((s : ℚ), 1)) ≤ 10 * k + ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := by
  have hs' : ∀ v, w904492.w327685 (y v ⊞₂ y' v) (R + R') := fun v => (hy v).box (hy' v)
  have h1 := v477383.w259364 hν (w674215 hs) w611673 hy hy' hs' hA hX
  have h2 := w904492.w477901 D₁ (v477383.w480057 hν (fun v => y v ⊞₂ y' v) (R + R') hs')
    (w675633 hν _ _ hs' D₁ hg).symm ((s : ℚ), 1) (by simp)
  have h3 : ∑ v, dist (D₁.z v) ((v477383.w480057 hν (fun v => y v ⊞₂ y' v) (R + R') hs').z v) =
      ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := rfl
  push_cast at h1
  linarith [dist_triangle (D₁.v565840.v892529 ((s : ℚ), 1))
    ((v477383.w480057 hν (fun v => y v ⊞₂ y' v) (R + R') hs').v565840.v892529 ((s : ℚ), 1))
    ((v477383.w480057 hν y R hy).v565840.v892529 ((s : ℚ), 1) ⊞₂ (v477383.w480057 hν y' R' hy').v565840.v892529 ((s : ℚ), 1))]

theorem w373000 {w : w883580.w178017} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (s : ℤ)
    (D : w904492.v999155 w.A.M k) (hg : ∀ u, D.g u = w320320 (ν u)) {y : Fin k → w.A.M.F} {R : ℕ}
    (hy : ∀ v, w904492.w327685 (y v) R) :
    dist (D.v565840.v892529 ((s : ℚ), 1)) ((v477383.w480057 hν y R hy).v565840.v892529 ((s : ℚ), 1)) ≤ ∑ u, dist (D.z u) (y u) :=
  w904492.w477901 D (v477383.w480057 hν y R hy) (w675633 hν _ _ hy D hg).symm ((s : ℚ), 1) (by simp)

theorem w209994 {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ]
    (e : w561867 Pl w776805 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, w889322 w (ZMod (Q α)))
    (u : ℤ) (B' : w131897 → Box Q) (Z : w131897 → Box N) :
    (w153456.w884070 e J u N).Y (v908891 B' Z) =
      (w479061 e J u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂ w851296 w.A.tow058570 B' := by
  simp [w153456.w884070, v477383.w062687, v477383.v663963]
  rfl


theorem w425894 {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ]
    (e : w561867 Pl w776805 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, w889322 w (ZMod (Q α)))
    (u : ℤ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hR : v477383.w790130 (w153456.w884070 e J u N) ((R : ℝ) / t) (t : ℝ)⁻¹)
    (B' : w131897 → Box Q) (Z : w131897 → Box N) (w182151 : w369767 (v908891 B' Z)) (c y y' : w.A.M.F) {ε δ δ' : ℝ}
    (hε : dist ((w479061 e J u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂ w851296 w.A.tow058570 B')
      (c ⊞₂ w851296 w.A.tow058570 B') ≤ ε) (hy : dist (t • c) y ≤ δ)
    (hy' : dist (t • w851296 w.A.tow058570 B') y' ≤ δ') :
    dist (w904492.w381057 R (t • (w153456.w884070 e J u N).Y (v908891 B' Z))) (y ⊞₂ y') ≤ 3 + t * ε + δ + δ' := by
  have h1 := w975970 (w153456.w884070 e J u N) ht hR (v908891 B' Z) w182151
  rw [dist_comm] at h1
  have h2 : dist (t • (w153456.w884070 e J u N).Y (v908891 B' Z)) (t • (c ⊞₂ w851296 w.A.tow058570 B')) ≤ t * ε := by
    rw [w209994, w903466.v039638]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : dist (t • (c ⊞₂ w851296 w.A.tow058570 B')) (y ⊞₂ y') ≤ δ + δ' := by
    rw [w658576]
    exact (w933315 _ _ _ _).trans (add_le_add hy hy')
  linarith [dist_triangle (w904492.w381057 R (t • (w153456.w884070 e J u N).Y (v908891 B' Z)))
    (t • (w153456.w884070 e J u N).Y (v908891 B' Z)) (t • (c ⊞₂ w851296 w.A.tow058570 B')),
    dist_triangle (w904492.w381057 R (t • (w153456.w884070 e J u N).Y (v908891 B' Z)))
    (t • (c ⊞₂ w851296 w.A.tow058570 B')) (y ⊞₂ y')]

section w450418


open w883580 w357961 w357961.w080701 w903466


theorem w445495 {Γ Δ : Type} {Z : w131897 → Γ} {B : w131897 → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (ha0 : a.v463997 = 0) (hc0 : c.v463997 = 0) (ha : v050344 Z a) (hc : v050344 Z c) (hb : v050344 B b) (hF : v050344 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) : w530770 (a ⊞₂ b) h ≤ w530770 a c + w225675 (a ⊞₂ b) * ε := by
  have hN : w521195 a := w755866 w.A.prod ha0
  have w291209 : w521195 c := w755866 w.A.prod hc0
  have w982629 : w521195 (a ⊞₂ c) := w755866 w.A.prod (by rw [w560912.w115079, ha0, hc0, add_zero])
  have h1 := w828581 (a ⊞₂ b) h F
  have h2 := w366186 (a ⊞₂ b) (h ⊞₂ F) (c ⊞₂ F)
  have h3 := (w986775 (W := w.A.tow058570) hI hN w291209 w982629 ha hc hb hF).2.1
  have h4 := w828581 F a b
  have h7 := w145035 (W := w.A.tow058570) hI hN ha hF
  rw [w044525 F a, w044525 F b, w044525 F (a ⊞₂ b), h7] at h4
  have h5 := mul_le_mul_of_nonneg_left hε (w603083 (a ⊞₂ b))
  have w911673 := (abs_le.mp h2).2
  linarith

theorem w740613 {Γ Δ : Type} {Z : w131897 → Γ} {B : w131897 → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (hc0 : c.v463997 = 0) (ha : v050344 Z a.w219048) (hc : v050344 Z c) (hb : v050344 B b) (hF : v050344 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) :
    w530770 (a ⊞₂ b) h ≤ w530770 a c + w225675 (a.w219048 ⊞₂ b) * ε + (w225675 h + w225675 c) * |a.v463997| := by
  have h0 := w445495 hI (w560912.w432460 (w280452 w.A) a) hc0 ha hc hb hF hε
  have hd : dist a.w219048 a = |a.v463997| := w080701.v645675.w979750 (w280452 w.A) a
  have w046396 : dist (a ⊞₂ b) (a.w219048 ⊞₂ b) ≤ |a.v463997| := by
    have := w933315 a b a.w219048 b
    rw [dist_self, add_zero, dist_comm a a.w219048, hd] at this
    exact this
  have h1 := w366186 h (a ⊞₂ b) (a.w219048 ⊞₂ b)
  have h2 := w366186 c a.w219048 a
  rw [w044525 h (a ⊞₂ b), w044525 h (a.w219048 ⊞₂ b)] at h1
  rw [w044525 c a.w219048, w044525 c a, hd] at h2
  have h3 := mul_le_mul_of_nonneg_left w046396 (w603083 h)
  have h4 := (abs_le.mp h1).2
  have h5 := (abs_le.mp h2).2
  linarith

theorem w979361 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : w131897 → Γ} {Z : w131897 → Δ} (h : w369767 (v908891 B Z)) :
    Indep Z B :=
  (w369767.v255836 h).symm


end w450418

end w920300.w703644
