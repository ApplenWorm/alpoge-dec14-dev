module
public import P.M84161
public import P.M89781
import P.M00188
public import P.M50171
public import P.M84917
public import P.M10703
public import P.M08541

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ}
private theorem _root_.w439130.w181769.w709851 (k : ℝ) (c : ℕ)
    (hT : k ≤ w439130.w181769.v080436.T) :
    ∀ᶠ s : Sc in w439130.w181769.v620471, 0 < s.w109547 (c + 1) ∧ k * s.w109547 (c + 1) ≤ s.w109547 c ∧ s.w109547 c ≤ 1 := by
  filter_upwards [w439130.w181769.w665127 k 0 c hT,
    w439130.w181769.w705811] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.w109547] using anti (Nat.zero_le c)⟩
private theorem _root_.w439130.w181769.w927124 {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (w297025 : b + 2 * c + 1 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    w953472 (s.w109547 c) fun p : w353565 C₀ s.J => s.lam ^ b * f p.1 ≤ s.w109547 c ^ 2 := by
  filter_upwards [w439130.w181769.w082124 h₀,
    w439130.w181769.w687751 1 c (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 1 (b + 2 * c) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num))] with s w716020 hc hb w513829 hl f h0 sum
  clear w297025
  rw [one_mul] at hc hb
  have w632629 : 0 < s.J := by linarith
  have w109547 : s.w109547 c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (w953472.w215697 f h0 (inv_pos.2 w632629) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.w109547 c * s.J⁻¹ * w080701.w716020 C₀ s.J := by rw [w109547]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.w109547 c ^ 2 := by rw [w109547]; field
variable (hA : w339979 d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.w439130.w181769.w728925 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 4 * c + 5 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ x : w142571 v642603, x.v818032 → w225675 (A.F x) ^ 2 ≤ (w439130.w181769.v594492 s) ^ 2 →
    ∃ w, IsRat d w ((w439130.w181769.v594492 s) ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.w109547 c := by
  filter_upwards [w439130.w181769.w067572 (c + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w709851 2 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w028810 121 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 1 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w861565 (2 * C) 1 (w439130.w181769.w409172 C) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear w297025
  have hn : w225675 (A.F x) ≤ (w439130.w181769.v594492 s) := (pow_le_pow_iff_left₀ (w603083 _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = (w439130.w181769.v594492 s) ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have w278090 : 10 * √(w439130.w181769.v594492 s) * w225675 (A.F x) ≤ a := by
    have root : 11 ≤ √(w439130.w181769.v594492 s) := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √(w439130.w181769.v594492 s) * √(w439130.w181769.v594492 s) = (w439130.w181769.v594492 s) := Real.mul_self_sqrt (by linarith)
    calc 10 * √(w439130.w181769.v594492 s) * w225675 (A.F x) ≤ 10 * √(w439130.w181769.v594492 s) * (w439130.w181769.v594492 s) := by gcongr
      _ ≤ ((w439130.w181769.v594492 s) - 1) * (w439130.w181769.v594492 s) := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (w407632 hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) w278090
  obtain ⟨fin, height⟩ := hA.w780036 x _ 0 δ₀ a hx
  have w305471 : dist (((A.F x).v189190 _ 0 δ₀).v311397 a) (A.F x) ≤ s.w109547 c := by
    have w994276 := (w560912.w743507 a).dist_le_mul (A.F x) ((A.F x).v189190 _ 0 δ₀)
    have round := w560912.w756577 (θ := 0) δ₀ (A.F x)
    rw [w280452 A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at w994276
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).v189190 _ 0 δ₀).v311397 a) (A.F x) ((A.F x).v311397 a)]
  obtain ⟨w219048, mean⟩ := w473092 (w280452 A) (((A.F x).v189190 _ 0 δ₀).v311397 a) (A.tow058570.w292090 hx).1
  refine ⟨_, (IsRat.w219048 hA fin (w199992 a _)).mono (by linarith) (height.trans ?_), w219048.trans w305471⟩
  have := mul_le_mul_of_nonneg_left (show w225675 (A.F x) + s.w109547 (c + 1) ≤ 2 * (w439130.w181769.v594492 s) by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.w439130.w181769.w082794 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 4 * c + 5 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ {Γ : Type} (Z : w131897 → Γ), Loc Z → H Z ≤ (w439130.w181769.v594492 s) ^ 2 →
    ∃ w, IsRat d w ((w439130.w181769.v594492 s) ^ 2) (s.lam ^ C') ∧ dist w (w851296 A.tow058570 Z) ≤ s.w109547 c) :=
  ⟨1, rfl, (w439130.w181769.w728925 hA c (w439130.w181769.v836415 (by intro _ _; omega))).mono fun _ h _ _ w512847 hH => h _ (w437213 w512847) ((w761826 w512847).trans_le hH)⟩
theorem _root_.w439130.w181769.w512204 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 4 * c + 5 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ I : Finset v642603, H (w886509 I) ≤ (w439130.w181769.v594492 s) ^ 2 →
    ∃ w, IsRat d w ((w439130.w181769.v594492 s) ^ 2) (s.lam ^ C') ∧ dist w (w457746 A.tow058570 I) ≤ s.w109547 c) :=
  ⟨1, rfl, (w439130.w181769.w728925 hA c (w439130.w181769.v836415 (by intro _ _; omega))).mono fun _ h I hH => h _ (w497121 I) ((w222774 I).2.trans_le hH)⟩
include h₀
private theorem _root_.w439130.w181769.w720832 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 3 * c + 4 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.w109547 (c + 1) ∧ dist z' z ≤ 2 * s.w109547 (c + 1) ∧ A.w152852 (y' ⊞₂ z') ∧
      w032032 (y' ⊞₂ z') (R + R' + 4 * s.w109547 (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      w953472 (s.w109547 (c + 1)) fun p : w353565 C₀ s.J =>
        dist (A.w420401 p.1 (y' ⊞₂ z')) (A.w420401 p.1 y' ⊞₂ A.w420401 p.1 z') ≤ s.w109547 (c + 1) ∧
        dist y' z' ≤ dist (A.w420401 p.1 y') (A.w420401 p.1 z') + s.w109547 (c + 1) := by
  filter_upwards [w439130.w181769.w927124 h₀ (c + 1) (c + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w709851 2 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 16 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 (8 * C) (w439130.w181769.w359130 C),
    w439130.w181769.w687751 1 (3 * c + 2) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 3 (w439130.w181769.w056155 (by norm_num))] with s w072617 ⟨δ₀, δ₁, δ₂⟩ hl hC w308795 w513829 y z R R' B B' hy hz hR hR' hB hB'
  clear w297025
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    w334004 (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have w194281 : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.w109547 (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.w109547, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact w513829.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (w072617 f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.w109547 (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.w420401 p.1 y') (y := A.w420401 p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.w439130.w181769.w508889 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 3 * c + 4 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.w109547 c ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => dist (A.w420401 p.1 w) (A.w420401 p.1 y ⊞₂ A.w420401 p.1 z) ≤ s.w109547 c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [w439130.w181769.w720832 hA h₀ c (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w709851 9 c (w439130.w181769.w056155 (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear w297025
  obtain ⟨y', z', ny, nz, fin, range, height, w072617⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have w305471 := w933315 y' z' y z
  obtain ⟨w219048, mean⟩ := w473092 (w280452 A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [w560912.w115079, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.w219048 hA fin range).mono (by linarith) height, by linarith,
    w072617.mono (by linarith) fun p hp => ?_⟩
  have shift := w586893 p.1 (y' ⊞₂ z').w219048 (y' ⊞₂ z')
  rw [w560912.w219048, w560912.w287306 (w280452 A), abs_neg, ← w560912.w219048] at shift
  linarith [hp.1, w586893 p.1 y' y, w586893 p.1 z' z,
    w933315 (A.w420401 p.1 y') (A.w420401 p.1 z') (A.w420401 p.1 y) (A.w420401 p.1 z),
    dist_triangle4 (A.w420401 p.1 (y' ⊞₂ z').w219048) (A.w420401 p.1 (y' ⊞₂ z')) (A.w420401 p.1 y' ⊞₂ A.w420401 p.1 z')
      (A.w420401 p.1 y ⊞₂ A.w420401 p.1 z)]
private theorem _root_.w439130.w181769.w982541 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 6 * c + 7 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (w502595 u N) ≤ N * s.w109547 (2 * c + 1) ∧
      w953472 (N * s.w109547 (2 * c + 1)) fun p : w353565 C₀ s.J =>
        dist (A.w420401 p.1 w) (w502595 (fun i => A.w420401 p.1 (u i)) N) ≤ N * s.w109547 (2 * c + 1)) := by
  obtain ⟨C', w382823, box⟩ := w439130.w181769.w508889 hA h₀ (2 * c + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    w439130.w181769.w194841 2 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w687751 3 c (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 1 C' (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num))] with s box hl hc hC w513829 u N R B hu hN hR hB
  clear w297025 w382823
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.v665726 hA, by simp [w502595], .v586705 (by simp) fun p => ?_⟩
    simpa [w502595] using w196176.1 ((w194888 (A := A) p.1 0).2.trans w986523)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, w305471, w072617⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', w617307, w040689, w755528⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [w502595, Nat.cast_succ]
    refine ⟨w', w617307.mono (by linarith) (by linarith), ?_, (w072617.v873474 w755528).mono (by linarith) fun p hp => ?_⟩
    · have := w933315 w (u N) (w502595 u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (w502595 u N ⊞₂ u N)]
    · have := w933315 (A.w420401 p.1 w) (A.w420401 p.1 (u N)) (w502595 (fun i => A.w420401 p.1 (u i)) N) (A.w420401 p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.w420401 p.1 w') (A.w420401 p.1 w ⊞₂ A.w420401 p.1 (u N))
        (w502595 (fun i => A.w420401 p.1 (u i)) N ⊞₂ A.w420401 p.1 (u N))]
theorem _root_.w439130.w181769.w298244 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 6 * c + 7 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (w114542 u N) ≤ s.w109547 c ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => dist (A.w420401 p.1 w) (w114542 (fun i => A.w420401 p.1 (u i)) N) ≤ s.w109547 c) := by
  obtain ⟨C', w382823, w903181⟩ := w439130.w181769.w982541 hA h₀ c (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [w903181,
    w439130.w181769.w665127 1 c c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811] with s w903181 small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear w297025 w382823
  obtain ⟨w, rat, w305471, w072617⟩ := w903181 u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.w109547 (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.w109547 c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (w903466.v039638 _ _ _).trans_le (mean _ w305471), w072617.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [v746865.w817772]
    exact (w903466.v039638 _ _ _).trans_le (mean _ hp)
theorem _root_.w439130.w181769.w052452 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 3 * c + 4 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    w953472 (s.w109547 c) fun p : w353565 C₀ s.J => dist y z ≤ dist (A.w420401 p.1 y) (A.w420401 p.1 z) + s.w109547 c := by
  filter_upwards [w439130.w181769.w720832 hA h₀ c (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w709851 9 c (w439130.w181769.w056155 (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear w297025
  obtain ⟨y', z', ny, nz, -, -, -, w072617⟩ := pair y z R R B B hy hz hR hR hB hB
  refine w072617.mono (by linarith) fun p hp => ?_
  linarith [hp.2, w586893 p.1 y' y, w586893 p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.w420401 p.1 y') (A.w420401 p.1 z') (A.w420401 p.1 y) (A.w420401 p.1 z)]
theorem _root_.w439130.w181769.w396236 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 3 * c + 2 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ {k : ℕ} (E : v746865.w494126 A k), (E.w492462 : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.w492462) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    w953472 (s.w109547 c) fun p : w353565 C₀ s.J => ∀ E' : w904492.v999155 (A.res p.1).M k, E.w540751 p.1 E' →
      ∀ x : ℤ × ℤ, E'.w932892 (x.1, x.2) →
      dist (A.w420401 p.1 (E.v892529 (v385319 x))) (E'.v892529 (x.1, x.2)) ≤ s.w109547 c := by
  filter_upwards [w439130.w181769.w927124 h₀ (c + 1) c (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194841 4 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w687751 4 c (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 C (3 * c) (w439130.w181769.w293353 C) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s w072617 hl hc hC w513829 ⟨_, _, pos, _⟩ k E hR w463900 hD
  clear w297025
  obtain ⟨w336717, w799379, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have w194281 : C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ s.J ^ 4 :=
    calc C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ C * E.w492462 ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ w513829 four_ne_zero)
  refine (w072617 w336717 w799379 fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.w492462 * (∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462))
        ≤ 2 * E.w492462 * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.w492462 * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ w513829 (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (w799379 _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end w357961.w080701
