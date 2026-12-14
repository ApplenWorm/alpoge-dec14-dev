module

public import P.M84161
public import P.M89781
import P.M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ}

private theorem w709851 (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in v620471, 0 < s.w109547 (c + 1) ∧ k * s.w109547 (c + 1) ≤ s.w109547 c ∧ s.w109547 c ≤ 1 := by
  filter_upwards [w665127 k 0 c, w194841 1, w705811] with s h h1 ⟨_, _, h0, _⟩
  exact ⟨h0 _, (by simpa using h),
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1)⟩
private theorem w927124 {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in v620471,
    ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    w953472 (s.w109547 c) fun p : w353565 C₀ s.J => s.lam ^ b * f p.1 ≤ s.w109547 c ^ 2 := by
  filter_upwards [w082124 h₀, w687751 2 (b + 3 * c), w163605 1, w194841 1, w705811]
    with s hn w513829 hJ1 w239942 ⟨_, _, h0, _⟩ f hf hT
  have := h0 c
  have hx : s.w109547 c * s.w109547 c ^ 2 * s.lam ^ (b + 3 * c) = s.lam ^ b := by
    rw [Sc.w109547, inv_pow]; field_simp; ring
  refine w953472.w215697 (fun P => s.lam ^ b * f P) (fun P => mul_nonneg (by positivity) (hf P))
    (B := s.lam ^ b * s.J ^ 6) (by positivity) (fun T => ?_) ?_
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hT T) (by positivity)
  have := mul_le_mul_of_nonneg_left (w513829.trans (le_self_pow₀ hJ1 (by norm_num : 3 ≠ 0)))
    (by positivity : 0 ≤ s.w109547 c * s.w109547 c ^ 2 * s.J ^ 6)
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ s.w109547 c * s.w109547 c ^ 2)
  rw [← hx]
  linarith
private theorem w405602 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {a b c x : X} {e f : ℝ}
    (h : dist a (b ⊞₂ x) ≤ e) (h' : dist b c ≤ f) : dist a (c ⊞₂ x) ≤ e + f := by
  linarith [dist_triangle a (b ⊞₂ x) (c ⊞₂ x), w933315 b x c x, dist_self x]
variable (hA : w339979 d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem w728925 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ x : w142571 v642603, x.v818032 →
    w225675 (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.w109547 c := by
  filter_upwards [w067572 (c + 1), w028810 400, w861565 1 2, w861565 (2 * C) 1, w709851 2 c,
    w194841 1] with s w409173 ht w667311 w448414 ⟨hδ, h2, h1⟩ w239942 x hx hn
  have hC := hA.nonneg
  have w143865 := w603083 (A.F x)
  have hn' : w225675 (A.F x) ≤ s.t := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have hsq : √s.t ≤ s.t / 20 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have cl := w409173 (A.F x) a (w407632 hx)
    (by linarith [le_self_pow₀ (n := c + 1) w239942 (by omega)])
    (calc 10 * √s.t * w225675 (A.F x) ≤ 10 * (s.t / 20) * s.t := by gcongr
      _ ≤ a := by nlinarith)
  obtain ⟨fin, hD⟩ := hA.w780036 x _ 0 hδ a hx
  have hr := w560912.w756577 (θ := 0) hδ (A.F x)
  rw [w280452 A, Real.sqrt_one, mul_one] at hr
  set y := (A.F x).v189190 _ 0 hδ
  have l := (w560912.w743507 a).dist_le_mul y (A.F x)
  rw [NNReal.coe_one, one_mul] at l
  have hm := w473092 (w280452 A) (y.v311397 a) (A.tow058570.w292090 hx).1
  have hy : dist (y.v311397 a) (A.F x) ≤ 2 * s.w109547 (c + 1) := by
    linarith [dist_triangle (y.v311397 a) ((A.F x).v311397 a) (A.F x), dist_comm (A.F x) y,
      dist_comm (A.F x) ((A.F x).v311397 a)]
  refine ⟨_, (IsRat.w219048 hA fin (w199992 a _)).mono (by linarith [hm.2])
    (hD.trans (by nlinarith)), hm.1.trans (by linarith)⟩
theorem w082794 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ {Γ : Type} (Z : w131897 → Γ), Loc Z →
    H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (w851296 A.tow058570 Z) ≤ s.w109547 c := by
  exact ⟨1, (w728925 hA c).mono fun s hs _ Z w512847 hH =>
    hs _ (w437213 w512847) ((w761826 (W := A.tow058570) w512847).trans_le hH)⟩
theorem w512204 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ I : Finset v642603, H (w886509 I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (w457746 A.tow058570 I) ≤ s.w109547 c := by
  exact ⟨1, (w728925 hA c).mono fun s hs I hI =>
    hs _ (w497121 I) ((w222774 (W := A.tow058570) I).2.trans_le hI)⟩
include h₀
private theorem w720832 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.w109547 (c + 1) ∧ dist z' z ≤ 2 * s.w109547 (c + 1) ∧ A.w152852 (y' ⊞₂ z') ∧
      w032032 (y' ⊞₂ z') (R + R' + 4 * s.w109547 (c + 1)) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      w953472 (s.w109547 (c + 1)) fun p : w353565 C₀ s.J =>
        dist (A.w420401 p.1 (y' ⊞₂ z')) (A.w420401 p.1 y' ⊞₂ A.w420401 p.1 z') ≤ s.w109547 (c + 1) ∧
        dist y' z' ≤ dist (A.w420401 p.1 y') (A.w420401 p.1 z') + s.w109547 (c + 1) := by
  filter_upwards [w927124 h₀ (c + 1) (c + 1), w194841 (18 * C + 24), w687751 1 (3 * c + 2),
    w163605 2, w709851 1 c] with s hM hl w513829 hJ2 ⟨hδ, h1, w860464⟩ y z R R' B B' hy hz hR hR' hB hB'
  have hC := hA.nonneg
  have w239942 : 1 ≤ s.lam := by linarith
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ w239942
  have hX : (0 : ℝ) ≤ s.lam ^ (3 * c + 1) := by positivity
  obtain ⟨y', z', f, w738747, w833574, fin, w370625, hD, w085608, fs, hf⟩ :=
    w334004 hA hy hz hδ (S := 3 * s.lam ^ c) (by linarith) (by linarith)
  have hH : C * (3 * s.lam ^ c) * (2 * (3 * s.lam ^ c) / s.w109547 (c + 1)) ≤ s.lam ^ (3 * c + 2) := by
    rw [Sc.w109547, inv_pow, div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hl hX, show C * (3 * s.lam ^ c) *
      (2 * (3 * s.lam ^ c) * s.lam ^ (c + 1)) = 18 * C * s.lam ^ (3 * c + 1) by ring,
      show s.lam ^ (3 * c + 2) = s.lam * s.lam ^ (3 * c + 1) by ring]
  have w846345 : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨y', z', w738747, w833574, fin, w370625, hD.trans (by linarith), (hM f w085608 fun T => (fs T).trans
    (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ2 3])).mono le_rfl fun p hp => ?_⟩
  obtain ⟨e1, e2⟩ := hf p.1
  have w004267 := (mul_le_mul_of_nonneg_right (show 8 * (3 * s.lam ^ c) ≤ s.lam ^ (c + 1) by
    rw [pow_succ]; nlinarith) (w085608 p.1)).trans hp
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero).1 (e1.trans w004267),
    by nlinarith [dist_nonneg (x := y') (y := z'), dist_nonneg (x := A.w420401 p.1 y') (y := A.w420401
      p.1 z')]⟩
theorem w508889 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.w109547 c ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => dist (A.w420401 p.1 w) (A.w420401 p.1 y ⊞₂ A.w420401 p.1 z)
        ≤ s.w109547 c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [w720832 hA h₀ c, w709851 9 c] with s hs ⟨hδ, w004267, h1⟩ y z R R' B B' hy hz hR hR'
    hB hB'
  obtain ⟨y', z', w738747, w833574, fin, w370625, hD, hM⟩ := hs y z R R' B B' hy hz hR hR' hB hB'
  have m : |(y' ⊞₂ z').v463997| ≤ 4 * s.w109547 (c + 1) := by
    rw [w560912.w115079]
    linarith [abs_add_le y'.v463997 z'.v463997, (w473092 (w280452 A) y' hy.mean).2,
      (w473092 (w280452 A) z' hz.mean).2]
  have sh : dist (y' ⊞₂ z').w219048 (y' ⊞₂ z') ≤ 4 * s.w109547 (c + 1) :=
    ((w560912.w287306 (w280452 A) _ _).trans (abs_neg _)).le.trans m
  refine ⟨_, (IsRat.w219048 hA fin w370625).mono (by linarith) hD, ?_, hM.mono (by linarith) fun p hp => ?_⟩
  · linarith [dist_triangle (y' ⊞₂ z').w219048 (y' ⊞₂ z') (y ⊞₂ z), w933315 y' z' y z]
  · refine (dist_triangle4 _ (A.w420401 p.1 (y' ⊞₂ z')) (A.w420401 p.1 y' ⊞₂ A.w420401 p.1 z') _).trans ?_
    linarith [hp.1, (w586893 p.1 _ _).trans sh, (w933315 _ _ _ _).trans
      (add_le_add ((w586893 p.1 _ _).trans w738747) ((w586893 p.1 _ _).trans w833574))]
private theorem w982541 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧
      dist w (w502595 u N) ≤ N * s.w109547 (2 * c + 1) ∧
      w953472 (N * s.w109547 (2 * c + 1)) fun p : w353565 C₀ s.J =>
        dist (A.w420401 p.1 w) (w502595 (fun i => A.w420401 p.1 (u i)) N) ≤ N * s.w109547 (2 * c + 1) := by
  obtain ⟨C', hC'⟩ := w508889 hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', w194841 2, w687751 4 c, w687751 2 (c + C'), w163605 1] with s hs hl w984489 hJ2 hJ1
    u N R B hu hN hR hB
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have w846345 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  induction N with
  | zero =>
    refine ⟨0, (by simpa using IsRat.v665726 hA), (by simp [w502595]),
      w953472.v586705 (by simp) fun p => ?_⟩
    simp only [w502595, Nat.cast_zero, zero_mul]
    exact ((w194888 p.1 0).2.trans (dist_self _)).le
  | succ n ih =>
    have hn' : (n : ℝ) + 1 ≤ s.lam ^ c := by exact_mod_cast hN
    obtain ⟨w, hw, w080424, w383109⟩ := ih (fun i hi => hu i (by omega)) (by linarith)
    have hu' := hu n (by omega)
    have w221876 : 0 ≤ R := hu'.range.v827238 (w280452 A)
    have hB0 : 0 ≤ B := (d.w285291 hu'.fin).trans hu'.ht
    obtain ⟨w', hw', w550306, w429097⟩ := hs w (u n) _ R _ B hw hu'
      (by rw [pow_succ, two_mul, pow_add, mul_assoc]; gcongr <;>
        linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)])
      (hR.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (calc (n : ℝ) * (B + s.lam ^ C')
            ≤ s.lam ^ c * (2 * s.J ^ 2 + s.lam ^ C') := by gcongr; linarith
        _ ≤ s.J ^ 3 := by
          linarith [pow_add s.lam c C', mul_le_mul_of_nonneg_right w984489 (sq_nonneg s.J)])
      (by linarith [mul_le_mul_of_nonneg_right (show 2 ≤ s.J by linarith) (sq_nonneg s.J)])
    refine ⟨w', hw'.mono (by push_cast; linarith) (by push_cast; linarith), ?_,
      (w429097.v873474 w383109).mono (by push_cast; linarith) fun p hp => ?_⟩ <;>
      simp only [w502595] <;> push_cast
    · linarith [w405602 w550306 w080424]
    · linarith [w405602 hp.1 hp.2]
theorem w298244 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (w114542 u N) ≤ s.w109547 c ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => dist (A.w420401 p.1 w) (w114542 (fun i => A.w420401 p.1 (u i)) N) ≤
        s.w109547 c := by
  obtain ⟨C', hC'⟩ := w982541 hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [hC', w665127 1 c c, w705811] with s hs hti ⟨_, _, hpos, anti⟩ u N R B hN hu w238911
    hR hB
  obtain ⟨w, hw, w080424, w383109⟩ := hs u N R B hu w238911 hR hB
  have e : ((N : ℝ≥0)⁻¹ : ℝ≥0) * (N : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne'
  have sc : ∀ x : ℝ, x ≤ N * s.w109547 (2 * c + 1) → ((N : ℝ≥0)⁻¹ : ℝ≥0) * x ≤ s.w109547 c := fun x hx =>
    (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (by rw [← mul_assoc, e, one_mul]; exact anti (by omega))
  refine ⟨_, (hw.smul hA (N : ℝ≥0)⁻¹).mono (by rw [← mul_assoc, e, one_mul])
    (by rw [← mul_assoc, e, one_mul]), (w903466.v039638 _ _ _).trans_le (sc _ w080424),
    w383109.mono (by rw [two_mul]; nlinarith [hpos (c + c + 1)]) fun p hp => ?_⟩
  rw [v746865.w817772]
  exact (w903466.v039638 _ _ _).trans_le (sc _ hp)
theorem w052452 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B →
    IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    w953472 (s.w109547 c) fun p : w353565 C₀ s.J => dist y z ≤ dist (A.w420401 p.1 y) (A.w420401 p.1 z) + s.w109547 c := by
  filter_upwards [w720832 hA h₀ c, w709851 9 c] with s hs ⟨hδ, w004267, _⟩ y z R B hy hz hR hB
  obtain ⟨y', z', w738747, w833574, -, -, -, hM⟩ := hs y z R R B B hy hz hR hR hB hB
  refine hM.mono (by linarith) fun p hp => ?_
  linarith [hp.2, dist_triangle4 y y' z' z, dist_comm y y', dist_comm z z', w586893 p.1 y' y,
    w586893 p.1 z z', dist_triangle4 (A.w420401 p.1 y') (A.w420401 p.1 y) (A.w420401 p.1 z) (A.w420401 p.1 z')]
theorem w396236 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ {k : ℕ} (E : v746865.w494126 A k), (E.w492462 : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.w492462) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    w953472 (s.w109547 c) fun p : w353565 C₀ s.J => ∀ E' : w904492.v999155 (A.res p.1).M k, E.w540751 p.1 E' →
      ∀ x : ℤ × ℤ, E'.w932892 (x.1, x.2) →
      dist (A.w420401 p.1 (E.v892529 (v385319 x))) (E'.v892529 (x.1, x.2)) ≤ s.w109547 c := by
  filter_upwards [w927124 h₀ (c + 1) c, w194841 4, w687751 4 c, w687751 (4 * C) (4 * c), w163605 2,
    w705811] with s hM hl w513829 hJC hJ2 ⟨_, _, hti, _⟩ k E hR w463900 hD
  obtain ⟨w336717, e0, w410163, w485201⟩ := hA.goodReduction E
  have hC := hA.nonneg
  refine (hM w336717 e0 fun T => (w410163 T).trans ?_).mono le_rfl fun p hp E' w745764 x hx =>
    (pow_le_pow_iff_left₀ dist_nonneg (hti c).le two_ne_zero).1
      (((w485201 p.1 E' w745764).2 x hx).trans (le_trans ?_ hp))
  · have h1 : C * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c :=
      (mul_le_mul_of_nonneg_left w463900 (by positivity)).trans (by gcongr)
    have := mul_le_mul_of_nonneg_left (add_le_add hD h1) (by positivity : 0 ≤ 2 * (E.w492462 : ℝ))
    have := mul_le_mul_of_nonneg_right (show 2 * (E.w492462 : ℝ) ≤ 2 * s.lam ^ c by linarith)
      (by positivity : 0 ≤ s.J ^ 4 + C * (s.lam ^ c) ^ 2 * s.lam ^ c)
    have := mul_le_mul_of_nonneg_right w513829 (by positivity : 0 ≤ s.J ^ 4)
    have := mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ s.J ^ 5)
    have := le_self_pow₀ (n := 5) (by linarith : 1 ≤ s.J) (by norm_num)
    linarith [show C * (s.lam ^ c) ^ 2 * s.lam ^ c * s.lam ^ c = C * s.lam ^ (4 * c) by ring,
      show s.J ^ 6 = s.J ^ 5 * s.J by ring]
  · refine mul_le_mul_of_nonneg_right ?_ (e0 _)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)]
end w357961.w080701
