module
public import P.M25581
public import P.M52607
import P.M42158
import P.M94734
import P.M85479
public import P.M50171
public import P.M59325
public import P.M59837
public import P.M45709
public import P.M48670

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466 v155653
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w439130.w181769.w175397 (a c : ℕ) (ha : 1 ≤ a)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : a + 1 ≤ w439130.w181769.v080436.al) (w297025 : c + 1 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : w852595 s n C₀ j) (G : A.M.F), w439130.w181769.v010282 d 𝒮 B G ((w439130.w181769.w485201 s) a) (s.lam ^ c) → dist G (w831599 B.Y G) ≤ 3 * (w439130.w181769.w485201 s) a := by
  filter_upwards [w439130.w181769.w052452 hA h₀ 1 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w742222 n (le_trans (by norm_num) h₀),
    w439130.w181769.w600892,
    w439130.w181769.w759494 h₀,
    w439130.w181769.w639933 1 a (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w705811,
    w439130.w181769.w028810 4 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 2 1 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 1 c (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num))] with s hd w104601 hat hP w109547 w485201 ht hl w513829 hJ₁ 𝒮 j hj B G hG
  clear w191378 w297025
  have size : s.v929462 n C₀ ≤ s.v115716 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have w405995 : w369767 B.Y := (w250976.1 (B.w405995 (s.w361384 ..) (s.w361384 ..))).2.1
  have w956481 := w104601 _ B.Y size w405995
  refine w200806 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.w907751 j hj.le).eqv) w956481.1 g
  rw [show w205776 g (w136914 B.Y) = w136914 (w205776 g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have w165262 : (w439130.w181769.w485201 s) a ≤ 1 / 4 := (w485201.2.1 ha).trans (by rw [w439130.w181769.w485201, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.v873474 hG.lift).v873474 read).w284972 (by linarith) hP
  obtain ⟨E, hE⟩ := hat w956481 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.w420401 p.1 (g • G)) (A.w420401 p.1 G) ((𝒮 p).v133105 ((𝒮 p).T.G j E))]
omit hA in
private theorem _root_.w439130.w181769.w112552
    [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (r : ℕ) (z : Fin (s.w253057 C₀ + 1) → A.M.F)
    (err : w353565 C₀ s.J → (Fin (2 * r) → Fin (s.w253057 C₀ + 1)) → ℝ), (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 →
    (∀ i, w322661 (z i) (s.w456816 16) (r * s.w456816 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.w456816 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (w748927 ℚ ∘ σ) ∧
      w225675 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ 0) ^ 2 -
        (𝔼 i, w530770 (z i) (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ (w748927 ℚ i))) ≤ 1 ∧
      w953472 (s.w109547 1) fun p => err p σ ≤ 1 ∧ Function.Injective (w748927 (w637941 p.1) ∘ σ) ∧
        ∀ v, w748927 (w637941 p.1) (σ v) ≠ 0 := by
  filter_upwards [w439130.w181769.w901658 h₀,
    w439130.w181769.w194841 11 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w759494 h₀,
    w439130.w181769.w705811] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.w456816 16 := by rw [← NNReal.coe_pos, w314219 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (w748927 ℚ : Fin (s.w253057 C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have w484530 : 5 * r * (s.w456816 16 : ℝ) ^ 2 ≤ 5 * s.w109547 12 :=
    calc 5 * r * (s.w456816 16 : ℝ) ^ 2 = 5 * (s.w456816 16 * (r * s.w456816 16)) := by ring
      _ ≤ 5 * (s.w456816 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.w109547 12 := by rw [w314219 l₀.le, w625936 l₀ 12 4]
  have w800454 := (w417896 A.mass pos (w632234 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans w484530
  have low : ∀ σ, -s.lam ^ 8 ≤ w225675 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ 0) ^ 2 -
      (𝔼 i, w530770 (z i) (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ (w748927 ℚ i))) +
      w180564 A.mass (w748927 ℚ) (s.w456816 16) r z σ := fun σ => by
    have : (𝔼 i, w530770 (z i) (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ (w748927 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (w248048 _ _)).trans
        (mul_le_mul (((hz i).2.w847700 A.mass).1.trans hr) (((w498170 A.mass σ _).w847700 A.mass).1.trans hr)
          (w603083 _) (by positivity))
    linarith [w624974 A.mass (ν := w748927 ℚ) (ϑ := s.w456816 16) (z := z) σ,
      sq_nonneg (w225675 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ 0))]
  have mean : ∀ p : w353565 C₀ s.J, (𝔼 σ, (err p σ + 2 * w798795 (w748927 (w637941 p.1)) σ)) ≤ 6 * s.w109547 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have w939314 : (𝔼 σ : Fin (2 * r) → Fin (s.w253057 C₀ + 1), w798795 (w748927 (w637941 p.1)) σ) ≤ _ :=
      w707761 (w419716 (K := w637941 p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.w109547 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.w109547 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.w109547; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans w484530, w939314.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := w953472.w171364 _ (fun σ p => err p σ + 2 * w798795 (w748927 (w637941 p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (w297544 σ))) w800454 (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (w953472.v586705 le_rfl mean)
  have t₁ : s.w109547 12 * s.lam ^ 11 = s.w109547 1 := w625936 l₀ 1 11
  have t₂ : s.w109547 1 * s.lam = 1 := by rw [Sc.w109547, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.w109547 12 ≤ s.w109547 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.w109547 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.w109547 12 + (5 * s.w109547 12 + s.lam ^ 8) / s.lam ^ 11) / s.w109547 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.w109547 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : w953472 (s.w109547 1) fun p => err p σ ≤ 1 ∧ Function.Injective (w748927 (w637941 p.1) ∘ σ) ∧
      ∀ v, w748927 (w637941 p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [w297544 (ν := w748927 (w637941 p.1)) σ], w791526 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.w284972 (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [w624974 A.mass (ν := w748927 ℚ) (ϑ := s.w456816 16) (z := z) σ]
omit hA in
private theorem _root_.w439130.w181769.w820343 (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w191378 : 2 * a' + 3 ≤ w439130.w181769.v080436.al) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : w852595 s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), w439130.w181769.v010282 d 𝒮 B G ς D' → w439130.w181769.v750023 d 𝒮 B y R D ε →
    w439130.w181769.v493898 d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → w225675 y ≤ 2 * (w439130.w181769.v594492 s) * s.lam → (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : w353565 C₀ s.J → (Fin (2 * r) → Fin (s.w253057 C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.w456816 16 : ℝ) ^ 2) ∧ w953472 (ε + ς + s.w109547 16) fun p =>
        w032032 (u p) (R + 2 * s.lam * (w439130.w181769.v594492 s)) ∧
        w681938 (𝒮 p).T j (ε * s.lam + (w439130.w181769.w485201 s) a' * s.lam) (w963006 B.X (w831599 B.X (u p))) ∧
        ∀ σ, Function.Injective (w748927 (w637941 p.1) ∘ σ) →
          dist (w784210 (A.res p.1).mass (w748927 _) (s.w456816 16) r (fun i => B.g (i + 1) • A.w420401 p.1 z₀) σ 0)
            ((𝒮 p).v133105 (u p)) ≤ √(err p σ) + (ε * s.lam + w999028 (w439130.w181769.v066965 s) s.lam * ς + 3 * s.w109547 16) + 1 := by
  classical
  filter_upwards [w439130.w181769.w371382 n h₀ a' (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w028810 3 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 0 (w439130.w181769.w056155 (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear w191378
  obtain ⟨w757149, card, good⟩ := (hy.shadow.v873474 hG.lift).v873474 hz.red
  have one : ∀ p : w353565 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.w253057 C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.w456816 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ w757149 →
        w032032 u (R + 2 * s.lam * (w439130.w181769.v594492 s)) ∧ w681938 (𝒮 p).T j (ε * s.lam + (w439130.w181769.w485201 s) a' * s.lam) (w963006 B.X (w831599 B.X u)) ∧
        ∀ σ, Function.Injective (w748927 (w637941 p.1) ∘ σ) →
          dist (w784210 (A.res p.1).mass (w748927 _) (s.w456816 16) r (fun i => B.g (i + 1) • A.w420401 p.1 z₀) σ 0)
            ((𝒮 p).v133105 u) ≤ √(err σ) + (ε * s.lam + w999028 (w439130.w181769.v066965 s) s.lam * ς + 3 * s.w109547 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ w757149
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, w305471⟩, lift⟩, red⟩ := good p hp
    have size : w225675 (yo B.X) ≤ (w439130.w181769.v594492 s) ^ 2 * s.lam := by
      have h₁ := w572884 ((𝒮 p).v133105 (yo B.X)) (A.w420401 p.1 y)
      rw [((𝒮 p).w839020 _).2, (w194888 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * (w439130.w181769.v594492 s) + ε) * s.lam ≤ (w439130.w181769.v594492 s) ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + w999028 (w439130.w181769.v066965 s) s.lam * ς + 3 * s.w109547 16) r (A.w420401 p.1 z₀) sh range size hz.low hr
      ((w570184 p.1).2 hz.w484530) fun E hE => by
        have box := w933315 (A.w420401 p.1 y) (w999028 (w439130.w181769.v066965 s) s.lam • A.w420401 p.1 G) ((𝒮 p).v133105 (yo B.X))
          (w999028 (w439130.w181769.v066965 s) s.lam • (𝒮 p).v133105 ((𝒮 p).T.G j E))
        rw [w903466.v039638] at box
        rw [(𝒮 p).w046540, (𝒮 p).w460046]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (w999028 (w439130.w181769.v066965 s) s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, w757149, card, e₂⟩
private theorem _root_.w439130.w181769.w898669 (a c : ℕ) (ha : 1 ≤ a)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : a + 1 ≤ w439130.w181769.v080436.al) (w297025 : c + 1 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : w852595 s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), w439130.w181769.v010282 d 𝒮 B G ((w439130.w181769.w485201 s) a) (s.lam ^ c) →
    w439130.w181769.v750023 d 𝒮 B y R D ε → w439130.w181769.v493898 d C₀ s y G R D' r z₀ → w225675 y ≤ 2 * (w439130.w181769.v594492 s) * s.lam → w225675 u ≤ s.lam ^ 4 →
    u.v463997 = z₀.v463997 → w530770 z₀ (w831599 B.Y G) ≤ w530770 u (w831599 B.Y G) → dist y' (w831599 B.X u.w219048) ≤ s.w109547 16 →
    Ψ ≤ w225675 z₀ ^ 2 - w225675 u ^ 2 + 2 → w225675 y' ^ 2 ≤ w225675 y ^ 2 - Ψ + 40 * (w439130.w181769.w485201 s) a * s.lam ^ 2 := by
  filter_upwards [w439130.w181769.w175397 (n := n) hA h₀ a c ha (w439130.w181769.v836415 (by intro _ _; omega)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w028810 3 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 140 1 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194841 10 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w825825 a (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w705811]
    with s w474631 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos w305471 hΨ
  clear w191378 w297025
  have l₀ : 0 < s.lam := by linarith
  have ϱ := w439130.w181769.w521046 l₀.le (by linarith)
  have t₁ : s.w109547 1 * s.lam = 1 := by rw [Sc.w109547, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.w109547 2 * s.lam = s.w109547 1 := by simpa using w625936 l₀ 1 1
  have t₃ : s.w109547 3 * s.lam = s.w109547 2 := by simpa using w625936 l₀ 2 1
  have t₄ : s.w109547 16 ≤ s.w109547 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.w109547 16 * s.lam ^ 4 ≤ s.w109547 1 := (w625936 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have w142315 := anti.2.2.1 16
  have w268863 : 10 * s.w109547 1 ≤ 1 := by nlinarith
  have w484530 : 3 * s.w109547 16 ≤ s.w109547 2 := by nlinarith
  have w043592 : w225675 G ≤ (w439130.w181769.v594492 s) + 1 := (hG.rat.range.w847700 A.mass).1
  have total : w225675 y + w999028 (w439130.w181769.v066965 s) s.lam * w225675 G + 1 ≤ 7 * (w439130.w181769.v594492 s) * s.lam := by
    have := mul_le_mul ϱ w043592 (w603083 G) (by positivity)
    nlinarith
  have w250974 := w102475 B (s.w361384 ..) (s.w361384 ..) hy.rat.mean hG.rat.mean hy.w194650 (w474631 𝒮 j hj B G hG)
    hG.off (hz.w305471.trans w484530) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.w109547 2 * (7 * (w439130.w181769.v594492 s) * s.lam) ≤ 1 :=
    calc 20 * s.w109547 2 * (7 * (w439130.w181769.v594492 s) * s.lam) = s.w109547 2 * s.lam * (140 * (w439130.w181769.v594492 s) ^ 1) := by ring
      _ ≤ s.w109547 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (w999028 (w439130.w181769.v066965 s) s.lam : ℝ) ^ 2 * (3 * (w439130.w181769.w485201 s) a) ^ 2 ≤ 36 * (w439130.w181769.w485201 s) a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (w999028 (w439130.w181769.v066965 s) s.lam : ℝ) ^ 2 * (9 * (w439130.w181769.w485201 s) a * (w439130.w181769.w485201 s) a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * (w439130.w181769.w485201 s) a * 1) := by gcongr; exact anti.2.1 (Nat.zero_le a)
      _ = 36 * (w439130.w181769.w485201 s) a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ (w439130.w181769.w485201 s) a * s.lam ^ 2 := by nlinarith
  have close : w225675 y' ≤ w225675 (w831599 B.X u) + 3 * s.w109547 16 := by
    have h₁ := (w646289 B.X u.w219048 u).trans_eq (w979750 u)
    rw [mean] at h₁
    linarith [w572884 y' (w831599 B.X u.w219048), w572884 (w831599 B.X u.w219048) (w831599 B.X u), hz.mean]
  have short : w225675 (w831599 B.X u) ≤ s.lam ^ 4 := (w336074 (w140289 B.X).1 (w140289 B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (w603083 _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short w142315.le
  have e₆ : s.w109547 16 * s.w109547 16 ≤ s.w109547 1 * s.w109547 1 :=
    mul_self_le_mul_self w142315.le (anti.2.2.2 (by norm_num))
  have e₇ : s.w109547 1 * (10 * s.w109547 1) ≤ s.w109547 1 * 1 := by gcongr
  linarith
theorem _root_.w439130.w181769.w744846 (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : 2 * a' + 3 ≤ w439130.w181769.v080436.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ w439130.w181769.v080436.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : w852595 s n C₀ j) (G y : A.M.F) (R D ε : ℝ), w439130.w181769.v010282 d 𝒮 B G ((w439130.w181769.w485201 s) a) (s.lam ^ c) → w439130.w181769.v750023 d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → w225675 y ≤ 2 * (w439130.w181769.v594492 s) * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ w439130.w181769.v750023 d 𝒮 B y' (R + 4 * s.lam * (w439130.w181769.v594492 s)) (D + s.lam ^ C') (ε + (w439130.w181769.w485201 s) a') ∧
      w225675 y' ^ 2 ≤ w225675 y ^ 2 - Ψ + (w439130.w181769.w485201 s) a' * s.lam ^ 2 ∧ w439130.w181769.w492574 B y G ((w439130.w181769.w485201 s) a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c w297025 => ?_⟩
  obtain ⟨C₁, w382823, label⟩ := w439130.w181769.w320457 hA h₀ c (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w104022, proj⟩ := w439130.w181769.w625418 (n := n) hA h₀ 16 (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label,
    proj,
    w439130.w181769.w820343 (d := d) (n := n) h₀ a' (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w112552 (A := A) h₀,
    w439130.w181769.w823862 hA h₀,
    w439130.w181769.w898669 (n := n) hA h₀ (a' + 1) c (by omega) (w439130.w181769.v836415 (by intro _ _; omega)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w901658 h₀,
    w439130.w181769.w028810 2 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 4 1 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194841 10 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w687751 3 (C₁ + 42) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811,
    w439130.w181769.w739528 40 0 a' (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w825825 (a' + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w639933 4 (a' + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))]
    with s label proj w323267 nodes w084097 drop sizes ht hl hl' w513829 hJ' anti w485201 one w109547
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  clear w191378 w297025 w382823 w104022
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have w857491 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.w456816 16 := by rw [← NNReal.coe_pos, w314219 l₀.le]; exact anti.2.2.1 16
  have w268863 : ∀ k, 1 ≤ k → s.w109547 k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.w109547, pow_one, one_div]; gcongr)
  have w272175 := w268863 16 (by norm_num)
  have lt : 20 ≤ s.lam * (w439130.w181769.v594492 s) := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at w485201 hl
  have w056603 := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.w456816 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * (w439130.w181769.v594492 s)) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, w857491 (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := w323267 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (w840213 _).2 hz.w484530) e₀ e₁
  have c₁ := w857491 (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := w857491 (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := w084097 r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.w484530 hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := w627883 (W := A.tow058570) (w748927 ℚ) (s.w456816 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := w784210 A.mass (w748927 ℚ) (s.w456816 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).v463997 = z₀.v463997 := w592073 A.mass pos inj z₀ hz.w484530 (fun i a => A.w610832 _ _ _) 0
  have small : |(ξ 0).v463997| ≤ 2 * s.w109547 16 := mean ▸ hz.mean
  have range : w032032 (ξ 0) (r * s.w456816 16) := w498170 A.mass σ 0
  obtain ⟨y', rat, w305471, lift⟩ := proj 𝒮 B.X (ξ 0).w219048 _ _ uo ⟨_, w542097 _ _⟩ (IsRat.w219048 hA fin range)
    (by linarith [w857491 (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.w253057 C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (w748927 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, w857491 (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), w857491 (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (v767560.w655158 ((w140289 B.X).1.w014900 (w140289 B.X).2) y' (w348128 B.X _)).trans
      (w305471.trans (anti.2.2.2 (by norm_num)))
  ·
    have w405995 : w369767 B.X := (w250976.1 (B.w405995 (s.w361384 ..) (s.w361384 ..))).1
    refine (((shadow.v873474 good).v873474 red).v873474 lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (w621449 w405995 (w348128 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.w831599 B.X).mono (by linarith)
    have d₁ := (w586893 p.1 (ξ 0).w219048 (ξ 0)).trans_eq (w979750 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have w451989 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have w742736 := mul_le_mul_of_nonneg_right (w439130.w181769.w521046 l₀.le (by linarith)) w056603.le
    have w154343 := mul_le_mul_of_nonneg_right w485201 l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [w268863 21 (by norm_num)]
  ·
    have product : w530770 z₀ (w831599 B.Y G) ≤ w530770 (ξ 0) (w831599 B.Y G) :=
      w537885 A.mass pos inj z₀ _ hz.w484530 (fun i a => by
        rw [w814567, ← w446982 (B.g (i + 1)) (w560912.v777704 (z₀.step a)), w348128 B.Y G _ (B.w188252 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.w847700 A.mass).1.trans hr') mean product
      w305471 (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right w485201 (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.v873474 red).v873474 hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have w312980 : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, w857491 (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := w245455 p.1 w312980 (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.w420401 p.1 z₀) (A.w420401 p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.w420401 p.1 z₀)]
    linarith [w268863 21 (by norm_num)]
end w357961.w080701
