module
public import P.M92251
public import P.M53961
public import P.M11071
public import P.M61145
public import P.M52114
public import P.M68071
public import P.M17797
public import P.M07926
public import P.M94734
public import P.M47207
public import P.M77331
public import P.M41177

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {w886607 : w911996 D} {n : ℕ}
  {w651553 w479881 : w131897 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset v642603}
  {G : Subgroup w328301} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η w009972 ζ : ℝ}

namespace w899262

theorem w553859 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, f i ≤ B) :
    𝔼 i, f i ≤ B := by
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Finset.univ_nonempty.card_pos)]
  calc ∑ i, f i ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = B * (Finset.univ : Finset ι).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem w188642 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  refine abs_le.2 ⟨?_, w553859 f B fun i => (abs_le.1 (h i)).2⟩
  have := w553859 (fun i => -f i) B fun i => by have := (abs_le.1 (h i)).1; linarith
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem w021543 (s : OnePoint (w702044 p)) (z : W.M.F) (w : w250134 p W.M) : |w628217.v748064 s z w| ≤ w225675 z * w225675 w := by
  have a := w628217.w887848 w s z 0
  have b := w628217.w887848 w s 0 z
  have hz : dist z (0 : W.M.F) = w225675 z := by
    rw [dist_comm]; simpa using w809199 (0 : W.M.F) z
  rw [w628217.w831344, sub_zero, hz] at a
  rw [w628217.w831344, zero_sub, dist_comm, hz] at b
  exact abs_le.2 ⟨by linarith, a⟩

end w899262

open w899262

namespace w914889

variable (F : w914889 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η w009972 ζ)
include F

theorem w010137 : w849085 n om :=
  w883580.Cone.w329844.w650086 F.hyps.w321324 (by
    have h1 := F.hyps.w917391
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.w126749; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))

theorem w648580 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) (w148024 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) (s : OnePoint (ZMod p)) :
    w225675 (w372404 w886607 n a c w651553 w479881 s) ≤ 6 * M ^ 2 :=
  w669070 w886607 F.hw F.hM F.hn F.hnp ha hc ha4 w148024 (w418397 F.w405995 s).1

theorem w044882 (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (w571447 t lam e om n i μ : ℝ) ≤ 4 * M ∧
      (w970840 t lam e om n i μ : ℝ) ≤ 4 * M ∧ (w302485 t lam e om n i μ : ℝ) ≤ 4 * M := by
  have h := w162517 F.hyps i μ
  have h1 := F.hSM; have h2 := F.hn; have h3 := F.hM
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩

theorem w508534 : w225675 (w753808 w886607 n om w651553 w479881) ≤ 6 * M ^ 2 := by
  have hb : ∀ i μ, (om i μ : ℝ) ≤ 4 * M := fun i μ => by
    have := F.hyps.w856438 i μ; linarith [F.hSM, F.hM]
  exact w669070 w886607 F.hw F.hM F.hn F.hnp F.w010137 F.w010137 hb hb F.w405995

theorem w266042 : w225675 (w457746 W I₀) = w225675 (w851296 W (w886509 I₀)) := by
  have h1 := (w222774 (W := W) I₀).2
  have h2 := w761826 (W := W) (w063112.w977788 I₀)
  exact (sq_eq_sq₀ (w603083 _) (w603083 _)).1 (h1.trans h2.symm)

theorem w215590 (v : ℤ) (g : w328301) :
    w225675 (t.toNNReal • ((w753808 w886607 n om w651553 w479881 ⊞₂ w851296 W (w932078 Y N' v)) ⊞₂
      (1 / 2 + e.toNNReal) • (g • w457746 W I₀))) ≤ 8 * t * M ^ 2 := by
  have w846707 : 0 ≤ t := F.hyps.w162176.le
  rw [w889675, Real.coe_toNNReal _ w846707]
  have h1 := w357961.w080701.v155653.w342624 (w753808 w886607 n om w651553 w479881 ⊞₂ w851296 W (w932078 Y N' v))
    ((1 / 2 + e.toNNReal) • (g • w457746 W I₀))
  have h2 := w357961.w080701.v155653.w342624 (w753808 w886607 n om w651553 w479881) (w851296 W (w932078 Y N' v))
  rw [w889675, w159237.w575867, F.w266042] at h1
  have h3 := F.w508534
  have h4 := F.w204204 v
  have h5 := F.w343787
  have hM := F.hM
  have hθ : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) ≤ 3 / 4 := by
    have := F.hyps.w174030
    push_cast
    rw [Real.coe_toNNReal']
    have : max e 0 ≤ 1 / 4 := max_le this (by norm_num)
    linarith
  have w965683 : (0 : ℝ) ≤ ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT : 0 ≤ w225675 (w851296 W (w886509 I₀)) := w603083 _
  have w728137 : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) * w225675 (w851296 W (w886509 I₀)) ≤ M := by
    nlinarith
  have w432643 : M ≤ M ^ 2 := by nlinarith
  have : w225675 ((w753808 w886607 n om w651553 w479881 ⊞₂ w851296 W (w932078 Y N' v)) ⊞₂
      (1 / 2 + e.toNNReal) • (g • w457746 W I₀)) ≤ 8 * M ^ 2 := by linarith
  nlinarith

theorem w771653 : w225675 F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.w390840 ((0 : ZMod p) : OnePoint (ZMod p))
  have h1 := w628217.w528274 F.T.β.η (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)))
  have h2 := w357961.w080701.v155653.w572884
    (F.T.β.η.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
    (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 ((0 : ZMod p) : OnePoint (ZMod p)))
  have hst := w585337 F.hyps
  have h3 := F.w648580 hst.1 hst.2.1 (fun i μ => (F.w044882 i μ).1) (fun i μ => (F.w044882 i μ).2.1)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have hε : ε₁ ≤ 1 := by
    have := F.w553653; have := F.hδ1; have := F.hη; have := F.w604525; linarith
  have hM := F.hM
  have w432643 : 1 ≤ M ^ 2 := by nlinarith
  rw [h1] at h2
  linarith

theorem w189124 (s : OnePoint (ZMod p)) :
    w225675 (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881 s) ≤ 6 * t * M ^ 2 := by
  have w846707 : 0 ≤ t := F.hyps.w162176.le
  have hst := w585337 F.hyps
  have h := F.w648580 hst.2.2.1 hst.2.2.2 (fun i μ => (F.w044882 i μ).2.2.1)
    (fun i μ => (F.w044882 i μ).2.2.2) s
  rw [w889675, Real.coe_toNNReal _ w846707]
  nlinarith

theorem w548876 (s : OnePoint (w702044 p)) (w : w250134 p W.M) :
    |w064874 w886607 n w651553 w479881 t lam e om F.T.β.η s w| ≤ 13 * t * M ^ 2 * w225675 w := by
  have w846707 : 0 ≤ t := F.hyps.w162176.le
  unfold w064874
  have h1 := w021543 s (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881
    (Function.invFun (v343061 (K := w702044 p) p) s)) w
  have h2 := F.w189124 (Function.invFun (v343061 (K := w702044 p) p) s)
  have h3 := w248048 F.T.β.η w
  have h4 := F.w771653
  have hw := w603083 w
  have h5 : w225675 (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881
      (Function.invFun (v343061 (K := w702044 p) p) s)) * w225675 w ≤ 6 * t * M ^ 2 * w225675 w :=
    mul_le_mul_of_nonneg_right h2 hw
  have w911673 : |t * w530770 F.T.β.η w| ≤ 7 * t * M ^ 2 * w225675 w := by
    rw [abs_mul, abs_of_nonneg w846707]
    calc t * |w530770 F.T.β.η w| ≤ t * (w225675 F.T.β.η * w225675 w) := mul_le_mul_of_nonneg_left h3 w846707
      _ ≤ t * (7 * M ^ 2 * w225675 w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hw) w846707
      _ = 7 * t * M ^ 2 * w225675 w := by ring
  calc _ ≤ |w628217.v748064 s (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881
        (Function.invFun (v343061 (K := w702044 p) p) s)) w| + |t * w530770 F.T.β.η w| := abs_sub _ _
    _ ≤ 13 * t * M ^ 2 * w225675 w := by linarith

end w914889

theorem w411552 (F : w914889 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η w009972 ζ)
    (θ : (Bool × Fin H') × G) : w225675 (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G θ) ≤ 8 * t * M ^ 2 := by
  unfold w733407
  exact F.w215590 _ _

theorem w352084 (F : w914889 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η w009972 ζ)
    (s : OnePoint (w702044 p)) (w w' : w250134 p W.M) :
    w064874 w886607 n w651553 w479881 t lam e om F.T.β.η s w - w064874 w886607 n w651553 w479881 t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold w064874
  have w846707 : 0 ≤ t := F.hyps.w162176.le
  have h1 := w628217.w168996 w w' s (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881
    (Function.invFun (v343061 (K := w702044 p) p) s))
  have h2 := F.w189124 (Function.invFun (v343061 (K := w702044 p) p) s)
  have h3 := w000746 F.T.β.η w' w
  have h4 := F.w771653
  have hd : 0 ≤ dist w w' := dist_nonneg
  rw [dist_comm] at h3
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  have w911673 : t * (w225675 F.T.β.η * dist w w') ≤ t * (7 * M ^ 2 * dist w w') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hd) w846707
  have h7 : t * (w530770 F.T.β.η w' - w530770 F.T.β.η w) ≤ t * (w225675 F.T.β.η * dist w w') :=
    mul_le_mul_of_nonneg_left h3 w846707
  nlinarith

open Classical in
theorem w111893 [NeZero H'] (F : w914889 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η w009972 ζ)
    (w : w250134 p W.M) (hw : w225675 w ≤ k * (8 * t * M ^ 2)) (A' : Set (OnePoint (w702044 p)))
    (hA' : A' ⊆ w739813 p H' k) :
    (𝔼 θ : (Bool × Fin H') × G, if w102199 p Y H' G θ ∈ A' then
        w628217.v748064 (w102199 p Y H' G θ) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G θ) w -
          w064874 w886607 n w651553 w479881 t lam e om F.T.β.η (w102199 p Y H' G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have w846707 : 0 ≤ t := F.hyps.w162176.le
  have hM := F.hM
  have hwn := w603083 w
  set f : ℤ → ℝ := fun v => if v343061 (K := w702044 p) p (((v : ZMod p) : OnePoint (ZMod p))) ∈ A' then
      w933820 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (w753808 w886607 n om w651553 w479881 ⊞₂ w851296 W (w932078 Y N' v)) -
        w064874 w886607 n w651553 w479881 t lam e om F.T.β.η (v343061 (K := w702044 p) p ((v : ZMod p) : OnePoint (ZMod p))) w
      else 0 with hf
  have w850081 : (𝔼 θ : (Bool × Fin H') × G, if w102199 p Y H' G θ ∈ A' then
        w628217.v748064 (w102199 p Y H' G θ) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G θ) w -
          w064874 w886607 n w651553 w479881 t lam e om F.T.β.η (w102199 p Y H' G θ) w else 0) =
      𝔼 x : Bool × Fin H', f (w739280.v272779 Y H' x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hf, w102199, w733407, w933820]
    by_cases h : v343061 (K := w702044 p) p ((((w739280.v272779 Y H' x : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∈ A'
    · simp only [h, ↓reduceIte]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    · simp [h]
  have w700477 : ∀ v, |f v| ≤ 21 * t * M ^ 2 * w225675 w := by
    intro v
    simp only [hf]
    split_ifs
    · have h1 : |w933820 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (w753808 w886607 n om w651553 w479881 ⊞₂ w851296 W (w932078 Y N' v))| ≤ 8 * t * M ^ 2 * w225675 w := by
        unfold w933820
        refine w188642 _ _ fun g => (w021543 _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (F.w215590 v g) hwn
      have h2 := F.w548876 (v343061 (K := w702044 p) p ((v : ZMod p) : OnePoint (ZMod p))) w
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 21 * t * M ^ 2 * w225675 w := by linarith
    · simp only [abs_zero]; positivity
  have w925635 := w739280.w571881 (H := Y) (H' := H') (p := p) (f := f) w700477 F.w439650
    (by rw [Nat.cast_sub F.w439650]; exact F.w395747)
  have hsq : √(w009972 + 2 * η + ε₁) ≤ δ := by
    calc √(w009972 + 2 * η + ε₁) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt F.w553653
      _ = δ := Real.sqrt_sq F.w522544
  have w483789 : p ≤ Y + H' := by
    have h1 := F.w395747
    have h2 : ζ * H' ≤ H' := mul_le_of_le_one_left (Nat.cast_nonneg _) F.hζ
    exact_mod_cast (show (p : ℝ) ≤ Y + H' by linarith)
  have w439650 := F.w439650
  have w286148 : ∀ j : Fin H', (f ((j : ℤ) + 1) + f ((j : ℤ) + 1 + p)) / 2 ≤
      t * w225675 w * (100 * M ^ 2 * δ) := by
    intro j
    have hj := j.isLt
    have w005232 : ((((j : ℤ) + 1 + p : ℤ) : ZMod p) : OnePoint (ZMod p)) =
        ((((j : ℤ) + 1 : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
      push_cast; simp
    simp only [hf, w005232]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hvc : (((j : ℤ) + 1 : ℤ) : ZMod p) = c := by
        have := (v343061 (K := w702044 p) p).injective hc
        exact_mod_cast this
      have hs : ((((j : ℤ) + 1 : ℤ) : ZMod p) : OnePoint (ZMod p)) ∉ w553284 p H' k := by
        intro hm
        simp only [w553284, Finset.mem_image] at hm
        obtain ⟨c', hc', he⟩ := hm
        have : c' = (((j : ℤ) + 1 : ℤ) : ZMod p) := by exact_mod_cast he
        exact hcb (hvc ▸ this ▸ hc')
      have hv1 : |((j : ℤ) + 1)| ≤ H' := abs_le.2 ⟨by omega, by omega⟩
      have w291978 : |((j : ℤ) + 1) + p - Y| ≤ 2 * H' := abs_le.2 ⟨by omega, by omega⟩
      have w558391 := (F.edges ((j : ℤ) + 1) hv1 w291978).some
      have hnl := w996897 w886607 F.hw F.hyps F.w405995 F.T F.w472162 F.hM F.hn F.hnp F.hSM F.ht hs w558391 F.hη F.w604525
        (by linarith [F.w553653, F.hδ1]) F.hH le_rfl F.hG w F.w343787 (F.hpr _)
      rw [w281605 w886607 F.w405995 F.w010137, w281605 w886607 F.w405995 F.w010137] at hnl
      have hb : t * w225675 w * (100 * M ^ 2 * √(w009972 + 2 * η + ε₁)) ≤ t * w225675 w * (100 * M ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      simp only [w064874, w714229.w737623]
      simp only [w753808] at hnl ⊢
      linarith
    · simp only [add_zero, zero_div]
      have := F.w522544
      positivity
  have hj := w553859 _ _ w286148
  have hX : t * w225675 w ≤ 8 * t * lam * M ^ 2 := by
    rw [F.hyps.w193262]
    calc t * w225675 w ≤ t * (k * (8 * t * M ^ 2)) := mul_le_mul_of_nonneg_left hw w846707
      _ = 8 * t * (k * t) * M ^ 2 := by ring
  have w605702 : 0 ≤ lam := by rw [F.hyps.w193262]; positivity
  have w522544 := F.w522544
  have w396909 := F.w396909
  have hA : 0 ≤ 100 * M ^ 2 * δ := by positivity
  have hB : 0 ≤ 21 * M ^ 2 * ζ := by positivity
  have h1 : t * w225675 w * (100 * M ^ 2 * δ) ≤ 8 * t * lam * M ^ 2 * (100 * M ^ 2 * δ) :=
    mul_le_mul_of_nonneg_right hX hA
  have h2 : 21 * t * M ^ 2 * w225675 w * ζ ≤ 8 * t * lam * M ^ 2 * (21 * M ^ 2 * ζ) := by
    calc 21 * t * M ^ 2 * w225675 w * ζ = t * w225675 w * (21 * M ^ 2 * ζ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hB
  have h3 : 0 ≤ t * lam * M ^ 4 * δ := by positivity
  have h4 : 0 ≤ t * lam * M ^ 4 * ζ := by positivity
  rw [w850081]
  nlinarith

end w883580
