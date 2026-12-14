module
public import P.M22715
public import P.M93038
public import P.M44843
public import P.M35996
import P.M56140
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma w963570 {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (w473844 : w870827 G θ ρ μ qs e z o B m₀) :
    z o ≠ 0 := by
  intro h0
  have w581550 : (w421540.v724479 o : w421540 r B) ∉ w005433 o := by
    simp [w005433, w421540.v724479]
  have h := w473844.etale.1 _ fun h => w581550 (w473844.w102315 h)
  rw [w473844.keep _ w581550] at h
  simp [w363168, w421540.v724479, w034303, w553900, h0] at h

private lemma w332592 {k : Type} [Field k] [NumberField k] {Z : v963597 k r}
    {w : w421540 r B → Z.K} {F : Type} [Field F] {φ : w439130.V.v294081 Z.K F}
    {I : Fin Z.n → w421540 r B} (h : w105166 Z w φ I ≠ 0) (t : Fin Z.n) :
    φ.val (w (I t)) ≠ 0 := by
  intro h0
  apply h
  unfold w105166
  exact Matrix.det_eq_zero_of_column_eq_zero t fun j => by simp [h0]

private lemma w307074 {G : ℕ → ℕ} (hG : w767388 G) (m d : ℕ) :
    d * G^[2] m + (G^[2] m + 1) * d * G^[2] m +
        G^[2] m * (d * (G^[2] m + 1) + (G^[2] m + 1) * d * G^[2] m) ≤ G (G^[12] m + d) := by
  set K := G^[2] m
  set b := G^[12] m + d
  have w594884 : K ≤ G^[12] m := hG.w324033 (by norm_num) le_rfl
  have hK : 1000 ≤ K := hG.w397981 m
  have hd : d ≤ b + 2 := by omega
  have hK1 : K + 1 ≤ b + 2 := by omega
  have hK2 : K ≤ b + 2 := by omega
  have h5 : 5 ≤ b + 2 := by omega
  calc d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K)
        ≤ (b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2) +
          (b + 2) * ((b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2)) := by gcongr
    _ = (b + 2) ^ 2 + 2 * (b + 2) ^ 3 + (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) ^ 4 + 2 * (b + 2) ^ 4 + (b + 2) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num)))) le_rfl
    _ = 4 * (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) * (b + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = (b + 2) ^ 5 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) h5
    _ ≤ G b := hG.2 b

open Classical in
theorem w156177 {G : ℕ → ℕ} (hG : w767388 G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : w352902 ρ) (w270241 : w605312 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    (hq : v992012 g qs) {e : ℕ} (hs : (w809924 θ qs).IsHomogeneous e) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {z : Fin (r + 1) → F} (w240261 : aeval z (w809924 θ qs) ≠ 0)
    {o : Fin (r + 1)} (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (w473844 : w870827 G θ ρ μ qs e z o B m₀)
    (w386317 : w811703 G (w300917 G)) (φ : w439130.V.v294081 w473844.Z.K F)
    (hφ : ∀ i, w473844.w i ∈ φ.A ∧ φ.val (w473844.w i) = w034303 θ qs e z o i)
    (hD : ∀ j i, w473844.Z.D j (w473844.w i) ∈ φ.A) (bv : AbsoluteValue F ℝ → Fin (r + 1))
    (hpos : ∀ v : AbsoluteValue F ℝ,
      0 < w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v (bv v))
    (w678429 : AbsoluteValue F ℝ → Fin w473844.Z.n → w421540 r B)
    (hI : ∀ v, w105166 w473844.Z w473844.w φ (w678429 v) ≠ 0 ∧
      w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v (bv v) ≤
        (if IsNonarchimedean v then 1 else (G^[2] w473844.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] w473844.m) * v (w105166 w473844.Z w473844.w φ (w678429 v)) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = bv v ∧
          (w678429 v t = w421540.v687809 l b' ∨ w678429 v t = w421540.shift l b')) ∨
        ∃ b' : B, b'.1 = bv v ∧ w678429 v t = w421540.v589447 b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (w473844.w (w678429 v t))) = 1 ∨
        ∃ b' : B, w678429 v t = w421540.v589447 b' ∧ v (φ.val (w473844.w (w678429 v t))) ≤ 1)) :
    ∑ v : InfinitePlace F,
        v.mult * Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v.1 (bv v.1)) +
        ∑ᶠ w : FinitePlace F,
          Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ w.1 (bv w.1)) ≤
      w166684 z (aeval z (w809924 θ qs)) e +
        ((Fintype.card (w421540 r B) * (e + 2) : ℕ) : ℝ) / (w285690 G w473844.m + 1) * logHeight z +
        w108317 G w473844.m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  set d := finrank ℚ F
  set K := G^[2] w473844.m
  set t := algebraMap k F θ
  set g' := w285690 G w473844.m
  have ho : z o ≠ 0 := w963570 w473844
  obtain ⟨μ', w252474, w275561, w835801⟩ := w270241.w426117
  have hH : logHeight₁ t ≤ d * g := w274435 w252474 w275561 w835801 F
  have hgm : g ≤ w473844.m := ((hG.v269580 g).le.trans hm₀).trans w473844.w400744
  have w895501 : w473844.m ≤ K := hG.w016201 2 w473844.m
  have hK1 : (1 : ℝ) ≤ K := by have := hG.w397981 w473844.m; exact_mod_cast (by omega : 1 ≤ K)
  have w809200 : w473844.m ≤ g' := hG.w016201 10 w473844.m
  obtain ⟨σ, ν, _, _, _, _, ρ', x', v', eqv, τ, hcard, hbdd, htan, hx', w301734, w083319⟩ :=
    w464136 hG ω w270241 hm₀ w473844
  rcases w386317 g' σ ν ρ' (hcard.trans w809200) (fun i => v992012.mono w809200 (hbdd i)) F x' v' htan
    with hex | hfr
  · refine absurd (w536890.mono ?_ hex) w301734
    change G (G^[10] w473844.m) ≤ G^[16] w473844.m
    rw [← Function.iterate_succ_apply' G 10 w473844.m]
    exact hG.w324033 (by norm_num) le_rfl
  set J : AbsoluteValue F ℝ → F := fun v => w105166 w473844.Z w473844.w φ (w678429 v)
  set Q : AbsoluteValue F ℝ → ℝ :=
    fun v => w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v (bv v)
  have w513829 : ∀ v, w015344 x' v' (fun s => eqv (w678429 v (τ.symm s))) = J v :=
    fun v => (w083319 φ hφ hD (w678429 v)).symm
  have hf := hfr (fun v s => eqv (w678429 v.1 (τ.symm s))) (fun w s => eqv (w678429 w.1 (τ.symm s)))
    (fun v => by rw [w513829]; exact (hI v.1).1) (fun w => by rw [w513829]; exact (hI w.1).1)
  unfold w439130.V.w449595 w300917 at hf
  simp only [w513829] at hf
  set w912858 : FinitePlace F → Prop := fun w => ∃ i : σ, w (x' (eqv (w678429 w.1 (τ.symm i)))) ≠ 1
  set w635447 : FinitePlace F → ℝ :=
    fun w => if w912858 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
  have w725764 : ∀ v : InfinitePlace F,
      Real.log (Q v.1) ≤ Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t)) := by
    intro v
    have w632629 : 0 < v.1 (J v.1) := v.1.pos (hI v.1).1
    have hK' : (if IsNonarchimedean v.1 then 1 else (K : ℝ)) ≤ K := by
      split_ifs
      · exact hK1
      · exact le_rfl
    have h2 : Q v.1 ≤ K * max 1 (v.1 t) ^ K * v.1 (J v.1) :=
      (hI v.1).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'
        (by positivity)) (v.1.nonneg _))
    have hl := Real.log_le_log (hpos v.1) h2
    rw [Real.log_mul (by positivity) w632629.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← Real.posLog_eq_log_max_one (v.1.nonneg t)] at hl
    linarith
  have w353627 : ∀ w : FinitePlace F,
      Real.log (Q w.1) ≤ Real.log (w.1 (J w.1)) + K * Real.posLog (w.1 t) := by
    intro w
    have w632629 : 0 < w.1 (J w.1) := w.1.pos (hI w.1).1
    have h2 : Q w.1 ≤ max 1 (w.1 t) ^ K * w.1 (J w.1) := by
      have := (hI w.1).2.1
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rwa [ite_eq_left hna, one_mul] at this
    have hl := Real.log_le_log (hpos w.1) h2
    rw [Real.log_mul (by positivity) w632629.ne', Real.log_pow,
      ← Real.posLog_eq_log_max_one (w.1.nonneg t)] at hl
    linarith
  have w867680 : (Function.support fun w : FinitePlace F => Real.log (Q w.1)).Finite := by
    refine w261481 (fun w : FinitePlace F => bv w.1) (fun b w => Real.log
      (⨆ f : w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e b,
        w (φ.val f))) fun w₀ => ?_
    refine w472103 _ _ ?_
    by_contra w264725
    simp only [not_exists, not_and, not_not] at w264725
    have h0 : Q w₀.1 ≤ 0 := Real.iSup_le (fun f => by simp [w264725 f f.2]) le_rfl
    exact absurd (hpos w₀.1) (not_lt.mpr h0)
  have w642425 : (Function.support fun w : FinitePlace F => Real.log (w (J w.1))).Finite :=
    w261481 (fun w : FinitePlace F => w678429 w.1)
      (fun I w => Real.log (w (w105166 w473844.Z w473844.w φ I)))
      fun w₀ => v803488.w880234 _
  have w950583 : (Function.support w635447).Finite := by
    refine w261481 (fun w : FinitePlace F => w678429 w.1) (fun I w => if ∃ i : σ,
      w (x' (eqv (I (τ.symm i)))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      fun w₀ => ?_
    have w713276 : ∀ i : σ, x' (eqv (w678429 w₀.1 (τ.symm i))) ≠ 0 := fun i => by
      rw [hx', ← (hφ _).2]
      exact w332592 (hI w₀.1).1 _
    refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (w713276 i)).subset
      fun w hw => ?_
    by_contra hout
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
    exact hw (by simp [hout])
  have w045394 := v803488.w257126 (F := F) t
  have w584073 :
      (Function.support fun w : FinitePlace F => Real.log (w (J w.1)) - w635447 w).Finite :=
    (w642425.union w950583).subset (Function.support_sub _ _)
  have w934747 : (Function.support fun w : FinitePlace F => (K : ℝ) * Real.posLog (w t)).Finite :=
    w045394.subset fun w hw => right_ne_zero_of_mul hw
  have w495274 : ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - w635447 w) +
        ∑ᶠ w : FinitePlace F, w635447 w + K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    have w610317 := (w584073.union w950583).subset (Function.support_add _ _)
    rw [mul_finsum, ← finsum_add_distrib w584073 w950583, ← finsum_add_distrib w610317 w934747]
    refine finsum_le_finsum w867680 ((w610317.union w934747).subset (Function.support_add _ _))
      fun w => ?_
    have := w353627 w
    change Real.log (Q w.1) ≤
      Real.log (w.1 (J w.1)) - w635447 w + w635447 w + K * Real.posLog (w.1 t)
    linarith
  have hT : ∀ w : FinitePlace F, w912858 w → w t ≤ 1 →
      ∃ b, w (aeval z (w809924 θ qs)) < w (z b) ^ e := by
    rintro w ⟨i, hi⟩ hwt
    have w107972 : x' (eqv (w678429 w.1 (τ.symm i))) = φ.val (w473844.w (w678429 w.1 (τ.symm i))) := by
      rw [hx', (hφ _).2]
    rw [w107972] at hi
    rcases (hI w.1).2.2.2 (FinitePlace.add_le w) hwt (τ.symm i) with h1 | ⟨b', hb', hle⟩
    · exact absurd h1 hi
    · have hlt : w.1 (φ.val (w473844.w (w678429 w.1 (τ.symm i)))) < 1 := lt_of_le_of_ne hle hi
      have hzb : z b'.1 ≠ 0 := (hB b'.1).mp b'.2
      rw [(hφ _).2, hb', w484723 θ hs ho b' hzb] at hlt
      refine ⟨b'.1, ?_⟩
      have w216154 : 0 < w (z b'.1) ^ e := pow_pos (FinitePlace.pos_iff.mpr hzb) e
      change w (aeval z (w809924 θ qs) / z b'.1 ^ e) < 1 at hlt
      rwa [map_div₀, map_pow, div_lt_one w216154] at hlt
  have w247376 : ∑ᶠ w : FinitePlace F, w635447 w ≤ w166684 z (aeval z (w809924 θ qs)) e +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    convert w347423 z w240261 e t w912858 hT
  have w752375 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
        (d * Real.log K + K * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t)) := by
    have w387345 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1)
        ≤ ∑ v : InfinitePlace F, ((v.mult : ℝ) * Real.log (v (J v.1)) +
            ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v t)))) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (w725764 v) (Nat.cast_nonneg (α := ℝ) v.mult)
            change _ ≤ (v.mult : ℝ) *
              (Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t))) at this
            change (v.mult : ℝ) * Real.log (Q v.1) ≤ (v.mult : ℝ) * Real.log (v.1 (J v.1)) +
              ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v.1 t)))
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, w387345,
            ← Finset.mul_sum]
  have hhx : ∑ l, logHeight₁ (x' l) ≤ (Fintype.card (w421540 r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) := by
    rw [← Fintype.sum_equiv eqv (fun i => logHeight₁ (x' (eqv i))) _ (fun i => rfl)]
    calc ∑ i, logHeight₁ (x' (eqv i)) ≤ ∑ _i : w421540 r B,
          ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) :=
          Finset.sum_le_sum fun i _ => by rw [hx']; exact w759552 hq hs ho hB i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - w635447 w) ≤
        1 / (g' + 1) * ∑ l, logHeight₁ (x' l) +
          (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    convert hf using 4
    simp only [w635447, w912858]
    split_ifs <;> rfl
  have w757326 : logHeight₁ t = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := NumberField.logHeight₁_eq t
  have w131098 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have w510055 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w t) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hL := w441119 F
  have w913212 : Real.log K ≤ K := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K); linarith
  have hN : (Fintype.card (w421540 r B) : ℝ) ≤ K := by
    have : Fintype.card (w421540 r B) = Fintype.card (σ ⊕ ν) := Fintype.card_congr eqv
    exact_mod_cast (this ▸ hcard).trans w895501
  have w333139 : (g : ℝ) ≤ K := by exact_mod_cast hgm.trans w895501
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have w767044 := logHeight_nonneg z
  have w152520 := zero_le_logHeight₁ t
  have w723505 : (G (g' + d) : ℝ) ≤ G (G^[12] w473844.m + d) := by
    exact_mod_cast hG.1 (Nat.add_le_add_right (hG.w324033 (by norm_num) le_rfl) d)
  have hconst : (d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K) : ℝ) ≤
      G (G^[12] w473844.m + d) := by exact_mod_cast w307074 hG w473844.m d
  have w075897 : (0 : ℝ) ≤ G (G^[12] w473844.m + d) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (g' + 1) := by positivity
  have hc1 : 1 / ((g' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hX : (0 : ℝ) ≤ d * (g + 1) + (g + 1) * logHeight₁ t := by positivity
  have hsplit : 1 / ((g' : ℝ) + 1) * ((Fintype.card (w421540 r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t)) =
      (Fintype.card (w421540 r B) * (e + 1)) / (g' + 1) * logHeight z +
        1 / ((g' : ℝ) + 1) *
          ((Fintype.card (w421540 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) := by
    ring
  have w639332 : (Fintype.card (w421540 r B) * (e + 1) : ℝ) / (g' + 1) * logHeight z ≤
      ((Fintype.card (w421540 r B) * (e + 2) : ℕ) : ℝ) / (g' + 1) * logHeight z := by
    push_cast
    gcongr
    linarith
  have w220781 : 1 / ((g' : ℝ) + 1) *
      ((Fintype.card (w421540 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) ≤
      K * (d * (K + 1) + (K + 1) * d * K) := by
    calc _ ≤ 1 * ((Fintype.card (w421540 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ K * (d * (K + 1) + (K + 1) * (d * K)) := by
          rw [one_mul]
          gcongr
          nlinarith
      _ = _ := by ring
  have w885726 : (0 : ℝ) ≤ Fintype.card (w421540 r B) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhx hc0
  have w562863 : (K : ℝ) * logHeight₁ t ≤ (K : ℝ) * (d * K) :=
    mul_le_mul_of_nonneg_left (hH.trans (by gcongr)) (by linarith)
  have w041014 : (d : ℝ) * Real.log K ≤ d * K := mul_le_mul_of_nonneg_left w913212 w579870
  have hHK : logHeight₁ t ≤ d * K := hH.trans (by gcongr)
  have w932139 : (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (G^[12] w473844.m + d) * (1 + Real.log |(discr F : ℝ)|) := by gcongr
  have w087629 : (G (G^[12] w473844.m + d) : ℝ) ≤ G (G^[12] w473844.m + d) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right w075897 (by linarith)
  have w807590 : (w108317 G w473844.m d : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
      G (G^[12] w473844.m + d) * (1 + Real.log |(discr F : ℝ)|) +
        G (G^[12] w473844.m + d) * (1 + Real.log |(discr F : ℝ)|) := by
    unfold w108317; push_cast; ring
  have w243701 : (K : ℝ) * (d * K) + d * K = (K + 1) * d * K := by ring
  have hKP : (K : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) = K * logHeight₁ t := by rw [w757326]; ring
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) +
    ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤ _
  linarith [w752375, w495274, w247376, hf', w757326, hsplit, hmul, w639332, w220781, w932139, w087629, w041014, w562863, hHK,
    hconst, w807590, w243701, hKP]

end w618655

end w387988.w607049
