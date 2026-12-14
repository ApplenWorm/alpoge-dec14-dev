module
public import P.M54859
public import P.M31381
public import P.M98712
public import P.M49177
public import P.M69173
public import P.M35996
public import P.M39436
import P.M19194
import P.M56140
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

private theorem w669741 {G : ℕ → ℕ} (hG : w767388 G) (y b : ℕ) :
    w762873 (w441508 G) y + b ≤ G^[99] (y + b) := by
  have h1 : 1 ≤ G^[16] (y + b) := le_trans (by omega) (hG.w877084 16 (y + b))
  have ha : w441508 G y + 1 ≤ G^[17] (y + b) :=
    hG.v707039 (hG.w324033 le_rfl (Nat.le_add_right y b)) h1
  have hp : (w441508 G y + 1) ^ (w441508 G y + 1) ≤ G^[18] (y + b) := hG.v049081 ha ha
  have hy : y ≤ G^[18] (y + b) := (Nat.le_add_right y b).trans (hG.w016201 18 _)
  have hb : b ≤ G^[18] (y + b) := (Nat.le_add_left b y).trans (hG.w016201 18 _)
  exact hG.up (hG.v707039 (max_le hy hp) hb) (by norm_num)

private theorem w622692 {G G' : ℕ → ℕ} (w513829 : v383889 4 G G') {g b c m x : ℕ} (hgb : g ≤ b)
    (hc : c ≤ G g) (hm : m ≤ (w762873 (w441508 G))^[c] (G g)) (hx : x ≤ G^[99] (m + b)) :
    x ≤ G' b := by
  have hG := w513829.1
  refine hx.trans ((hG.1.iterate 99 (Nat.add_le_add_right hm b)).trans ?_)
  refine (hG.w230601 (b := b) (n := c)
    (x := fun j => (w762873 (w441508 G))^[j] (G g) + b) ?_ ?_ ?_).trans ?_
  · exact hc.trans (hG.w324033 (i := 1) (by norm_num) hgb)
  · have h1 : G g ≤ G^[1] b := hG.1 hgb
    exact hG.up (hG.v707039 h1 (hG.w016201 1 b)) (by norm_num)
  · intro j _
    simp only [Function.iterate_succ_apply']
    exact w669741 hG _ _
  · have h := hG.w375972 1 3 b
    simp only [Function.iterate_one] at h
    exact h.trans (w513829.2 b)

private lemma w297139 {a a' M U : ℝ} (ha : 0 ≤ a) (w824370 : a ≤ a') (ha' : 1 ≤ a') (hM : 1 ≤ M)
    (hMU : M ≤ U) :
    Real.log (a * M) ≤ Real.log a' + Real.log U := by
  rw [← Real.log_mul (by positivity) (by linarith)]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · exact Real.log_le_log (by positivity) (mul_le_mul w824370 hMU (by linarith) (by linarith))

end w618655

open w618655 w439130.V.w618655 in
theorem w840458 : w683582 := by
  classical
  intro G G' w513829 w947525 hlift hgen htan w290885 w432456 w386317 g k _ _ θ r ι _ ρ deg hρ ω w270241 qs e hq
    he w681963 hs F _ _ _ z hz w240261
  have hG : w767388 G := w513829.1
  have hL : v074912.v602443 G := w947525 G fun _ => le_rfl
  have w333658 : z ≠ 0 := by
    rintro rfl
    apply w240261
    have h := hs.v526583 (0 : F) (0 : Fin (r + 1) → F)
    simp only [zero_mul, zero_pow he.ne'] at h
    exact h
  obtain ⟨o, ho⟩ := Function.ne_iff.mp w333658
  set B : Finset (Fin (r + 1)) := Finset.univ.filter fun b => z b ≠ 0 with w332491
  have hB : ∀ b, b ∈ B ↔ z b ≠ 0 := fun b => by simp [w332491]
  obtain ⟨_, -, -, ⟨w473844⟩⟩ := w564590 hG hL hlift hgen htan (w290885 G fun _ => le_rfl)
    w270241.w477668 w270241.w426117 w270241.w849612 ρ deg hρ w270241.w358081 qs hq w681963
    z hz o ho B hB
  obtain ⟨N, w080890, S, R, w595136, hN, hR, w279961, w042236, w203289, w169087⟩ :=
    w844510 hG hL hρ ω w270241 hs w240261 hB le_rfl w473844 (w432456 G fun _ => le_rfl)
  obtain ⟨w075280, w392273, w750152, hframes⟩ :=
    w415681 hG hL hρ ω w270241 hq hs w240261 hB le_rfl w473844
  have w794032 : Field.w133511 (G^[12] w473844.m) (fun t : w473844.T => w473844.w t) (w080890 ∪ w075280) := by
    have w848557 : G^[11] w473844.m ≤ G^[12] w473844.m := hG.w324033 (by norm_num) le_rfl
    refine ⟨(Finset.card_union_le _ _).trans (hG.v707039 w203289.1 w392273.1), fun x hx => ?_⟩
    obtain ⟨H, w152520, w954584, w708344⟩ := (Finset.mem_union.mp hx).elim (w203289.2 x) (w392273.2 x)
    exact ⟨H, w152520, w954584.mono w848557, w708344⟩
  obtain ⟨φ, w552858, hφ⟩ := w473844.points _ w794032
  have w193595 : w473844.Z.w794513 w080890 z φ := v963597.w794513.mono w473844.Z Finset.subset_union_left w552858
  have w527852 : w473844.Z.w794513 w075280 z φ := v963597.w794513.mono w473844.Z Finset.subset_union_right w552858
  obtain ⟨hγ, hloc⟩ := w169087 φ w193595 hφ
  have hD : ∀ j i, w473844.Z.D j (w473844.w i) ∈ φ.A := fun j i =>
    w552858.2.1 _ (Finset.mem_union_right _ (w750152 j i))
  choose bv hbv using fun v : AbsoluteValue F ℝ =>
    Finset.exists_max_image Finset.univ (fun b => v (z b)) Finset.univ_nonempty
  have w747427 : ∀ (v : AbsoluteValue F ℝ) b', v (z b') ≤ v (z (bv v)) := fun v b' =>
    (hbv v).2 b' (Finset.mem_univ _)
  choose w678429 hI using fun v => hframes φ w527852 hφ v (bv v) (w747427 v)
  have hpos : ∀ v : AbsoluteValue F ℝ,
      0 < w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v (bv v) := by
    intro v
    obtain ⟨I, hI0⟩ := Function.ne_iff.mp hγ
    have hmem : w473844.Z.v015178 (w577855 w473844.Z ω) I ∈
        w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e (bv v) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
    exact (v.pos hI0).trans_le (le_ciSup (f := fun f : w473844.Z.w360413 (w577855 w473844.Z ω)
      (aeval w473844.Z.ξ (w809924 θ qs)) e (bv v) => v (φ.val f))
        (Set.finite_range _).bddAbove ⟨_, hmem⟩)
  have hsum := w156177 hG ω w270241 hq hs w240261 hB le_rfl w473844 w386317 φ hφ hD bv hpos w678429 hI
  have hxz : (fun l => z l / z o) = (z o)⁻¹ • z := funext fun l => by simp [div_eq_inv_mul]
  have hx0 : (fun l => z l / z o) ≠ 0 := by rw [hxz]; exact smul_ne_zero (inv_ne_zero ho) w333658
  have ht : aeval (fun l => z l / z o) (w809924 θ qs) ≠ 0 := by
    have h := hs.v526583 (z o)⁻¹ z
    rw [show (fun l => z l / z o) = fun i => (z o)⁻¹ * z i from hxz, h]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ho)) w240261
  let y : Option S → F := fun c => c.elim 1 fun c => algebraMap k F c.1
  have hy1 : ∀ v : AbsoluteValue F ℝ, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove none (by simp [y])
  have hnA : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w => FinitePlace.add_le w
  have w503237 : ∀ v : AbsoluteValue F ℝ, (e : ℝ) * Real.log (⨆ i, v ((fun l => z l / z o) i)) +
      (N : ℝ) * Real.log (⨆ I, v ((fun I => φ.val (w473844.Z.v015178 (w577855 w473844.Z ω) I)) I)) +
        (-1) * Real.log (v (aeval (fun l => z l / z o) (w809924 θ qs))) ≤
      (N : ℝ) * Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v (bv v)) +
        (Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) + Real.log (⨆ i, v (y i))) := by
    intro v
    have h := hloc v (bv v) (w747427 v)
    have hM : max 1 (⨆ c : S, v (algebraMap k F c)) ≤ ⨆ i, v (y i) := by
      refine max_le (hy1 v) ?_
      rcases isEmpty_or_nonempty S with hS | hS
      · rw [Real.iSup_of_isEmpty]
        linarith [hy1 v]
      · exact ciSup_le fun c => le_ciSup_of_le (Set.finite_range _).bddAbove (some c) le_rfl
    have hc := w297139 (a := if IsNonarchimedean v then 1 else (R : ℝ))
      (a' := if IsNonarchimedean v then 1 else max 1 (R : ℝ)) (by split_ifs <;> positivity)
      (by split_ifs <;> simp) (by split_ifs <;> simp) (le_max_left _ _) hM
    simp only at h ⊢
    linarith
  have w348551 : (Function.support fun w : FinitePlace F =>
      (N : ℝ) *
        Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ w.1 (bv w.1))).Finite :=
    (Set.finite_iUnion fun b => w791818 (fun f : w473844.Z.w360413 (w577855 w473844.Z ω)
      (aeval w473844.Z.ξ (w809924 θ qs)) e b => φ.val f.1)).subset fun w hw =>
        Set.mem_iUnion.mpr ⟨bv w.1, right_ne_zero_of_mul hw⟩
  have w968205 : (Function.support fun w : FinitePlace F =>
      Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
        Real.log (⨆ i, w.1 (y i))).Finite := by
    refine (w791818 y).subset fun w hw => ?_
    simpa [hnA w] using hw
  have key := w592891 (fun l => z l / z o)
    (fun I => φ.val (w473844.Z.v015178 (w577855 w473844.Z ω) I))
    (aeval (fun l => z l / z o) (w809924 θ qs)) hx0 hγ ht (e : ℝ) (N : ℝ) (-1) _ _ w503237 w348551
    w968205
  have w809468 : ∀ v : AbsoluteValue F ℝ, Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) ≤
      Real.log (max 1 (R : ℝ)) := fun v => by
    split_ifs
    · rw [Real.log_one]
      exact Real.log_nonneg (le_max_left _ _)
    · exact le_rfl
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((N : ℝ) * Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) ≤
      N * ∑ w : InfinitePlace F, (w.mult : ℝ) *
          Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ w.1 (bv w.1)) +
        finrank ℚ F * Real.log (max 1 (R : ℝ)) +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (y i)) := by
    have hd : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [← hd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h0 : (0 : ℝ) ≤ w.mult := by positivity
    have := mul_le_mul_of_nonneg_left (w809468 w.1) h0
    linarith
  have hfin : ∑ᶠ w : FinitePlace F,
      ((N : ℝ) * Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) =
      N * ∑ᶠ w : FinitePlace F,
          Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ w.1 (bv w.1)) +
        ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (y i)) := by
    simp only [hnA, ite_true, Real.log_one, zero_add]
    rw [finsum_add_distrib w348551 (w791818 y), mul_finsum]
  have hy := w354862 (x := y) fun h => one_ne_zero (congrFun h none)
  have w783637 : 1 ≤ G^[11] w473844.m := le_trans (by omega) (hG.w877084 11 w473844.m)
  have hyh : logHeight y ≤ ((S.card + 1) * G^[11] w473844.m : ℕ) * finrank ℚ F := by
    have h := w831170 (x := y) (g := G^[11] w473844.m) fun c => by
      rcases c with _ | c
      · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.X_sub_C_ne_zero 1, by simp [y], ?_⟩
        have h2 : 2 ≤ 2 ^ G^[11] w473844.m := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos w783637)
        have h2' : ∑ k ∈ Finset.range (1 + 1),
            ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ).coeff k).natAbs = 2 := by
          simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
        rw [Polynomial.natDegree_X_sub_C, h2']
        exact h2
      · obtain ⟨p, hp0, hpb, hpc⟩ := w042236 c c.2
        refine w373473 hp0 hpb ?_
        have h := congrArg (algebraMap k F) hpc
        rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply] at h
        exact h
    simpa [Fintype.card_option] using h
  have hgm : G g ≤ w473844.m := w473844.w400744
  have w304552 : g + 2 ≤ w473844.m := (hG.w188650 g).trans hgm
  have hcard : Fintype.card (w421540 r B) ≤ G g := w807436 hG w270241.w849612
  have w672386 : Fintype.card (w421540 r B) ≤ w473844.m := hcard.trans hgm
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have w325738 :
      (N : ℝ) * (((Fintype.card (w421540 r B) * (e + 2) : ℕ) : ℝ) / (w285690 G w473844.m + 1)) ≤
        e / 2 := by
    have w083233 : 2 * N * (Fintype.card (w421540 r B) * (e + 2)) ≤ w285690 G w473844.m := by
      have hmm : w473844.m * w473844.m ≤ G^[1] w473844.m := hG.v904578 (i := 0) le_rfl le_rfl
      have w004050 : w473844.m * (w473844.m * w473844.m) ≤ G^[2] w473844.m := hG.v904578 (hG.w016201 1 _) hmm
      have hQ : 2 * (Fintype.card (w421540 r B) * (e + 2)) ≤ G^[8] w473844.m :=
        hG.up ((Nat.mul_le_mul (by omega) (Nat.mul_le_mul w672386 (by omega))).trans w004050) (by norm_num)
      calc 2 * N * (Fintype.card (w421540 r B) * (e + 2))
          = N * (2 * (Fintype.card (w421540 r B) * (e + 2))) := by ring
        _ ≤ G^[9] w473844.m := hG.v904578 hN hQ
        _ ≤ w285690 G w473844.m := hG.w324033 (by norm_num) le_rfl
    have hden : (0 : ℝ) < w285690 G w473844.m + 1 := by positivity
    have w830783 : ((2 * N * (Fintype.card (w421540 r B) * (e + 2)) : ℕ) : ℝ) ≤
        w285690 G w473844.m := by
      exact_mod_cast w083233
    rw [← mul_div_assoc, div_le_iff₀ hden]
    push_cast at w830783 ⊢
    nlinarith
  have hA : 2 * N ≤ G' g := by
    refine w622692 w513829 le_rfl hcard w473844.w206267 (hG.up (hG.v904578 (i := 8) ?_ ?_) (by norm_num))
    · exact (by omega : 2 ≤ w473844.m + g).trans (hG.w016201 8 _)
    · exact hN.trans (hG.w324033 le_rfl (Nat.le_add_right _ _))
  set d := finrank ℚ F with hd
  have hK : 2 * N * w108317 G w473844.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] w473844.m * d) ≤
      w300917 G' g d := by
    refine w622692 w513829 (Nat.le_add_right g d) hcard w473844.w206267 ?_
    set T := w473844.m + (g + d) with hT
    have w635899 : ∀ i x, x ≤ T → x ≤ G^[i] T := fun i x hx => hx.trans (hG.w016201 i T)
    have w459353 : ∀ i, G^[i] w473844.m ≤ G^[i] T := fun i => hG.w324033 le_rfl (Nat.le_add_right _ _)
    have w791868 : 2 ≤ T := by omega
    have hfc : w108317 G w473844.m d ≤ G^[15] T :=
      hG.v904578 (w635899 14 2 w791868) (hG.v073861 (hG.v707039 (w459353 12) (w635899 12 d (by omega))))
    have h₁ : 2 * N * w108317 G w473844.m d ≤ G^[17] T :=
      hG.v904578 (hG.v904578 (w635899 15 2 w791868) (hG.up (hN.trans (w459353 8)) (by norm_num)))
        (hG.up hfc (by norm_num))
    have h₂ : 2 * (d * R) ≤ G^[17] T :=
      hG.up (hG.v904578 (w635899 12 2 w791868) (hG.v904578 (w635899 11 d (by omega)) (hR.trans (w459353 11))))
        (by norm_num)
    have h₃ : 2 * ((S.card + 1) * G^[11] w473844.m * d) ≤ G^[17] T := by
      have hS1 : S.card + 1 ≤ G^[12] T := hG.v707039 (w279961.trans (w459353 11)) (w635899 11 1 (by omega))
      have w898539 : (S.card + 1) * G^[11] w473844.m ≤ G^[13] T :=
        hG.v904578 hS1 (hG.up (w459353 11) (by norm_num))
      exact hG.up (hG.v904578 (w635899 14 2 w791868) (hG.v904578 w898539 (w635899 13 d (by omega)))) (by norm_num)
    exact hG.up (hG.v707039 (hG.v707039 h₁ (hG.up h₂ (by norm_num))) (hG.up h₃ (by norm_num)))
      (by norm_num)
  have w708344 : logHeight (fun l => z l / z o) = logHeight z := by
    rw [hxz, logHeight_smul_eq_logHeight z (inv_ne_zero ho)]
  have w528902 := logHeight_nonneg (fun I => φ.val (w473844.Z.v015178 (w577855 w473844.Z ω) I))
  have w152520 := logHeight_nonneg z
  have hZC := w560223 z (aeval z (w809924 θ qs)) e
  have w262360 := w441119 F
  have w221876 : (0 : ℝ) ≤ R := by positivity
  have hmax : max 1 (R : ℝ) ≤ 1 + R := max_le (by linarith) (by linarith)
  have w594416 : Real.log (max 1 (R : ℝ)) ≤ R :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < max 1 (R : ℝ))).trans (by linarith)
  have w362322 := key.trans (add_le_add hinf hfin.le)
  rw [w708344] at w362322
  have w728137 := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have w218230 := mul_le_mul_of_nonneg_right w325738 w152520
  have w054075 := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) w528902
  have hdR := mul_le_mul_of_nonneg_left w594416 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hA' : ((2 * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hA
  have hK' : ((2 * N * w108317 G w473844.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] w473844.m * d) :
      ℕ) : ℝ) ≤ w300917 G' g d := by
    exact_mod_cast hK
  have hH : logHeight z ≤ e * logHeight z := le_mul_of_one_le_left w152520 he1
  push_cast at hyh hA' hK' ⊢
  have h₁ := mul_le_mul_of_nonneg_right hA' hZC
  have h₂ := mul_le_mul_of_nonneg_right hK' (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h₃ := mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * (d * R) + 2 * ((S.card + 1) * G^[11] w473844.m * d)) w262360
  linarith

end w387988.w607049
