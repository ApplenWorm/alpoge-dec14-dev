module

public import P.M55569

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388.w346257
open _root_.w357961
open w903466 v767560 w080701 w080701.w352282
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l η' l' : ℝ} {D : v873289 W} {G : w583508 W j}

def w549718 (O : w787681 D η l G) (η' l' : ℝ) (a b : w617383 p j) : O.T.N.F :=
  w452652 η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (v034202 η' l') (w135277 a)
def w964934 (D : v873289 W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  v201174 D η l j (w452652 η' l') (v034202 η' l') (w694725 p j 0) ⊞₂ v201174 D η l j (w452652 η' l') 0 (w694725 p j 1)

variable [W.IsDense] (O : w787681 D η l G) (h : w080701.w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w442320 : w225675 (w549718 O η' l' (v663444 0) (v663444 1)) ^ 2 =
    w452652 η' l' ^ 2 * (2 * (j * v489123 η)) + ∫ μ, (v034202 η' l' μ * v034202 η' l' μ : ℝ) ∂w099946 p := by
  have hψ := w107884 (p := p) η' l'
  rw [w346257.w549718, w909958, w889675, mul_pow, w419232 O h hG, ← w206583 (O.Z.F _ _),
    O.Z.w418773 hψ hψ (w140190 0), O.v008408 h hG, w126598,
    ((w102173 O h hG (w140190 0) (w140190 1)).w740982 hψ).1 _ (w140190 0)]
  ring
omit hG in
theorem w834370 : w225675 (w964934 D η l j η' l') ^ 2 =
    w452652 η' l' ^ 2 * (2 * (j * v489123 η)) + ∫ μ, (v034202 η' l' μ * v034202 η' l' μ : ℝ) ∂w099946 p := by
  have hψ := w107884 (p := p) η' l'
  have h0 : w485894 p 0 := w485894.const 0
  rw [← w206583, w346257.w964934, v201174, v201174, (w543219 D (w935758 hψ) (w935758 h0)
    (w935758 hψ) (w935758 h0) (w928487 zero_ne_one).w405995).2, ← v201174, ← v201174,
    w797418 h hψ hψ (w288083 0).w405995, w797418 h h0 h0 (w288083 1).w405995]
  simp
  ring
variable {O} (h' : w080701.w478944 p η' l') {w225239 w471001 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
include h'
theorem w859307 (hu : w160238 G 1 (w496734 {0, 1} (v395425 p l')) u) (i : ℕ) :
    w160238 G 1 (w496734 {0, 1} (w452652 η' l')) (w964575 j (v384309 η' l') u i) := by
  have e : w496734 {0, 1} (w452652 η' l') = w496734 {0, 1} (v395425 p l') +
      (v384309 η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [w886486 zero_ne_one, w886486 zero_ne_one, w673578 h', smul_add, add_add_add_comm]
    simp
  refine w703280 h hG (w567730 i) ?_
  rw [e]
  exact (w703280 h hG (w567730 i).symm hu).box h hG ((w439369 h hG i).smul h hG (v384309 η' l'))
theorem v388482 (hb : w265261 p η' l' w225239 w471001) (hS : MeasurableSet S) (hA : w247121 η' l' ⊆ S)
    (hu : w569116 O (v395425 p l') (S.indicator w225239) (S.indicator w471001) u) (i : ℕ) :
    w225675 (w549718 O η' l' (v663444 0) (v663444 1)) ^ 2 ≤
      w530770 (O.w779923 (w964575 j (v384309 η' l') u i)) (w549718 O η' l' (v663444 0) (v663444 1)) := by
  have hψ := w107884 (p := p) η' l'
  have g₀ := w928487 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := w250976.1 g₀.w405995
  have w403448 := w102173 O h hG (w140190 0) (w140190 1)
  set V := O.G' (v663444 0) ⊞₂ O.G' (v663444 1) with hV
  set ψ := O.Z.F (v034202 η' l') (w135277 (v663444 0 : w617383 p j)) with w807459
  set n := w112213 W j (2 * i + 2) (2 * i + 3) with hn
  have w899990 : -(2 * (j * v489123 η)) ≤ w530770 (O.w779923 n) V := by
    rw [hV, w081957 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (w492002 O _ _)
    have f₀ := (w231176 h hG).eqv.v062926 u₀
    have f₁ := (w231176 h hG).eqv.v062926 u₁
    have par : _ + _ = _ := w044284 (W := W)
      (w576648 (w778791 i) (w297391 (w231176 h hG).eqv (w231176 h hG).eqv g₀.w405995))
    rw [w409777, (w778791 i).top, w044525,
      w326123 g₀.w405995 (f₀.mono (w918754 _ _)) (f₁.mono (w240671 _ _)), (w878789 ind).1,
      w437832 ind (w386961 u₀.1) (w866599 u₀.1) (w866599 u₁.1) f₁, w661912,
      w437832 ind.symm (w386961 u₁.1) (w866599 u₁.1) (w866599 u₀.1) f₀,
      (hG.w649889 h j.le_succ).2.2.2.2.1 _ u₀, (hG.w649889 h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [w044525]
    linarith
  have w902983 : -∫ μ, (v034202 η' l' μ : ℝ) ∂w099946 p ≤ w530770 (O.w779923 n) ψ := by
    have m₀ := (O.v296260 h hG hψ (w229827 p j i) 0 0).2
    have m₁ := (O.v296260 h hG hψ (w229827 p j i) 1 0).2
    rw [(w299053 i).2.2 0 (by omega) (by omega), O.v008408 h hG] at m₀ m₁
    rw [hn, ← w409777, w806593 _ zero_ne_one, w787681.w779923,
      (w526243 h hG O.T (w669379 (w027719 h hG _ 0)) (w669379 (w027719 h hG _ 1))).2.1,
      w044525]
    refine le_trans (le_of_eq ?_) (w828581 _ _ _)
    rw [w044525, w044525 ψ, m₀, m₁]
    simp
  have w246706 : v395425 p l' * (2 * (j * v489123 η)) ≤ w530770 V (O.w779923 u) := by
    rw [hu.w779923]
    refine le_trans ?_ ((add_le_add le_rfl (w828581 _ _ _)).trans (w828581 _ _ _))
    rw [w659468, w206583, w419232 O h hG, (w403448.w740982 (hb.hp.v371112 hS)).1 _ (by simp),
      (w403448.w740982 (hb.hm.v371112 hS)).1 _ (by simp)]
    simp
  have w488929 : ∫ μ, (v034202 η' l' μ * v034202 η' l' μ : ℝ) ∂w099946 p +
      v384309 η' l' * ∫ μ, (v034202 η' l' μ : ℝ) ∂w099946 p ≤ w530770 ψ (O.w779923 u) := by
    rw [hu.w779923]
    refine le_trans ?_ ((add_le_add le_rfl (w828581 _ _ _)).trans (w828581 _ _ _))
    have hd : (Finsupp.single 0 1 : v954643 p) ≠ 0 := by simp
    have hθ : w485894 p fun _ => v384309 η' l' := w485894.const _
    have add := w828581 (O.Z.F (v034202 η' l') (Finsupp.single 0 1))
      (O.Z.F (v034202 η' l') (Finsupp.single 0 1)) (O.Z.F (fun _ => v384309 η' l') (Finsupp.single 0 1))
    rw [← O.Z.w793539 hψ hθ hd, O.Z.w418773 hψ hψ hd, O.Z.w418773 hψ hθ hd,
      O.Z.w418773 hψ (hψ.add hθ) hd, integral_mul_const, mul_comm] at add
    rw [w659468, w044525, w807459, (w403448.w740982 hψ).1 _ (w140190 0), w688438,
      O.Z.w418773 hψ (hb.hp.v371112 hS) hd,
      O.Z.w219161 hψ (hb.hm.v371112 hS) (w598981 zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.v008408 h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.w122488] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.w002167 h' hA hμ]
  rw [w964575, w787681.w779923, (w526243 h hG O.T (w669379 (w703280 h hG (w567730 i).symm hu.w414198))
    (w669379 ((w439369 h hG i).smul h hG (v384309 η' l')))).2.1, O.T.w827884,
    w346257.w442320 O h hG, w044525]
  refine le_trans ?_ (w828581 _ _ _)
  have b₁ := w828581 (O.w779923 u) (w452652 η' l' • V) ψ
  have b₂ := w828581 (O.w779923 n) (w452652 η' l' • V) ψ
  rw [w659468] at b₁ b₂
  rw [w659468, w346257.w549718, ← hV, ← w807459, w044525 _ (O.w779923 u), w044525 _ (O.w779923 n)]
  rw [w044525] at w246706 w488929
  rw [w673578 h', NNReal.coe_add] at w246706
  have r := (w452652 η' l').coe_nonneg
  have t := (v384309 η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left w246706 r, mul_le_mul_of_nonneg_left b₂ t,
    mul_le_mul_of_nonneg_left w902983 t, mul_le_mul_of_nonneg_left w899990 (mul_nonneg t r)]
structure w977758 (O : w787681 D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  w144888 : Φ ∈ w685684 G 1 {0, 1} (w452652 η' l')
  w779923 : O.w779923 Φ = w549718 O η' l' (v663444 0) (v663444 1)
  on : w964890 (w112442 p j 0 1) Φ
  w305471 : w623087 (w106172 W j) Φ (w964934 D η l j η' l')
  cut : v050344 (w835325 p j 0 1) Φ → v036057 W (v384309 η' l') u = Φ

theorem w645728 (hb : w265261 p η' l' w225239 w471001) (hS : MeasurableSet S) (hA : w247121 η' l' ⊆ S)
    (hu : w569116 O (v395425 p l') (S.indicator w225239) (S.indicator w471001) u) : ∃ Φ, w977758 O η' l' u Φ := by
  have w740982 := fun {a} (ha : w485894 p a) =>
    w935758 (η := η) (l := l) (j := j) (ϱ := v395425 p l') ha
  obtain ⟨C, up⟩ := v645221 D (by linarith [h.w868376]) (w740982 (hb.hp.v371112 hS))
    (w740982 (hb.hm.v371112 hS)) (v384309 η' l') hu.fix hu.w305471
    (ξ := w346257.w964934 D η l j η' l') (by
      rw [w346257.w964934, v201174, v201174]
      congr 1
      · exact w057658 D (w935758 (w107884 η' l'))
          (fun i => (w740982 (hb.hp.v371112 hS) i).v121055 measurable_const)
          (fun i _ μ hμ => (w241588 hb h' hA i hμ).1.symm) (w288083 0).w405995
      · exact w057658 D (w935758 (w485894.const 0))
          (fun i => (w740982 (hb.hm.v371112 hS) i).v121055 measurable_const)
          (fun i _ μ hμ => (w241588 hb h' hA i hμ).2.symm) (w288083 1).w405995)
  set w005195 := w346257.w549718 O η' l' (v663444 0) (v663444 1)
  set β : ℕ → ℕ → W.M.F := fun m N => w199037 (fun i => w964575 j (v384309 η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have w969483 := fun i => w346257.w859307 h hG h' hu.w414198 i
  have w414198 : ∀ m N, w160238 G 1 (w496734 {0, 1} (w452652 η' l')) (β m N) := fun m N =>
    w160238.w479518 h hG (fun i => w969483 (m + i)) N
  have low : ∀ m N, w225675 w005195 ^ 2 ≤ w530770 (O.w779923 (β m N)) w005195 := fun m N => by
    rw [hβ, w787681.w779923, w458104 h hG O.T fun i => w669379 (w969483 (m + i))]
    exact w372114 (fun i => w346257.v388482 h hG h' hb hS hA hu (m + i)) N
  have w596958 : ∀ m N, dist (O.w779923 (β m N)) w005195 ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [w346257.w834370 h, ← w346257.w442320 O h hG] at this
    rw [v758105, w864227]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have w000124 : ∀ m, Tendsto (fun N => O.w779923 (β m N)) atTop (𝓝 w005195) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun N => Real.le_sqrt_of_sq_le (by nlinarith [w596958 m N])) ε)
  have iso : ∀ {x y}, x ∈ w996485 G 1 → y ∈ w996485 G 1 → dist (O.w779923 x) (O.w779923 y) = dist x y :=
    fun hx hy => (w526243 h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (w000124 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (w669379 (w414198 0 _)) (w669379 (w414198 0 _))] using this
  have w144888 : Φ ∈ w685684 G 1 {0, 1} (w452652 η' l') :=
    mem_closure_of_tendsto lim (Eventually.of_forall (w414198 0))
  have w779923 : O.w779923 Φ = w005195 := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (w000124 0)
    simpa only [iso (w669379 (w414198 0 _)) (w685684.w314685 w144888)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← w779923, iso (w669379 (w414198 m _)) (w685684.w314685 w144888)] using
      tendsto_iff_dist_tendsto_zero.1 (w000124 m))
  have on : w964890 (w112442 p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := w084357 (p := p) (j := j) I
    refine (w822078 {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (w270718 _ N).2.2.2 _ ((w822078 {γ}).1.w014900 (w822078 {γ}).2) fun i _ _ e => ?_
    exact e ▸ w304570 hu.fix _ (m + i) γ I hγ
      (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, w144888, w779923, on, le_antisymm ?_ (w794165 _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [w596958 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, v036057 W (v384309 η' l') u = w831599 (w835325 p j 0 1) (w964575 j (v384309 η' l') u i) :=
      fun i => by rw [w705388 (w778791 i) hu.fix, w409777, w964575]
    have cone := w140289 (X := W.M.F) (w835325 p j 0 1)
    have h₁ : w225675 (v036057 W (v384309 η' l') u) ^ 2 ≤ w530770 Φ (v036057 W (v384309 η' l') u) :=
      w830136 lim fun N => w372114 (fun i => by
        rw [pr (0 + i)]; exact (w304560 cone.1 cone.2 _).2.1.ge) N
    have h₂ := (w304560 cone.1 cone.2 (w964575 j (v384309 η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := w346257.v388482 h hG h' hb hS hA hu 0
    rw [← w831599, ← pr 0] at h₂
    rw [show w346257.w549718 O η' l' (v663444 0) (v663444 1) = O.w779923 Φ from w779923.symm, w864227,
      (w526243 h hG O.T (w669379 (w969483 0)) (w685684.w314685 w144888)).2.2] at h₃
    have h₄ := v758105 Φ (v036057 W (v384309 η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith) (sq_nonneg _)))).symm
end w357961.w534253.w357961.w560388.w346257
