import P.M59694

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802.v468098
open w357961 w903466 v767560 w080701 w080701.w352282
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l η' l' : ℝ} {D : v873289 W} {G : w583508 W j}

class w652976 where
  S : Set ℝ
  w766448 : MeasurableSet S
variable [K : w652976]
def v034202 (η l : ℝ) : ℝ → ℝ≥0 := K.S.indicator (w080701.v034202 η l)
theorem w107884 (η l : ℝ) : w485894 p (v034202 η l) := (w080701.w107884 η l).v371112 K.w766448
section w397902
variable {w225239 w471001 : ℝ → ℝ≥0}
theorem w241588 (hb : w265261 p η' l' w225239 w471001) (h' : w080701.w478944 p η' l')
    (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    w662315 η l j (v395425 p l') (K.S.indicator w225239) i μ - v384309 η' l' =
        w662315 η l j (w452652 η' l') (v034202 η' l') i μ ∧
      w662315 η l j (v395425 p l') (K.S.indicator w471001) i μ - v384309 η' l' =
          w662315 η l j (w452652 η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : K.S.indicator w225239 μ - v384309 η' l' = v034202 η' l' μ := by
    by_cases hS : μ ∈ K.S <;> simp [v034202, hS, v₂]
  have minus : K.S.indicator w471001 μ - v384309 η' l' = 0 := by
    by_cases hS : μ ∈ K.S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [w673578 h']
  by_cases hw : μ ∈ w247121 η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [w662315, w609296, ite_apply, hw, lt, lt.ne]
    · simp [w662315, w609296, ite_apply, hw, plus, minus]
    · simp [w662315, w609296, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [w662315, w609296, ite_apply, hw, i₀, plus, minus]
theorem w002167 (hb : w265261 p η' l' w225239 w471001) (h' : w080701.w478944 p η' l') {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (K.S.indicator w225239 μ * v034202 η' l' μ : ℝ) =
        v034202 η' l' μ * v034202 η' l' μ + v384309 η' l' * v034202 η' l' μ := by
  by_cases hS : μ ∈ K.S
  · simpa [v034202, hS] using hb.w002167 h' (Set.subset_univ _) hμ
  · simp [v034202, hS]
end w397902

def w549718 (O : w787681 D η l G) (η' l' : ℝ) (a b : w617383 p j) : O.T.N.F :=
  w452652 η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (v034202 η' l') (w135277 a)
def w964934 (D : v873289 W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  v201174 D η l j (w452652 η' l') (v034202 η' l') (w694725 p j 0) ⊞₂ v201174 D η l j (w452652 η' l') 0 (w694725 p j 1)

variable [W.IsDense] (O : w787681 D η l G) (h : w080701.w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w442320 : w225675 (w549718 O η' l' (v663444 0) (v663444 1)) ^ 2 =
    w452652 η' l' ^ 2 * (2 * (j * v489123 η)) + ∫ μ, (v034202 η' l' μ * v034202 η' l' μ : ℝ) ∂w099946 p := by
  rw [w549718, w909958, w889675, mul_pow, w419232 O h hG, ← w206583 (O.Z.F _ _),
    O.Z.w418773 (w107884 η' l') (w107884 η' l') (w140190 0), O.v008408 h hG, w126598,
    ((w102173 O h hG (w140190 0) (w140190 1)).w740982 (w107884 η' l')).1 _ (w140190 0)]
  ring
omit hG in
theorem w834370 : w225675 (w964934 D η l j η' l') ^ 2 =
    w452652 η' l' ^ 2 * (2 * (j * v489123 η)) + ∫ μ, (v034202 η' l' μ * v034202 η' l' μ : ℝ) ∂w099946 p := by
  have zero : w485894 p 0 := w485894.const 0
  rw [← w206583, w964934, v201174, v201174, (w543219 D (w935758 (w107884 η' l')) (w935758 zero)
    (w935758 (w107884 η' l')) (w935758 zero) (w928487 zero_ne_one).w405995).2,
        ← v201174, ← v201174,
    w797418 h (w107884 η' l') (w107884 η' l') (w288083 0).w405995,
        w797418 h zero zero (w288083 1).w405995]
  simp
  ring

variable {O} (h' : w080701.w478944 p η' l') {w225239 w471001 : ℝ → ℝ≥0} {u : W.M.F}
include h'
theorem w859307 (hu : w160238 G 1 (w496734 {0, 1} (v395425 p l')) u) (i : ℕ) :
    w160238 G 1 (w496734 {0, 1} (w452652 η' l')) (w964575 j (v384309 η' l') u i) := by
  refine w703280 h hG (w567730 i) ?_
  have e : w496734 {0, 1} (w452652 η' l') = w496734 {0, 1} (v395425 p l') +
      (v384309 η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [w886486 zero_ne_one, w886486 zero_ne_one, w673578 h', smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (w703280 h hG (w567730 i).symm hu).box h hG ((w439369 h hG i).smul h hG (v384309 η' l'))

theorem v388482 (hb : w265261 p η' l' w225239 w471001)
    (hu : w569116 O (v395425 p l') (K.S.indicator w225239) (K.S.indicator w471001) u) (i : ℕ) :
    w225675 (w549718 O η' l' (v663444 0) (v663444 1)) ^ 2 ≤
            w530770 (O.w779923 (w964575 j (v384309 η' l') u i)) (w549718 O η' l' (v663444 0) (v663444 1)) := by
  have hψ := w107884 (p := p) η' l'
  have g₀ := w928487 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := w250976.1 g₀.w405995
  have w403448 := w102173 O h hG (w140190 0) (w140190 1)
  set V := O.G' (v663444 0) ⊞₂ O.G' (v663444 1) with hV
  set ψ := O.Z.F (v034202 η' l') (w135277 (v663444 0 : w617383 p j)) with w807459
  set n := w112213 W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * v489123 η)) ≤ w530770 (O.w779923 n) V := by
    rw [hV, w081957 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (w492002 O _ _)
    have f₀ := (w231176 h hG).eqv.v062926 u₀
    have f₁ := (w231176 h hG).eqv.v062926 u₁
    have par : _ + _ = _ := w044284 (W := W)
        (w576648 (w778791 i) (w297391 (w231176 h hG).eqv (w231176 h hG).eqv g₀.w405995))
    rw [w409777, (w778791 i).top, w044525,
        w326123 g₀.w405995 (f₀.mono (w918754 _ _)) (f₁.mono (w240671 _ _)),
      (w878789 ind).1, w437832 ind (w386961 u₀.1) (w866599 u₀.1) (w866599 u₁.1) f₁, w661912,
      w437832 ind.symm (w386961 u₁.1) (w866599 u₁.1) (w866599 u₀.1) f₀,
          (hG.w649889 h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.w649889 h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [w044525]
    linarith
  have n₂ : -∫ μ, (v034202 η' l' μ : ℝ) ∂w099946 p ≤ w530770 (O.w779923 n) ψ := by
    have m₀ := (O.v296260 h hG hψ (w229827 p j i) 0 0).2
    have m₁ := (O.v296260 h hG hψ (w229827 p j i) 1 0).2
    rw [(w299053 i).2.2 0 (by omega) (by omega), O.v008408 h hG] at m₀ m₁
    rw [hn, ← w409777, w806593 _ zero_ne_one, w787681.w779923,
      (w526243 h hG O.T (w669379 (w027719 h hG _ 0)) (w669379 (w027719 h hG _ 1))).2.1,
          w044525]
    refine le_trans (le_of_eq ?_) (w828581 _ _ _)
    rw [w044525, w044525 ψ, m₀, m₁]
    simp
  have c₁ : v395425 p l' * (2 * (j * v489123 η)) ≤ w530770 V (O.w779923 u) := by
    rw [hu.w779923]
    refine le_trans ?_ ((add_le_add le_rfl (w828581 _ _ _)).trans (w828581 _ _ _))
    rw [w659468, w206583, w419232 O h hG, (w403448.w740982 (hb.hp.v371112 K.w766448)).1 _ (by simp),
      (w403448.w740982 (hb.hm.v371112 K.w766448)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (v034202 η' l' μ * v034202 η' l' μ : ℝ) ∂w099946 p + v384309 η' l' * ∫ μ,
      (v034202 η' l' μ : ℝ) ∂w099946 p ≤
      w530770 ψ (O.w779923 u) := by
    rw [hu.w779923]
    refine le_trans ?_ ((add_le_add le_rfl (w828581 _ _ _)).trans (w828581 _ _ _))
    have hd : (Finsupp.single 0 1 : v954643 p) ≠ 0 := by simp
    have hθ : w485894 p fun _ => v384309 η' l' := w485894.const _
    have add := w828581 (O.Z.F (v034202 η' l') (Finsupp.single 0 1))
        (O.Z.F (v034202 η' l') (Finsupp.single 0 1))
      (O.Z.F (fun _ => v384309 η' l') (Finsupp.single 0 1))
    rw [← O.Z.w793539 hψ hθ hd, O.Z.w418773 hψ hψ hd, O.Z.w418773 hψ hθ hd, O.Z.w418773 hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [w659468, w044525, w807459, (w403448.w740982 hψ).1 _ (w140190 0), w688438,
      O.Z.w418773 hψ (hb.hp.v371112 K.w766448) hd,
          O.Z.w219161 hψ (hb.hm.v371112 K.w766448) (w598981 zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.v008408 h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.w122488] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [w002167 hb h' hμ]
  rw [w964575, w787681.w779923, (w526243 h hG O.T (w669379 (w703280 h hG (w567730 i).symm hu.w414198))
    (w669379 ((w439369 h hG i).smul h hG (v384309 η' l')))).2.1, O.T.w827884, w442320 O h hG,
        w044525]
  refine le_trans ?_ (w828581 _ _ _)
  have b₁ := w828581 (O.w779923 u) (w452652 η' l' • V) ψ
  have b₂ := w828581 (O.w779923 n) (w452652 η' l' • V) ψ
  rw [w659468] at b₁ b₂
  rw [w659468, w549718, ← hV, ← w807459, w044525 _ (O.w779923 u), w044525 _ (O.w779923 n)]
  rw [w044525] at c₁ c₂
  rw [w673578 h', NNReal.coe_add] at c₁
  have r := (w452652 η' l').coe_nonneg
  have t := (v384309 η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t,
      mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure w977758 (O : w787681 D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  w144888 : Φ ∈ w685684 G 1 {0, 1} (w452652 η' l')
  w779923 : O.w779923 Φ = w549718 O η' l' (v663444 0) (v663444 1)
  on : w964890 (w112442 p j 0 1) Φ
  w305471 : w623087 (w106172 W j) Φ (w964934 D η l j η' l')
  cut : v050344 (w835325 p j 0 1) Φ → v036057 W (v384309 η' l') u = Φ

theorem w645728 (hb : w265261 p η' l' w225239 w471001)
    (hu : w569116 O (v395425 p l') (K.S.indicator w225239) (K.S.indicator w471001) u) : ∃ Φ, w977758 O η' l' u Φ := by
  have hp : 3 ≤ p := by linarith [h.w868376]
  have w740982 := fun {a} (ha : w485894 p a) =>
      w935758 (η := η) (l := l) (j := j) (ϱ := v395425 p l') ha
  obtain ⟨C, up⟩ := v645221 D hp (w740982 (hb.hp.v371112 K.w766448)) (w740982 (hb.hm.v371112 K.w766448))
      (v384309 η' l') hu.fix hu.w305471
    (ξ := w964934 D η l j η' l') (by
      rw [w964934, v201174, v201174]
      congr 1
      · exact w057658 D (w935758 (w107884 η' l'))
          (fun i => (w740982 (hb.hp.v371112 K.w766448) i).v121055 measurable_const)
          (fun i _ μ hμ => (w241588 hb h' i hμ).1.symm) (w288083 0).w405995
      · exact w057658 D (w935758 (w485894.const 0))
          (fun i => (w740982 (hb.hm.v371112 K.w766448) i).v121055 measurable_const)
          (fun i _ μ hμ => (w241588 hb h' i hμ).2.symm) (w288083 1).w405995)
  set w005195 := w549718 O η' l' (v663444 0) (v663444 1)
  set β : ℕ → ℕ → W.M.F := fun m N => w199037 (fun i => w964575 j (v384309 η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have w414198 : ∀ m N, w160238 G 1 (w496734 {0, 1} (w452652 η' l')) (β m N) := fun m N =>
    w160238.w479518 h hG (fun i => w859307 h hG h' hu.w414198 (m + i)) N
  have low : ∀ m N, w225675 w005195 ^ 2 ≤ w530770 (O.w779923 (β m N)) w005195 := fun m N => by
    rw [hβ, w787681.w779923, w458104 h hG O.T fun i => w669379 (w859307 h hG h' hu.w414198 (m + i))]
    exact w372114 (fun i => v388482 h hG h' hb hu (m + i)) N
  have w596958 : ∀ m N, dist (O.w779923 (β m N)) w005195 ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [w834370 h, ← w442320 O h hG] at this
    rw [v758105, w864227]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have w000124 : ∀ m, Tendsto (fun N => O.w779923 (β m N)) atTop (𝓝 w005195) :=
      fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg)
        (fun N => Real.le_sqrt_of_sq_le (by nlinarith [w596958 m N])) ε)
  have iso : ∀ {x y}, x ∈ w996485 G 1 → y ∈ w996485 G 1 → dist (O.w779923 x) (O.w779923 y) = dist x y :=
      fun hx hy =>
    (w526243 h hG O.T hx hy).1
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
        fun i => by
      rw [w705388 (w778791 i) hu.fix, w409777, w964575]
    have cone := w140289 (X := W.M.F) (w835325 p j 0 1)
    have h₁ : w225675 (v036057 W (v384309 η' l') u) ^ 2 ≤ w530770 Φ (v036057 W (v384309 η' l') u) :=
      w830136 lim fun N => w372114 (fun i => by
          rw [pr (0 + i)]; exact (w304560 cone.1 cone.2 _).2.1.ge) N
    have h₂ := (w304560 cone.1 cone.2 (w964575 j (v384309 η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := v388482 h hG h' hb hu 0
    rw [← w831599, ← pr 0] at h₂
    rw [show w549718 O η' l' (v663444 0) (v663444 1) = O.w779923 Φ from w779923.symm, w864227,
      (w526243 h hG O.T (w669379 (w859307 h hG h' hu.w414198 0)) (w685684.w314685 w144888)).2.2] at h₃
    have h₄ := v758105 Φ (v036057 W (v384309 η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by linarith) (sq_nonneg _)))).symm

end w439130.E.w999802.v468098

end

end

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802.v468098
open w357961 w903466 v767560 w080701 w080701.w352282
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l η' l' : ℝ} {D : v873289 W} {G : w583508 W j}
variable [K : w652976]

variable [W.IsDense] {O : w787681 D η l G} (h : w080701.w478944 p η l) (hG : w767388 D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem w977758.w252960 (hΦ : w977758 O η' l' u Φ) : w521195 Φ := by
  obtain ⟨Ξ, w264715, R⟩ := w996925 W j 2
  have p₁ := w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η' l') (w107884 (p := p) η' l')
  have p₂ := w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η' l') (w485894.const (p := p) 0)
  have g₀ := w928487 (p := p) (j := j) zero_ne_one
  have w305471 : w623087 Ξ Φ (w964934 D η l j η' l') := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.w658189 (w297391 (w309439 p₁).eqv (w309439 p₂).eqv g₀.w405995))).trans hΦ.w305471
  simpa using w305471.w252960 R.w224517 ((w543049 R.w224517).box _ (R.w367966 D p₁ two_pos) _
      (R.w367966 D p₂ one_lt_two))
    (w973160 (w309439 p₁) (w309439 p₂) g₀.w405995) R.inv 0

include h hG
theorem w977758.move (hΦ : w977758 O η' l' u Φ) (g : w234091 p j) : w687699 _ w509575 g • Φ ∈ w685684 G g {0, 1} (w452652 η' l') ∧
    O.w779923 (w687699 _ w509575 g • Φ) = w549718 O η' l' (v099498 g 0) (v099498 g 1) ∧ (w308885 g 0 1).w662836 (w687699 _ w509575 g • Φ) := by
  refine ⟨by simpa using w685684.move h hG hΦ.w144888 g, ?_, by simpa [w036615.w662836, w308885] using hΦ.on⟩
  rw [w787681.w779923, ← w482659, ← O.T.w250846, ← w787681.w779923, hΦ.w779923, w549718, w549718,
      ← w472086 h hG g (w140190 0),
    ← w472086 h hG g (w140190 1), ← O.w844495 h hG (w107884 η' l') g (w140190 0)]
  simp only [w696799.w392085, w322504.w127528, w322504.w919229]

theorem w591387 (i : ℕ) :
    w549718 O η' l' (v663444 0 + v663444 (2 * i + 2)) (v663444 1 + v663444 (2 * i + 3)) ⊞₂ w549718 O η' l' (v663444 (2 * i + 2))
            (v663444 (2 * i + 3)) =
      w549718 O η' l' (v663444 0) (v663444 1) ⊞₂ w549718 O η' l' (v663444 (2 * i + 2)) (v663444 (2 * i + 3)) := by
  have hψ := w107884 (p := p) η' l'
  obtain ⟨b₀, b₁, b₂⟩ := w822786 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have w403448 : ∀ {a b : w617383 p j}, w135277 a ≠ 0 → w135277 b ≠ 0 →
      O.Z.w543273 (w452652 η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.w338977.cone.smul _ _ (w102173 O h hG ha hb)
  have ind := w618105 (w470425 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have w545244 : LinearIndependent (ZMod p) ![w135277 (v663444 0 : w617383 p j), w135277 (v663444 (2 * i + 2) : w617383 p j)] :=
    w618105 1 (by omega)
  have V := w323053 (O := O) h hG (w470425 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := w323053 (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.w649889 h j.le_succ).2.1
  have e := w629799 (w231176 h hG) (w231176 h hG) (w231176 h hG).eqv (w231176 h hG).eqv flat flat _ _
    ((w928487 zero_ne_one).v908891 (w928487 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
        (w288986 (by omega))).w405995
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, w864189, w864189, w964112, w964112] at V
  rw [w549718, w549718, w549718, w271259 hψ (w403448 (b₀ ▸ w479567 _ 0) (b₁ ▸ w479567 _ 1))
      (w403448 (w140190 _) (w140190 _)) ind (i := 0) (by simp [w486378, w688438])
          (by simp [w688438]),
    w271259 hψ (w403448 (w140190 _) (w140190 _)) (w403448 (w140190 _) (w140190 _)) w545244
        (i := 0)
      (by simp [w688438]) (by simp [w688438]), w486378, O.Z.w357752 hψ w545244, ← w658576,
          ← w658576, V]
  exact congrArg₂ (fun x y => w452652 η' l' • x ⊞₂ y) ((congrArg O.w779923 e).trans V'.symm) rfl

theorem w977758.flat (hΦ : w977758 O η' l' u Φ) (i : ℕ) :
    w687699 _ w509575 (w229827 p j i * w987911 p j i) • Φ ⊞₂ w687699 _ w509575 (w987911 p j i) • Φ =
    Φ ⊞₂ w687699 _ w509575 (w987911 p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := w299053 (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := w822786 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := w124516 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : v099498 (w229827 p j i * w987911 p j i) 0 = v663444 0 + v663444 (2 * i + 2) := by rw [w875652, c₀, ← a₀]
  have e₁ : v099498 (w229827 p j i * w987911 p j i) 1 = v663444 1 + v663444 (2 * i + 3) := by rw [w875652, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (w229827 p j i * w987911 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (w987911 p j i)
  have w821279 : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := w685684.v657442 h hG (w493899 (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := w685684.v657442 h hG (w493899 (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have w825593 := w685684.v657442 h hG (w493899 (g' := 1) c₀ c₁) m₂
  have sp : w467740 (w470425 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      w467740 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
        w094216 (1 : w234091 p j) hl
    have w124499 := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
        w094216 (w470425 p j i) hl
    refine w460078 ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and,
          forall_eq] at one w124499 ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at w124499
      exact ⟨⟨(Submodule.add_mem_iff_left _ w124499.2.1).1 w124499.1.1,
        (Submodule.add_mem_iff_left _ w124499.2.2).1 w124499.1.2⟩, w124499.2⟩
  rw [← dist_eq_zero, ← (w526243 h hG O.T (w685684.w314685 (w685684.v657442 h hG sp (w685684.box h hG w821279 m₃ m₄)))
      (w685684.w314685 (w685684.box h hG w821279 hΦ.w144888 w825593))).1, (w526243 h hG O.T (w685684.w314685 m₃) (w685684.w314685 m₄)).2.1,
    (w526243 h hG O.T (w685684.w314685 hΦ.w144888) (w685684.w314685 w825593)).2.1, dist_eq_zero]
  change O.w779923 _ ⊞₂ O.w779923 _ = O.w779923 _ ⊞₂ O.w779923 _
  rw [g₁, g₂, hΦ.w779923, e₀, e₁, c₀, c₁, w591387 h hG]

theorem w977758.v062926 (hΦ : w977758 O η' l' u Φ) : v050344 (w835325 p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, w278090⟩ := w084357 (p := p) (j := j) I
  replace w278090 := w278090 i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := w299053 (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := w124516 (p := p) (j := j) i
  have w494796 := w928487 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : w131897 → Γ}, w205776 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.w238273 hI w278090.symm w494796.v616128)
  have w511153 := w697222 (g := w987911 p j i) (by omega) c₂ c₃ c₄
  have cov' := w697222 (g := w229827 p j i * w987911 p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [w875652, c₂]; exact a₂ 0 (by omega) (by omega))
        (by rw [w875652, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [w875652, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := w348624 (w987911 p j i) zero_ne_one
  have is' := w348624 (w229827 p j i * w987911 p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [w875652, w875652, c₀, c₁, ← v099498, ← v099498, a₀, a₁, w864189, w864189, w964112, w964112] at is'
  have on : w964890 (w112442 p j (2 * i + 2) (2 * i + 3)) (w687699 _ w509575 (w987911 p j i) • Φ) :=
    w078698.1 ((w036615.w381547 (is.symm.trans w494796.is) w511153 _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • w687699 _ w509575 (w229827 p j i * w987911 p j i) • Φ = w687699 _ w509575 (w229827 p j i * w987911 p j i) • Φ :=
    w670696 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ w408325 hI w278090 (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [w497732] at e
  rw [fixed, on γ I hI w278090, hΦ.flat h hG i] at e
  have off := hΦ.on.v187697 (W := W) (w288986 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (w890365 (hΦ.w252960.g _) (w078698.2 on) (w673262.2 (off.g hI w278090))
      (w673262.2 off)).1,
    w661912, ← e, w661912, dist_self]

end w439130.E.w999802.v468098

end

end
