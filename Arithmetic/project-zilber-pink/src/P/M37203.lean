module

public import P.M88096

namespace w357961.w534253.w357961.w080701.w352282
export _root_.w357961.w080701.w352282 (v431133)
end w357961.w534253.w357961.w080701.w352282
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (v036057 w705388)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w352282
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w352282
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ} {D : v873289 W} {G : w583508 W j}

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem w372114 (h : ∀ i, c ≤ w530770 (u i) z) (N : ℕ) : c ≤ w530770 (w199037 u N) z := by
  refine le_trans ?_ ((w270718 u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  calc c * (N + 1) = ∑ _i ∈ Finset.range (N + 1), c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i
omit [v767560 X] in
theorem w830136 (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ w530770 (u i) z) : c ≤ w530770 x z := by
  have hc : Continuous fun y : X => w530770 y z := by unfold w530770 w225675; fun_prop
  exact ge_of_tendsto ((hc.tendsto x).comp lim) (Eventually.of_forall h)
end Cone

def w549718 (O : w787681 D η l G) (a b : w617383 p j) : O.T.N.F :=
  w452652 η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (v034202 η l) (w135277 a)
def w964934 (D : v873289 W) (η l : ℝ) (j : ℕ) : W.M.F :=
  v201174 D η l j (w452652 η l) (v034202 η l) (w694725 p j 0) ⊞₂ v201174 D η l j (w452652 η l) 0 (w694725 p j 1)

theorem w492002 (O : w787681 D η l G) (u u' : W.M.F) : w530770 u u' ≤ w530770 (O.w779923 u) (O.w779923 u') :=
  O.T.w779923.w572674 u u'
theorem w864227 (O : w787681 D η l G) (u : W.M.F) : w225675 (O.w779923 u) = w225675 u :=
  O.T.w779923.w785356 u
variable [W.IsDense] (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w231176 : w762319 (G.up (j + 1)) :=
  (hG.w649889 h j.le_succ).1
theorem w081957 {a b : ℕ} (hab : a ≠ b) :
    O.G' (v663444 a) ⊞₂ O.G' (v663444 b) = O.w779923 (G.up (j + 1) (w694725 p j a) ⊞₂ G.up (j + 1) (w694725 p j b)) := by
  have e := w684039 O h hG 1 hab
  rw [w151294, w853008 hab] at e
  exact e
theorem w102173 {a b : w617383 p j} (ha : w135277 a ≠ 0) (hb : w135277 b ≠ 0) : O.Z.w543273
    (O.G' a ⊞₂ O.G' b) := by
  exact O.Z.w338977.cone.box _ (O.w223809 h hG ha) _ (O.w223809 h hG hb)
theorem w170332 {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) : w225675 (G.up (j + 1) L) ^ 2 = j * v489123 η :=
    by
  rw [w583508.up]
  exact hG.w803044 h (hL.comp (w884073 j.le_succ))
theorem w823635 {L L' : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 (v908891 L L')) :
    w530770 (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  obtain ⟨u₁, w188269, ind⟩ := w250976.1 hL
  have n := w231176 h hG
  exact w145035 ind (n.w252960 _ u₁) (n.eqv.v062926 u₁) (n.eqv.v062926 w188269)
theorem w419232 : w225675 (O.G' (v663444 0) ⊞₂ O.G' (v663444 1)) ^ 2 = 2 * (j * v489123 η) := by
  have u := (w928487 (p := p) (j := j) zero_ne_one).w405995
  rw [w081957 O h hG zero_ne_one, w864227, w909958, w170332 h hG (w250976.1 u).1,
      w170332 h hG (w250976.1 u).2.1,
    w823635 h hG u]
  ring
theorem w442320 : w225675 (w549718 O (v663444 0) (v663444 1)) ^ 2 =
    w452652 η l ^ 2 * (2 * (j * v489123 η)) + ∫ μ, (v034202 η l μ * v034202 η l μ : ℝ) ∂w099946 p := by
  have hψ := w107884 (p := p) η l
  have k := ((O.Z.w338977.cone.smul (w452652 η l) _
    (w102173 O h hG (w140190 (p := p) (j := j) 0) (w140190 (p := p) (j :=
        j) 1))).w740982 hψ).1 _ (w140190 (p := p) (j := j) 0)
  rw [w549718, w909958, k, w889675, mul_pow, w419232 O h hG, ← w206583,
      O.Z.w418773 hψ hψ (w140190 (p := p) (j := j) 0), O.v008408 h hG]
  ring
omit hG in
theorem w834370 : w225675 (w964934 D η l j) ^ 2 =
    w452652 η l ^ 2 * (2 * (j * v489123 η)) + ∫ μ, (v034202 η l μ * v034202 η l μ : ℝ) ∂w099946 p := by
  obtain ⟨u₀, u₁, ind⟩ := w250976.1 (w928487 (p := p) (j := j) zero_ne_one).w405995
  have hψ := w107884 (p := p) η l
  have h0 : w485894 p (0 : ℝ → ℝ≥0) := w485894.const 0
  have n746359 : w762319 (v201174 D η l j (w452652 η l) (v034202 η l)) := w309439 fun i => w935758 hψ i
  have w523663 : w762319 (v201174 D η l j (w452652 η l) 0) := w309439 fun i => w935758 h0 i
  rw [w964934, w909958, ← w206583, ← w206583, w797418 h hψ hψ u₀, w797418 h h0 h0 u₁,
    w145035 ind (n746359.w252960 _ u₀) (n746359.eqv.v062926 u₀) (w523663.eqv.v062926 u₁)]
  simp only [Pi.zero_apply, NNReal.coe_zero, mul_zero, MeasureTheory.integral_zero]
  ring
theorem w027719 (g : w234091 p j) (a : ℕ) : w160238 G g (Finsupp.single a (-1)) ((w636091 w509575 g a).v480196 W) := by
  have e := w520398 h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rw [w055356, one_smul] at e
  simpa using e
omit [Fact p.Prime] [W.IsDense] h hG in
theorem w567730 (i : ℕ) : w467740 (w229827 p j i) {0, 1} = w467740 1 {0, 1} := by
  have e := (w299053 (p := p) (j := j) i).2.2
  exact w493899 (e 0 (by omega) (by omega)) (e 1 (by omega) (by omega))
theorem w439369 (i : ℕ) : w160238 G (w229827 p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (w112213 W j (2 * i + 2) (2 * i + 3)) := by
  rw [← w409777, w806593 _ zero_ne_one]
  exact (w027719 h hG _ 0).box h hG (w027719 h hG _ 1)
variable {O} {w225239 w471001 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem w859307 (hu : w160238 G 1 (w496734 {0, 1} (v395425 p l)) u) (i : ℕ) :
    w160238 G 1 (w496734 {0, 1} (w452652 η l)) (w964575 j (v384309 η l) u i) := by
  have hb := (w703280 h hG (w567730 i).symm hu).box h hG ((w439369 h hG i).smul h hG (v384309 η l))
  unfold w964575
  refine w703280 h hG (w567730 i) ?_
  convert hb using 1
  rw [w886486 zero_ne_one, w886486 zero_ne_one, w673578 h]
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      NNReal.coe_add]
  split_ifs <;> ring
theorem v388482 (hb : w265261 p η l w225239 w471001) (hS : MeasurableSet S) (hA : w247121 η l ⊆ S)
    (hu : w569116 O (v395425 p l) (S.indicator w225239) (S.indicator w471001) u) (i : ℕ) :
    w225675 (w549718 O (v663444 0) (v663444 1)) ^ 2 ≤ w530770 (O.w779923 (w964575 j (v384309 η l) u i)) (w549718 O (v663444 0) (v663444 1)) := by
  set g := w229827 p j i
  set n : ℕ → W.M.F := fun k => (w636091 w509575 g k).v480196 W
  set θ := v384309 η l
  have hψ := w107884 (p := p) η l
  have ha := hb.hp.v371112 hS
  have ha' := hb.hm.v371112 hS
  have e0 := w140190 (p := p) (j := j) 0
  have e1 := w140190 (p := p) (j := j) 1
  have sup : ∀ x y z : O.T.N.F, w530770 x z + w530770 y z ≤ w530770 (x ⊞₂ y) z := fun x y z => by
    simpa only [w044525 _ z] using w828581 z x y
  have w098071 : ∀ k, n k ∈ w996485 G g := fun k => w669379 (w027719 h hG g k)
  have w332101 : O.w779923 (w964575 j θ u i) = O.w779923 u ⊞₂ θ • (O.w779923 (n 0) ⊞₂ O.w779923 (n 1)) := by
    have a : O.w779923 (w964575 j θ u i) = O.w779923 u ⊞₂ O.w779923 (θ • w112213 W j (2 * i + 2) (2 * i + 3)) :=
      (w526243 h hG O.T (w669379 (w703280 h hG (w567730 i).symm hu.w414198))
        (w669379 ((w439369 h hG i).smul h hG θ))).2.1
    have b : O.w779923 (w112213 W j (2 * i + 2) (2 * i + 3)) = O.w779923 (n 0) ⊞₂ O.w779923 (n 1) := by
      rw [← w409777, w806593 _ zero_ne_one]; exact (w526243 h hG O.T (w098071 0) (w098071 1)).2.1
    rw [a, ← b]; exact congrArg _ (O.T.w779923.w547964 _ _)
  have w007508 : ∀ k m, m < 2 → w530770 (O.w779923 (n k)) (O.G' (v663444 m)) = if k = m then -(j * v489123 η) else 0 := by
    intro k m hm
    have w221899 := w479567 g m
    have on : ∀ {x : W.M.F},
        v050344 (w864189 (v099498 g m)) x → (w636091 w509575 g m).w662836 x := fun hx => hx.on (w022300 g m).ge
    have w345646 := on ((w231176 h hG).eqv.v062926 (w501424 w221899))
    rw [← (w299053 i).2.2 m (by omega) (by omega), w044525]
    refine ((w526243 h hG O.T (w669379 (w787681.w769052 h hG g m)) (w098071 k)).2.2).trans ?_
    split_ifs with w815056
    · subst w815056
      have e := w151609.w537782 h hG g k
      rw [(w151609.w290553 (on ((hG.w955512 h).eqv.v062926 (w501424 w221899)))).w828581 (w151609.w355368 _)
        (w151609.w290553 w345646), w044525 _ (w686899 _ _ _ _ _), (hG.w351929 h (w501424 w221899)).2.1] at e
      linarith
    refine w887121 ((w231176 h hG).w252960 _ (w501424 w221899)) w345646 ?_
    simp only [w036615.w932892, n, w636091, w036615.v480196, inv_smul_smul]
    refine (w622954 (w142571.w566887 le_top) : w964890 _ (w457746 W _)).v187697
        (Finset.disjoint_singleton.2 fun e => ?_)
    exact w815056 (w509575.injective (congrArg Prod.snd e : w509575 m = w509575 k)).symm
  have ms : ∀ k, w530770 (O.w779923 (n k)) (O.Z.F (v034202 η l) (w135277 (v663444 0 : w617383 p j))) =
      -(if k = 0 then ∫ μ, (v034202 η l μ : ℝ) ∂O.Z.m else 0) := fun k => by
    rw [← (w299053 i).2.2 0 (by omega) (by omega)]; exact (O.v296260 h hG hψ _ k 0).2
  have w806917 := w102173 O h hG e0 e1
  have w119351 : ∀ {γ}, w485894 p γ → ∀ {d : v954643 p},
      d ≠ 0 → w530770 (O.Z.F γ d) (O.G' (v663444 0) ⊞₂ O.G' (v663444 1)) = 0 :=
    fun hγ _ hd => (w044525 _ _).trans ((w806917.w740982 hγ).1 _ hd)
  have w884060 := hu.w779923
  rw [← w688438, ← w688438] at w884060
  have ind := w598981 (p := p) (one_ne_zero : (1 : ℕ) ≠ 0)
  rw [← w688438 (p := p) (j := j) 0, ← w688438 (p := p) (j := j) 1] at ind
  have bV : v395425 p l * w452652 η l * (2 * (j * v489123 η)) ≤
      w530770 (O.w779923 u) (w452652 η l • (O.G' (v663444 0) ⊞₂ O.G' (v663444 1))) := by
    rw [w884060]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [w335579, w206583, w419232 O h hG, w659468, w659468, w119351 ha e0, w119351 ha' e1]
    simp
  have w528889 : ∫ μ, (S.indicator w225239 μ * v034202 η l μ : ℝ) ∂O.Z.m ≤
      w530770 (O.w779923 u) (O.Z.F (v034202 η l) (w135277 (v663444 0 : w617383 p j))) := by
    rw [w884060]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [w126598, w044525 _ (O.Z.F (v034202 η l) _), w119351 hψ e0, O.Z.w418773 ha hψ e0,
        O.Z.w219161 ha' hψ ind]
    simp
  have bN : ∀ k, w452652 η l * ((if k = 0 then -(j * v489123 η) else 0) + if k = 1 then -(j * v489123 η) else 0) -
      (if k = 0 then ∫ μ,
          (v034202 η l μ : ℝ) ∂O.Z.m else 0) ≤ w530770 (O.w779923 (n k)) (w549718 O (v663444 0) (v663444 1)) := fun k => by
    refine le_trans ?_ (w828581 _ _ _)
    rw [w659468, ms k, ← w007508 k 0 (by norm_num), ← w007508 k 1 (by norm_num)]
    have := w828581 (O.w779923 (n k)) (O.G' (v663444 0)) (O.G' (v663444 1))
    have := (w452652 η l).coe_nonneg
    nlinarith
  have hm : O.Z.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := O.Z.w122488
  have hint : ∫ μ, (S.indicator w225239 μ * v034202 η l μ : ℝ) ∂O.Z.m =
      ∫ μ, (v034202 η l μ * v034202 η l μ : ℝ) ∂O.Z.m + θ * ∫ μ, (v034202 η l μ : ℝ) ∂O.Z.m := by
    rw [← integral_const_mul, ← integral_add (by simpa using (hψ.mul hψ).v425929 hm)
      ((hψ.v425929 hm).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ μ ∂O.Z.m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact hm] with μ hμ
    exact hb.w002167 h hA hμ
  have w844367 := w442320 O h hG
  rw [← O.v008408 h hG] at w844367
  have w277002 := bN 0
  have w747348 := bN 1
  simp only [if_true, if_false, one_ne_zero, zero_ne_one, zero_add, add_zero] at w277002 w747348
  have w019165 := mul_le_mul_of_nonneg_left (le_trans (add_le_add w277002 w747348) (sup _ _ _)) θ.coe_nonneg
  rw [w332101]
  refine le_trans ?_ (sup _ _ _)
  rw [w126598]
  have bu : _ ≤ w530770 (O.w779923 u) (w549718 O (v663444 0) (v663444 1)) := le_trans (add_le_add bV w528889) (w828581 _ _ _)
  rw [show ((v395425 p l : ℝ≥0) : ℝ) = w452652 η l + θ by rw [w673578 h, NNReal.coe_add], hint] at bu
  rw [w844367]
  ring_nf at bu w019165 ⊢
  linarith
structure w977758 (O : w787681 D η l G) (u Φ : W.M.F) : Prop where
  w144888 : Φ ∈ w685684 G 1 {0, 1} (w452652 η l)
  w779923 : O.w779923 Φ = w549718 O (v663444 0) (v663444 1)
  on : w964890 (w112442 p j 0 1) Φ
  w305471 : w623087 (w106172 W j) Φ (w964934 D η l j)
  cut : v050344 (w835325 p j 0 1) Φ → v036057 W (v384309 η l) u = Φ

theorem w645728 (hb : w265261 p η l w225239 w471001) (hS : MeasurableSet S) (hA : w247121 η l ⊆ S)
    (hu : w569116 O (v395425 p l) (S.indicator w225239) (S.indicator w471001) u) : ∃ Φ, w977758 O u Φ := by
  have hψ := w107884 (p := p) η l
  have ha := hb.hp.v371112 hS
  have ha' := hb.hm.v371112 hS
  obtain ⟨u₀, u₁, -⟩ := w250976.1 (w928487 (p := p) (j := j) zero_ne_one).w405995
  obtain ⟨C,
      hC⟩ := v645221 D (by linarith [h.w868376]) (w935758 ha) (w935758 ha')
          (v384309 η l) hu.fix
    hu.w305471 (ξ := w964934 D η l j) (by
      rw [w964934, v201174, v201174]
      congr 1
      · exact w057658 D (w935758 hψ) (fun i =>
          (w935758 ha i).v121055 measurable_const)
          (fun i hi μ hμ => (hb.v585129 h hA hi hμ).1.symm) u₀
      · exact w057658 D (w935758 (w485894.const 0)) (fun i => (w935758 ha' i).v121055
          measurable_const) (fun i hi μ hμ => (hb.v585129 h hA hi hμ).2.symm) u₁)
  set ξ := w549718 O (v663444 0) (v663444 1)
  set v := w964575 j (v384309 η l) u with w573381
  set b : ℕ → ℕ → W.M.F := fun m N => w199037 (fun i => v (m + i)) N
  set δ : ℕ → ℝ := fun N => √(C / (N + 1))
  have w841755 : ∀ m N, w160238 G 1 (w496734 {0, 1} (w452652 η l)) (b m N) :=
    fun m N => w160238.w479518 h hG (fun i => w859307 h hG hu.w414198 (m + i)) N
  have e : ∀ {X : Type} [MetricSpace X] [w903466 X] (x y : X),
      dist x y ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 - 2 * w530770 x y :=
    fun x y => by unfold w530770; ring
  have key : ∀ m N, dist (O.w779923 (b m N)) ξ ≤ δ N ∧
      ∀ z, w964890 (w112442 p j 0 1) z → w831518 (w106172 W j) z (w964934 D η l j) ≤ dist (b m N) z + 2 * δ N :=
          by
    intro m N
    obtain ⟨r, -, hr, hx⟩ := hC m N
    have lo : w225675 ξ ^ 2 ≤ w530770 (O.w779923 (b m N)) ξ := by
      show _ ≤ w530770 (O.T.w779923.w392085 (w199037 (fun i => w964575 j (v384309 η l) u (m + i)) N)) _
      rw [w458104 h hG O.T (fun i => w669379 (w859307 h hG hu.w414198 (m + i)))]
      exact w372114 (fun i => v388482 h hG hb hS hA hu (m + i)) N
    have c := (le_abs_self _).trans (w248048 (O.w779923 (b m N)) ξ)
    rw [w864227] at c
    have n := w834370 (D := D) (j := j) h
    rw [← w442320 O h hG] at n
    have := w603083 ξ
    have := w603083 (b m N)
    have : w225675 ξ ≤ w225675 (b m N) := by nlinarith
    have := pow_le_pow_left₀ (w603083 ξ) this 2
    refine ⟨Real.le_sqrt_of_sq_le (by rw [e, w864227]; linarith [sq_nonneg r]),
        fun z hz => (hx z hz).trans ?_⟩
    have : r ≤ δ N := (le_abs_self r).trans (Real.abs_le_sqrt (by linarith))
    rw [dist_comm]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto
        (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0))
    rwa [Real.sqrt_zero] at t
  have tg : ∀ m, Tendsto (fun N => O.w779923 (b m N)) atTop (𝓝 ξ) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun N => (key m N).1) hδ)
  have iso : ∀ m m' N N', dist (b m N) (b m' N') = dist (O.w779923 (b m N)) (O.w779923 (b m' N')) :=
    fun m m' N N' => (w526243 h hG O.T (w669379 (w841755 m N)) (w669379 (w841755 m' N'))).1.symm
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1
        (tg 0).cauchySeq ε hε).imp fun K hK a ha c hc => iso 0 0 a c ▸ hK a ha c hc)
  have all : ∀ m, Tendsto (b m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun N => (dist_triangle _ (b 0 N) _).trans (add_le_add
      ((iso m 0 N N).trans_le ((dist_triangle_right _ _ ξ).trans (add_le_add (key m N).1
          (key 0 N).1))) le_rfl))
      (by have := (hδ.add hδ).add (tendsto_iff_dist_tendsto_zero.1 hΦ); rwa [add_zero,
          add_zero] at this)
  have w111699 : O.w779923 Φ = ξ :=
      tendsto_nhds_unique ((O.T.w779923.w178083.continuous.tendsto Φ).comp hΦ) (tg 0)
  have w144173 : w964890 (w112442 p j 0 1) Φ := by
    intro g I' hg hd
    obtain ⟨m, hm⟩ := w084357 (p := p) (j := j) I'
    have cone := w822078 (X := W.M.F) {g}
    have fix : ∀ N, b m N = g • b m N := fun N => by
      have e := (w270718 (fun i => v (m + i)) N).2.2.2 _ (cone.1.w014900 cone.2) fun i _ => by
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
        exact w304570 hu.fix _ (m + i) g I' hg (Finset.disjoint_union_left.2 ⟨hd,
            hm _ (by omega)⟩)
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq] at e
      exact e.symm
    exact tendsto_nhds_unique (((continuous_const_smul g).tendsto Φ).comp (all m))
        ((all m).congr fix)
  refine ⟨Φ, ⟨mem_closure_of_tendsto hΦ (Eventually.of_forall (w841755 0)), w111699, w144173,
      le_antisymm (ge_of_tendsto'
    (by have := (tendsto_iff_dist_tendsto_zero.1 hΦ).add (hδ.const_mul 2); rwa [mul_zero,
        add_zero] at this)
      fun N => (key 0 N).2 Φ w144173) (w794165 _ _ _), fun w844814 => ?_⟩⟩
  have w067778 := w140289 (X := W.M.F) (w835325 p j 0 1)
  have w067306 : ∀ i, (w308885 (w229827 p j i) 0 1).top W = (w308885 (w229827 p j 0) 0 1).top W := fun i => by
    simp only [w036615.top]; rw [← w778791 i, ← w778791 0]
  have par : ∀ {y} i, v050344 (w835325 p j 0 1) y →
      w903466.w478944 ((w308885 (w229827 p j i) 0 1).top W) ((w308885 (w229827 p j i) 0 1).v480196 W) y :=
    fun i hy => w044284 (hy.on (le_of_eq (w778791 i).symm))
  have w490573 : ∀ y, v050344 (w835325 p j 0 1) y → ∀ i, w530770 (v i) y = w530770 (v 0) y := by
    suffices ∀ y, v050344 (w835325 p j 0 1) y → ∀ i,
        w530770 (v i) y = w530770 y u - v384309 η l * w530770 y ((w308885 (w229827 p j 0) 0 1).top W)
      from fun y hy i => by rw [this y hy, this y hy]
    intro y hy i
    have w978985 := par i hy
    unfold w903466.w478944 at w978985
    rw [w044525, ← w067306 i, w573381, w964575, ← w409777, ((par i hu.fix).symm.v391426 (v384309 η l)).w828581
      (w586972 (v431133 _) _) ((par i hy).symm.v391426 _), w659468]
    linear_combination (v384309 η l : ℝ) * w978985
  have nb : ∀ i, w225675 (v i) ≤ w225675 u + v384309 η l * w225675 ((w308885 (w229827 p j 0) 0 1).top W) := fun i => by
    rw [w573381, w964575, ← w409777, ← w067306 i, (w098175 (v431133 _)).1, ← w889675]
    simpa [w225675] using w933315 u (v384309 η l • (w308885 (w229827 p j i) 0 1).v480196 W) 0 0
  have pc := w304560 w067778.1 w067778.2 (v 0)
  set P := proj {y : W.M.F | v050344 (w835325 p j 0 1) y} (v 0)
  have w416208 : ∀ z : W.M.F, Continuous fun y => w530770 y z := fun z => by unfold w530770 w225675; fun_prop
  have w858668 : w225675 P ^ 2 ≤ w530770 Φ P :=
    ge_of_tendsto ((w416208 _).continuousAt.tendsto.comp hΦ) (Eventually.of_forall fun N => le_trans
        (le_of_eq (by
      rw [Finset.sum_congr rfl fun i _ => w490573 P pc.1 (0 + i), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul,
        pc.2.1]
      push_cast; field_simp)) ((w270718 (fun i => v (0 + i)) N).1 _))
  have w525492 : ∀ N,
      w225675 (b 0 N) ^ 2 ≤ w530770 (v 0) Φ + (w225675 u + v384309 η l * w225675 ((w308885 (w229827 p j 0) 0 1).top W)) *
      dist (b 0 N) Φ := by
    intro N
    have s := (w270718 (fun i => v (0 + i)) N).2.1
    rw [Finset.sum_congr rfl fun i _ => (show dist (b 0 N) (v (0 + i)) ^ 2 =
        w225675 (b 0 N) ^ 2 + w225675 (v (0 + i)) ^ 2 -
      2 * w530770 (v (0 + i)) (b 0 N) by rw [e, w044525]), Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at s
    have t : ∑ i ∈ Finset.range (N + 1), w530770 (v (0 + i)) (b 0 N) ≤ ∑ i ∈ Finset.range (N + 1),
        (w530770 (v 0) Φ + (w225675 u + v384309 η l * w225675 ((w308885 (w229827 p j 0) 0 1).top W)) * dist (b 0 N) Φ) :=
      Finset.sum_le_sum fun i _ => by
        have := w000746 (v (0 + i)) (b 0 N) Φ
        rw [w490573 Φ w844814] at this
        nlinarith [nb (0 + i), dist_nonneg (x := b 0 N) (y := Φ)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
    push_cast at s t
    have hN : (0 : ℝ) < N + 1 := by positivity
    field_simp at s
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have cn : Continuous (w225675 : W.M.F → ℝ) := by unfold w225675; fun_prop
  have t := tendsto_const_nhds (x := w530770 (v 0) Φ) |>.add
    ((tendsto_const_nhds (x := w225675 u + v384309 η l * w225675 ((w308885 (w229827 p j 0) 0 1).top W))).mul
      (tendsto_iff_dist_tendsto_zero.1 hΦ))
  rw [mul_zero, add_zero] at t
  have := le_of_tendsto_of_tendsto' (((cn.tendsto Φ).comp hΦ).pow 2) t w525492
  have := pc.2.2.2.2 Φ w844814
  have := e Φ P
  rw [w705388 (w778791 0) hu.fix (v384309 η l), w409777]
  show P = Φ
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith)
      (sq_nonneg _)))).symm
end w357961.w534253.w357961.w080701.w352282
