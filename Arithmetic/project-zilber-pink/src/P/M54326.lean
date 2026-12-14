module
public import P.M94726
public import P.M31024
public import P.M61418
public import P.M37203
public import P.M35367

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w158941
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem w008136 (ha : w849085 n a) (θ : ℝ≥0) : w849085 n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, w579418⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hmono m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [w579418 m hm']

omit [Fact p.Prime] in
theorem w894730 (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    w883580.v036057 p (fun μ => γ μ - θ) = fun μ => w883580.v036057 p γ μ - θ := by
  funext μ
  by_cases h : μ ∈ v383305 p <;> simp [w883580.v036057, Set.indicator, h]

theorem w945975 (ha : w849085 n a) (i : ℕ) : w485894 p (w883580.v036057 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem w005887 {Γ : Type} {Z : w131897 → Γ} {x y : W.M.F} (hx : v050344 Z x) (hy : v050344 Z y) : v050344 Z (x ⊞₂ y) :=
  fun g hg => by rw [w497732, hx g hg, hy g hg]

omit [W.IsDense] in
theorem w468558 (x : W.M.F) : w530770 (0 : W.M.F) x = 0 := by
  simp [w530770, w225675, dist_comm]


theorem w918754 {j : ℕ} : w704569 (w352282.w694725 p j 0) (w352282.w835325 p j 0 1) := fun _ _ h => congrArg Prod.fst h

theorem w240671 {j : ℕ} : w704569 (w352282.w694725 p j 1) (w352282.w835325 p j 0 1) := fun _ _ h => congrArg Prod.snd h

theorem w668317 {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 (j + 1) a) (hc : w849085 (j + 1) c) :
    w080701.w623087 (w352282.w106172 W j)
      (w255659 S (j + 1) a (w352282.w694725 p j 0) ⊞₂ w255659 S (j + 1) c (w352282.w694725 p j 1))
      (w901719 D (j + 1) (fun i => w883580.v036057 p (a i)) (w352282.w694725 p j 0) ⊞₂
        w901719 D (j + 1) (fun i => w883580.v036057 p (c i)) (w352282.w694725 p j 1)) := by
  have w586492 := w352282.w288083 (p := p) (j := j) 0
  have g1 := w352282.w288083 (p := p) (j := j) 1
  have w340815 : w352282.v893965 (w352282.w112442 p j 0 1) (w352282.w835325 p j 0 1) := w352282.w928487 (by norm_num)
  have hd : Disjoint ({w352282.w652317 p j 0} : Finset v642603) {w352282.w652317 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (w352282.w325307.1 h) (by norm_num)
  have w728289 : Indep (w352282.w694725 p j 0) (w352282.w694725 p j 1) := w586492.v255836 g1 hd
  have w891766 : Indep (w352282.w694725 p j 1) (w352282.w694725 p j 0) := g1.v255836 w586492 hd.symm
  have u0 := w586492.w405995
  have u1 := g1.w405995
  obtain ⟨Ξ, w264715, R⟩ := w352282.w996925 W j 2
  have ny := w309439 (D := D) (j := j + 1) (w945975 ha)
  have w479669 := w309439 (D := D) (j := j + 1) (w945975 hc)
  have fx : v050344 (w352282.w694725 p j 0) (w255659 S (j + 1) a (w352282.w694725 p j 0)) := (w005909 S ha).eqv.v062926 u0
  have fx' : v050344 (w352282.w694725 p j 1) (w255659 S (j + 1) c (w352282.w694725 p j 1)) := (w005909 S hc).eqv.v062926 u1
  have w971534 := ny.eqv.v062926 u0
  have w197121 := w479669.eqv.v062926 u1
  have w214124 := w352282.w599591 (W := W) u0
  have w778853 := w352282.w599591 (W := W) u1
  have w383868 : v050344 (w352282.w694725 p j 1) (0 : W.M.F) := fun g _ => w834850 g
  have n0 : w080701.w623087 Ξ (w255659 S (j + 1) a (w352282.w694725 p j 0))
      (w901719 D (j + 1) (fun i => w883580.v036057 p (a i)) (w352282.w694725 p j 0)) := by
    have h := w784825 S ha u0
    unfold w080701.w623087 at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (w340815.w658189 (fx.mono w918754))
      (w340815.w658189 (w971534.mono w918754)), w661912, w080701.w980544 w891766 w778853.1 w778853.2 w214124.2 fx w971534]
    exact h
  have n1 : w080701.w623087 Ξ (w255659 S (j + 1) c (w352282.w694725 p j 1))
      (w901719 D (j + 1) (fun i => w883580.v036057 p (c i)) (w352282.w694725 p j 1)) := by
    have h := w784825 S hc u1
    unfold w080701.w623087 at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (w340815.w658189 (fx'.mono w240671))
      (w340815.w658189 (w197121.mono w240671)), w080701.w980544 w728289 w214124.1 w214124.2 w778853.2 fx' w197121]
    exact h
  have w450000 := R.w117678 D _ (w945975 ha) _ u0 fun i _ ω ω' h => by simpa using congrFun h 0
  have w456038 := R.w117678 D _ (w945975 hc) _ u1 fun i _ ω ω' h => by simpa using congrFun h 1
  have w914462 : w530770 (w901719 D (j + 1) (fun i => w883580.v036057 p (a i)) (w352282.w694725 p j 0))
      (w901719 D (j + 1) (fun i => w883580.v036057 p (c i)) (w352282.w694725 p j 1)) = 0 := by
    have h := w352282.w437832 w728289 (ny.w252960 _ u0) w971534 w383868 w197121
    rwa [w360789, w468558] at h
  have w427806 : w530770 (w255659 S (j + 1) a (w352282.w694725 p j 0)) (w255659 S (j + 1) c (w352282.w694725 p j 1)) = 0 := by
    have h := w352282.w437832 w728289 ((w005909 S ha).w252960 _ u0) fx w383868 fx'
    rwa [w360789, w468558] at h
  have hn := (w885876 R.w224517 w450000 w456038 n0 n1).2 (by rw [w427806, w914462])
  unfold w080701.w623087 at hn ⊢
  rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _
    (w340815.w658189 (w005887 (fx.mono w918754) (fx'.mono w240671)))
    (w340815.w658189 (w005887 (w971534.mono w918754) (w197121.mono w240671)))] at hn
  exact hn

theorem w218675 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₀ E₁ : w131897 → ZMod (p ^ n)) :
    v896483 S n ![a, c] (fun ω => ![E₀ ω, E₁ ω]) = w255659 S n a E₀ ⊞₂ w255659 S n c E₁ := by
  unfold v896483
  rw [w352282.w540025]
  rfl

theorem w739008 {E₀ E₁ : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 E₀ E₁)) : w369767 fun ω => ![E₀ ω, E₁ ω] := by
  have h' := (w080701.w644385 (E₁ := E₀) (E₂ := E₁)).2 h
  convert h' using 2 with ω
  funext α
  fin_cases α <;> rfl

include S in
theorem w611837 (ha : w849085 n a) (θ : ℝ≥0) :
    v376252 p n a (fun i μ => a i μ - θ) - θ * v296260 p n (fun i μ => a i μ - θ) =
      v376252 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.w868376
  obtain ⟨hfin, hm, -⟩ := D.w550038
  unfold v376252 v296260
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := w945975 (p := p) ha i
  have hs : w485894 p fun μ => w883580.v036057 p (a i) μ - θ := hi.v121055 measurable_const
  simp only [w894730, w025060, w254600]
  rw [← D.w288990 hp, ← integral_const_mul, ← integral_sub]
  · congr 1
    funext μ
    rcases le_total (w883580.v036057 p (a i) μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · rw [NNReal.coe_sub h]
      ring
  · simpa using (hi.mul hs).v425929 (m := D.m) hm
  · simpa using (hs.v425929 (m := D.m) hm).const_mul (θ : ℝ)

theorem w870114 {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 (j + 1) a) (hc : w849085 (j + 1) c) (θ : ℝ≥0) :
    w080701.v036057 W θ (w255659 S (j + 1) a (w352282.w694725 p j 0) ⊞₂ w255659 S (j + 1) c (w352282.w694725 p j 1)) =
      w255659 S (j + 1) (fun i μ => a i μ - θ) (w352282.w694725 p j 0) ⊞₂
        w255659 S (j + 1) (fun i μ => c i μ - θ) (w352282.w694725 p j 1) := by
  have w586492 := w352282.w288083 (p := p) (j := j) 0
  have g1 := w352282.w288083 (p := p) (j := j) 1
  have w340815 : w352282.v893965 (w352282.w112442 p j 0 1) (w352282.w835325 p j 0 1) := w352282.w928487 (by norm_num)
  have w682478 : Disjoint ({w352282.w652317 p j 0} : Finset v642603) {w352282.w652317 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (w352282.w325307.1 h) (by norm_num)
  have w728289 : Indep (w352282.w694725 p j 0) (w352282.w694725 p j 1) := w586492.v255836 g1 w682478
  have u0 := w586492.w405995
  have u1 := g1.w405995
  have hp : 3 ≤ p := le_trans (by norm_num) S.w868376
  have ha' := w008136 ha θ
  have hc' := w008136 hc θ
  have hA : ∀ α, w849085 (j + 1) (![a, c] α) := Fin.forall_fin_two.2 ⟨ha, hc⟩
  have hA' : ∀ α, w849085 (j + 1) (![fun i μ => a i μ - θ, fun i μ => c i μ - θ] α) := Fin.forall_fin_two.2 ⟨ha', hc'⟩
  have hF := w739008 (n := j + 1) w340815.w405995
  have hu : v050344 (w352282.w835325 p j 0 1)
      (w255659 S (j + 1) a (w352282.w694725 p j 0) ⊞₂ w255659 S (j + 1) c (w352282.w694725 p j 1)) :=
    w005887 (((w005909 S ha).eqv.v062926 u0).mono w918754) (((w005909 S hc).eqv.v062926 u1).mono w240671)
  have w573381 : v050344 (w352282.w835325 p j 0 1) (w255659 S (j + 1) (fun i μ => a i μ - θ) (w352282.w694725 p j 0) ⊞₂
      w255659 S (j + 1) (fun i μ => c i μ - θ) (w352282.w694725 p j 1)) :=
    w005887 (((w005909 S ha').eqv.v062926 u0).mono w918754) (((w005909 S hc').eqv.v062926 u1).mono w240671)
  set u := w255659 S (j + 1) a (w352282.w694725 p j 0) ⊞₂ w255659 S (j + 1) c (w352282.w694725 p j 1) with w428303
  set v := w255659 S (j + 1) (fun i μ => a i μ - θ) (w352282.w694725 p j 0) ⊞₂
      w255659 S (j + 1) (fun i μ => c i μ - θ) (w352282.w694725 p j 1) with w895335
  have w465220 : ∀ i : ℕ, ∃ B : w036615, B.Is (w352282.w835325 p j 0 1) ∧ w352282.w964575 j θ u i = u ⊞₂ θ • B.v480196 W := by
    intro i
    have w656176 : w352282.v893965 (w352282.w112442 p j (2 * i + 2) (2 * i + 3)) (w352282.w835325 p j (2 * i + 2) (2 * i + 3)) :=
      w352282.w928487 (by omega)
    have hd : Disjoint (w352282.w112442 p j 0 1) (w352282.w112442 p j (2 * i + 2) (2 * i + 3)) :=
      w352282.w288986 ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨B, hB, hneg⟩ := (w352282.w012118 (W := W) w340815 w656176 hd).1
    exact ⟨B, hB, by rw [hneg]; rfl⟩
  have hK := w140289 (X := W.M.F) (w352282.w835325 p j 0 1)
  have w883150 : ∀ i, w080701.v036057 W θ u = w831599 (w352282.w835325 p j 0 1) (w352282.w964575 j θ u i) := by
    intro i
    obtain ⟨B, hB, hs⟩ := w465220 i
    rw [hs]
    exact w705388 hB hu θ
  have w050995 : ∀ i, w225675 (w080701.v036057 W θ u) ^ 2 ≤ w530770 (w352282.w964575 j θ u (0 + i)) (w080701.v036057 W θ u) := by
    intro i
    have h : w530770 (w352282.w964575 j θ u (0 + i)) (w831599 (w352282.w835325 p j 0 1) (w352282.w964575 j θ u (0 + i))) =
        w225675 (w831599 (w352282.w835325 p j 0 1) (w352282.w964575 j θ u (0 + i))) ^ 2 :=
      (w304560 hK.1 hK.2 (w352282.w964575 j θ u (0 + i))).2.1
    rw [w883150 (0 + i)]
    exact h.ge
  set ξ := w901719 D (j + 1) ((fun i => w883580.v036057 p (a i)) - fun _ _ => θ) (w352282.w694725 p j 0) ⊞₂
      w901719 D (j + 1) ((fun i => w883580.v036057 p (c i)) - fun _ _ => θ) (w352282.w694725 p j 1) with hξ
  obtain ⟨C, hC⟩ := w352282.v645221 D hp (w945975 (p := p) ha) (w945975 (p := p) hc) θ hu
    (w668317 S ha hc) hξ
  have w974735 : ∀ N : ℕ, w225675 (w080701.v036057 W θ u) ^ 2 ≤ w225675 ξ ^ 2 + C / (N + 1) := by
    intro N
    obtain ⟨r, -, hr, -⟩ := hC 0 N
    have h1 := w352282.w372114 (u := fun i => w352282.w964575 j θ u (0 + i)) w050995 N
    have h2 := (le_abs_self _).trans
      (w248048 (w199037 (fun i => w352282.w964575 j θ u (0 + i)) N) (w080701.v036057 W θ u))
    have w143865 : 0 ≤ w225675 (w080701.v036057 W θ u) := dist_nonneg
    have w055743 : 0 ≤ w225675 (w199037 (fun i => w352282.w964575 j θ u (0 + i)) N) := dist_nonneg
    have hb : w225675 (w080701.v036057 W θ u) ≤ w225675 (w199037 (fun i => w352282.w964575 j θ u (0 + i)) N) := by
      nlinarith
    nlinarith [sq_nonneg r, mul_self_le_mul_self w143865 hb]
  have hle : w225675 (w080701.v036057 W θ u) ^ 2 ≤ w225675 ξ ^ 2 := by
    have ht : Tendsto (fun N : ℕ => w225675 ξ ^ 2 + C * (1 / ((N : ℝ) + 1))) atTop (𝓝 (w225675 ξ ^ 2 + C * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N => by rw [mul_one_div]; exact w974735 N
  have w721897 : ∀ i, w485894 p (((fun i => w883580.v036057 p (a i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (w945975 ha i).v121055 measurable_const
  have w056674 : ∀ i, w485894 p (((fun i => w883580.v036057 p (c i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (w945975 hc i).v121055 measurable_const
  have w920957 : w225675 v ^ 2 = v376252 p (j + 1) (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) +
      v376252 p (j + 1) (fun i μ => c i μ - θ) (fun i μ => c i μ - θ) := by
    rw [← w206583, w895335, ← w218675 S (j + 1) _ _ (w352282.w694725 p j 0) (w352282.w694725 p j 1), w241033 S hA' hA' hF,
      Fin.sum_univ_two]
    rfl
  have w041178 : w225675 ξ ^ 2 = w225675 v ^ 2 := by
    rw [w920957, ← w206583, hξ, (w352282.w543219 D w721897 w056674 w721897 w056674 w340815.w405995).2,
      (w625531 (D := D) w721897 w721897 0 u0).2.2, (w625531 (D := D) w056674 w056674 0 u1).2.2, D.w288990 hp]
    simp only [v376252, w025060, w894730, Pi.sub_apply]
  obtain ⟨B, hB, hs⟩ := w465220 0
  have htop : B.top W = w851296 W (w352282.w835325 p j 0 1) := by
    unfold w036615.top w851296
    rw [show B.v910903 = Setoid.ker (w352282.w835325 p j 0 1) from Eq.symm hB]
  have hsum : B.top W ⊞₂ B.v480196 W = 0 := by
    rw [w661912]
    exact w352282.v431133 B
  have hip : w530770 (w352282.w964575 j θ u 0) v = w530770 u v - θ * w530770 (B.top W) v := by
    rw [hs]
    exact w114564.w257209 hsum (w352282.w044284 (w352282.w576648 hB hu))
      (w352282.w044284 (w352282.w576648 hB w573381)) θ
  have huv : w530770 u v = v376252 p (j + 1) a (fun i μ => a i μ - θ) + v376252 p (j + 1) c (fun i μ => c i μ - θ) := by
    rw [w428303, w895335, ← w218675 S (j + 1) a c (w352282.w694725 p j 0) (w352282.w694725 p j 1),
      ← w218675 S (j + 1) _ _ (w352282.w694725 p j 0) (w352282.w694725 p j 1), w241033 S hA hA' hF, Fin.sum_univ_two]
    rfl
  have w599514 : w530770 (B.top W) v = v296260 p (j + 1) (fun i μ => a i μ - θ) + v296260 p (j + 1) (fun i μ => c i μ - θ) := by
    obtain ⟨ℒ, hfl, hmem, -, w118788⟩ :=
      S.w500293 (n := j + 1) (E := ![w352282.w694725 p j 0, w352282.w694725 p j 1]) (w080701.w644385.2 w340815.w405995)
    have hF0 : w851296 W (w352282.w694725 p j 0) ∈ ℒ := hmem 0 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have w203289 : w851296 W (w352282.w694725 p j 1) ∈ ℒ := hmem 1 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hP0 := hmem 0 _ (w616143 S ha' (E := w352282.w694725 p j 0))
    have hP1 := hmem 1 _ (w616143 S hc' (E := w352282.w694725 p j 1))
    have w191182 : w530770 (w851296 W (w352282.w694725 p j 0)) (w255659 S (j + 1) (fun i μ => c i μ - θ) (w352282.w694725 p j 1)) = 0 :=
      w118788 0 1 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (w616143 S hc')
    have w344252 : w530770 (w851296 W (w352282.w694725 p j 1)) (w255659 S (j + 1) (fun i μ => a i μ - θ) (w352282.w694725 p j 0)) = 0 :=
      w118788 1 0 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (w616143 S ha')
    have e1 := hfl.add _ hF0 _ w203289 _ (hfl.box _ hP0 _ hP1)
    have e2 := hfl.add _ hP0 _ hP1 _ hF0
    have w694113 := hfl.add _ hP0 _ hP1 _ w203289
    rw [htop, show w352282.w835325 p j 0 1 = v908891 (w352282.w694725 p j 0) (w352282.w694725 p j 1) from rfl, (w878789 w728289).1, w895335,
      w044525 (w851296 W (w352282.w694725 p j 0) ⊞₂ w851296 W (w352282.w694725 p j 1)), e1, w044525 _ (w851296 W (w352282.w694725 p j 0)), e2,
      w044525 _ (w851296 W (w352282.w694725 p j 1)), w694113, w611898 S ha' u0, w611898 S hc' u1, w191182, w344252]
    ring
  have w800715 : w530770 (w352282.w964575 j θ u 0) v = w225675 v ^ 2 := by
    rw [hip, huv, w599514, w920957]
    have ga := w611837 S ha θ
    have gc := w611837 S hc θ
    linarith
  have hd : dist v (w831599 (w352282.w835325 p j 0 1) (w352282.w964575 j θ u 0)) ^ 2 ≤
      w225675 (w831599 (w352282.w835325 p j 0 1) (w352282.w964575 j θ u 0)) ^ 2 - (2 * w530770 (w352282.w964575 j θ u 0) v - w225675 v ^ 2) :=
    (w304560 hK.1 hK.2 (w352282.w964575 j θ u 0)).2.2.2.2 v w573381
  rw [← w883150 0, w800715] at hd
  have h2 : dist v (w080701.v036057 W θ u) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)).symm

end w883580.Cone.w158941
