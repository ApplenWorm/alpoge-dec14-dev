module

public import P.M21783
public import P.M32343

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w439512
variable [W.IsDense] {ϱ w457498 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
  {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L)
include hγ hL
theorem w503833 (c : ℝ≥0) : v201174 D η l j (c * ϱ) (c • γ) L = c • v201174 D η l j ϱ γ L := by
  have w740982 := w935758 (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [v201174, v201174, ← (w625531 w740982 w740982 c hL).2.1]
  congr 1
  funext i μ
  simp only [w662315, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem w423351 : v201174 D η l j (ϱ + w457498) (γ + γ') L = v201174 D η l j ϱ γ L ⊞₂ v201174 D η l j w457498 γ' L := by
  rw [v201174, v201174, v201174, ← (w625531 (w935758 hγ) (w935758 hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [w662315, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem w570456 (h : w478944 p η l) :
    dist (v201174 D η l j ϱ γ L) (v201174 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂w099946 p := by
  have m := D.w550038
  rw [D.w288990 (by have := h.w868376; omega)] at m
  have := m.1
  rw [hγ.w451501 m.2.1 hγ', v758105, ← w206583, ← w206583, w797418 h hγ hγ hL, w797418 h hγ' hγ' hL,
    w797418 h hγ hγ' hL]
  ring
end w439512

private theorem w743615 {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem w532896 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [w903466 X]
private theorem w826453 (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => w530770 (x n) b) atTop (𝓝 (w530770 a b)) := by
  simpa only [Function.comp_def] using (w491093.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem w369078 [v767560 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (w327532.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem w759002 {K : Type} [Field K] {M : w322504.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, w623087 Ξ (x n) (y n)) : w623087 Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (w794165 _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := w436754 Ξ a (x n) b
    have h₂ := w436754 Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [w710531 Ξ a (x n), w710531 Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace w787681
open w151609 hiding w503833
open w439512
variable [W.IsDense] (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w823148 : O.Lift 1 0 (G.up (j + 1)) where
  w740982 := w485894.const 0
  w228972 := (hG.w649889 h j.le_succ).1
  le := by simpa using (hG.w649889 h j.le_succ).2.2.1
  w552201 L hL := by simpa using w900365 h hG hL
  w779923 := by rw [O.Z.w646749 (by simp), one_smul, w360789]
  w305471 L hL := (hG.w368337 h hL).2
theorem v752160 : O.Lift 1 1 (w419586 G) where
  w740982 := w485894.const 1
  w228972 := hG.w628497 h
  le := by simpa using hG.w310133 h
  w552201 L hL := by simpa using (hG.w351929 h hL).1
  w779923 := by rw [O.w586834 h hG (w140190 0), w688438, one_smul]
  w305471 L hL := (hG.w368337 h hL).1
variable {O} {ϱ w457498 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : w583508 W (j + 1)}
theorem Lift.w610311 (hq : O.Lift ϱ γ q) {a : w617383 p j} (ha : w135277 a ≠ 0) :
    O.w779923 (q (w864189 a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (w135277 a) := by
  obtain ⟨g, rfl⟩ := w080288 ha
  have move : ∀ {x : w583508 W (j + 1)}, Eqv x → O.T.b.w392085 g (O.w779923 (x (w864189 (v663444 0)))) = O.w779923 (x (w864189 (v099498 g 0))) :=
    fun hx => by rw [O.T.w250846, w482659, hx.w371603 g (w140190 0)]
  rw [← move hq.w228972.eqv, hq.w779923, ← O.w844495 h hG hq.w740982 g (w140190 0), w688438, G',  G',
    ← move (O.w823148 h hG).w228972.eqv, w696799.w392085, w127528, w919229]
  rfl
theorem Lift.w414198 (hq : O.Lift ϱ γ q) (g : w234091 p j) (i : ℕ) : w160238 G g (Finsupp.single i ϱ) (q (w864189 (v099498 g i))) :=
  w800500 h hG g i hq.w228972.eqv hq.le hq.w552201
theorem Lift.w360990 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') {L} (hL : w369767 L) :
    w530770 (q L) (q' L) = ϱ * w457498 * (j * v489123 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂w099946 p := by
  have d := w479567 (1 : w234091 p j) 0
  rw [hq.w228972.eqv.w360990 hq'.w228972.eqv (w501424 d) hL, ← O.w944127 h hG (hq.w414198 h hG 1 0).v509008 (hq'.w414198 h hG 1 0).v509008,
    hq.w610311 h hG d, hq'.w610311 h hG d,
    (O.w992054 h hG (O.w721076 h hG 1 hq.w740982 d) (O.w721076 h hG 1 hq'.w740982 d) _ _).1,
    O.Z.w418773 hq.w740982 hq'.w740982 d, O.v008408 h hG]
theorem Lift.v930172 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : w369767 L) :
    dist (q L) (q' L) = dist (v201174 D η l j ϱ γ L) (v201174 D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, v758105, v758105, ← w206583, ← w206583, ← w206583, ← w206583,
    hq.w360990 h hG hq hL, hq'.w360990 h hG hq' hL, hq.w360990 h hG hq' hL, w797418 h hq.w740982 hq.w740982 hL,
    w797418 h hq'.w740982 hq'.w740982 hL, w797418 h hq.w740982 hq'.w740982 hL]
theorem Lift.v633342 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[w099946 p] γ') {L} (hL : w369767 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.v930172 h hG hq' hL, ← sq_eq_zero_iff, w570456 hq.w740982 hq'.w740982 hL h,
    w743615 e]
theorem Lift.v791575 (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : w369767 L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : w131897 → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.w228972.eqv.comp (w546029 _)
  have d := w479567 (1 : w234091 p j) 0
  obtain ⟨σ, rfl⟩ := (w501424 d).conj hL
  refine (eqv σ _ (w501424 d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.w228972.eqv σ _ (w501424 d)))
  have hβ : w117678 p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (w791363 _).1 β.isUnit
  have d' : w135277 ((β : ZMod (p ^ (j + 1))) • v099498 (1 : w234091 p j) 0) ≠ 0 := by
    rw [w740991]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := w080288 d'
  have form : w864189 (v099498 g 0) = β.mulLeft ∘ w864189 (v099498 1 0) := by rw [hg]; exact w246463 _ _ _
  have theta : v821188 W w509575 g (Finsupp.single 0 (ϱ : ℝ)) = v821188 W w509575 (1 : w234091 p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [w222033, w222033, form]
    exact congrArg _ (w715882 (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (v099498 g 0) = O.G' (v099498 1 0) := by
    rw [G', form]
    exact congrArg O.w779923 ((hG.w649889 h j.le_succ).2.2.2.1 β _ (w501424 d))
  beta_reduce
  rw [← form]
  refine O.w208921 h hG ((hq.w414198 h hG g 0).congr h hG theta).v509008 (hq.w414198 h hG 1 0).v509008 ?_
  rw [hq.w610311 h hG (w479567 g 0), hq.w610311 h hG d, unit, hg, w740991, O.Z.w777231 hq.w740982 hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  w740982 := hq.w740982.smul c
  w228972 := ⟨hq.w228972.eqv.smul c, fun E hE => (hq.w228972.w252960 E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  w552201 L hL := by rw [w126598, hq.w552201 L hL, NNReal.coe_mul, mul_assoc]
  w779923 := by rw [O.w827884, hq.w779923, w658576, mul_smul, O.Z.w306921 hq.w740982 c (by simp)]
  w305471 L hL := by rw [w503833 hq.w740982 hL, w623087, w550239, hq.w305471 L hL, mul_zero]
private theorem Lift.w433596 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') {L} (hL : w369767 L) :
    w623087 (w532075 W (j + 1) L) (q L ⊞₂ q' L) (v201174 D η l j (ϱ + w457498) (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.w763413
  obtain ⟨w224517, -, -, w403448, -⟩ := w802348 (D := D) hL hB
  rw [w423351 hq.w740982 hq'.w740982 hL]
  exact (w885876 w224517 (w403448 _ (w935758 hq.w740982)) (w403448 _ (w935758 hq'.w740982)) (hq.w305471 L hL)
    (hq'.w305471 L hL)).2 (by rw [hq.w360990 h hG hq' hL, ← v201174, ← v201174, w797418 h hq.w740982 hq'.w740982 hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') : O.Lift (ϱ + w457498) (γ + γ') fun E => q E ⊞₂ q' E := by
  have w740982 := hq.w740982.add hq'.w740982
  have eqv := hq.w228972.eqv.box hq'.w228972.eqv
  have w252960 : ∀ L, w369767 L → w521195 (q L ⊞₂ q' L) := fun L hL => by
    simpa using (w623087.w117678 hL (by have := h.w868376; omega) (w935758 w740982) (hq.w433596 h hG hq' hL)).1 0
  have d := w479567 (1 : w234091 p j) 0
  have w779923 : O.w779923 (q (w864189 (v099498 1 0)) ⊞₂ q' (w864189 (v099498 1 0))) =
      (ϱ + w457498) • O.G' (v099498 1 0) ⊞₂ O.Z.F (γ + γ') (w135277 (v099498 (1 : w234091 p j) 0)) := by
    rw [O.w500710 h hG (hq.w414198 h hG 1 0).v509008 (hq'.w414198 h hG 1 0).v509008, hq.w610311 h hG d, hq'.w610311 h hG d,
      (O.w992054 h hG (O.w721076 h hG 1 hq.w740982 d) (O.w721076 h hG 1 hq'.w740982 d) _ _).2,
      O.Z.w793539 hq.w740982 hq'.w740982 d]
  refine ⟨w740982, ⟨eqv, w252960⟩, fun E E' hE => ?_, fun L hL => ?_, w688438 (p := p) (j := j) 0 ▸ w779923,
    fun L hL => hq.w433596 h hG hq' hL⟩
  ·
    have split : ∀ L, w369767 (v908891 L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + w457498) • w851296 W E' =
        (q L ⊞₂ ϱ • w851296 W E') ⊞₂ (q' L ⊞₂ w457498 • w851296 W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, v050344 E' (c • w851296 W E') := fun c => (w140289 E').1.smul c _ (w866599 hL.snd.1)
      rw [(w986775 hL.v255836 (hq.w228972.w252960 L hL.v206528) (hq'.w228972.w252960 L hL.v206528) (w252960 L hL.v206528) (hq.w228972.eqv.v062926 hL.v206528)
        (hq'.w228972.eqv.v062926 hL.v206528) (fix ϱ) (fix w457498)).2.2, w224828]
    exact (split _ (hE.w153800 id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.w414198 h hG 1 0).box h hG (hq'.w414198 h hG 1 0)).v509008
    have prod := (O.w992054 h hG (O.w721076 h hG 1 w740982 d) (O.w738910 h hG 1).zero (ϱ + w457498) 1).1
    rw [eqv.w360990 (O.w823148 h hG).w228972.eqv (w501424 d) hL, ← O.w944127 h hG mem (w769052 h hG 1 0).v509008, w779923]
    simpa using prod
theorem w003433 {w142515 : ℕ → ℝ → ℝ≥0} {qs : ℕ → w583508 W (j + 1)} (hq : ∀ n, O.Lift ϱ (w142515 n) (qs n))
    (hγ : w485894 p γ) (e : Tendsto (fun n => ∫ μ, ((w142515 n μ : ℝ) - γ μ) ^ 2 ∂w099946 p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have w209979 : ∀ L, w369767 L → Tendsto (fun n => v201174 D η l j ϱ (w142515 n) L) atTop (𝓝 (v201174 D η l j ϱ γ L)) :=
    fun L hL => w532896 e fun n => w570456 (hq n).w740982 hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : w583508 W (j + 1), ∀ L, w369767 L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (w209979 L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).v930172 h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).w228972.eqv g E hE] using lim _ (hE.w205776 g)
  · exact w622094.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).w228972.w252960 E hE)
  · refine tendsto_nhds_unique (w369078 (lim _ (hE.w153800 id).v206528) tendsto_const_nhds) ?_
    exact (w369078 (lim E hE.v206528) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (w826453 (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).w552201 L hL).symm
  · refine tendsto_nhds_unique (((w704508 O.T.w779923).continuous.tendsto _).comp (lim _ (w575947 0))) ?_
    refine (w369078 tendsto_const_nhds (w532896 e fun n => ?_)).congr fun n => (hq n).w779923.symm
    rw [O.Z.w407832 (hq n).w740982 hγ (by simp), O.v008408 h hG]
  · exact w759002 (lim L hL) (w209979 L hL) fun n => (hq n).w305471 L hL
theorem Lift.v296260 (hq : O.Lift ϱ γ q) {L} (hL : w369767 L) :
    w530770 (w851296 W L) (q L) = ϱ * (j * v489123 η) + ∫ μ, (γ μ : ℝ) ∂w099946 p := by
  have d := w479567 (1 : w234091 p j) 0
  have up := hG.w649889 h j.le_succ
  have is := w022300 (1 : w234091 p j) 0
  have low : ∀ u ∈ w996485 G 1, ϱ * w530770 u (G.up (j + 1) (w864189 (v099498 1 0))) +
      w530770 (O.w779923 u) (O.Z.F γ (w135277 (v099498 (1 : w234091 p j) 0))) ≤ w530770 u (q (w864189 (v099498 1 0))) := fun u hu => by
    rw [← O.w944127 h hG hu (hq.w414198 h hG 1 0).v509008, ← O.w944127 h hG hu (w769052 h hG 1 0).v509008, hq.w610311 h hG d,
      ← w659468]
    exact w828581 _ _ _
  have top := low _ (w758887 h hG 1 0).v509008
  have neg := low _ (w055356 (W := W) (1 : w234091 p j) 0 ▸ (w520398 h hG 1 _).v509008)
  have w224517 := (w636091 w509575 (1 : w234091 p j) 0).w224517 (W := W)
  have w403448 := (w224517.w584887 _).1 (w036615.w626181 ((up.1.eqv.v062926 (w501424 d)).on is.ge))
  have le := w224517.w572674 (q (w864189 (v099498 1 0)))
  obtain ⟨m₁, m₂⟩ := O.v296260 h hG hq.w740982 1 0 0
  have mG := up.2.2.2.2.1 _ (w501424 d)
  rw [ite_eq_left rfl, O.v008408 h hG] at m₁ m₂
  rw [is.top] at m₁ w403448 le
  rw [w044525 (G.up _ _), w044525 (G.up _ _), mG] at w403448
  rw [w044525 (q _), w044525 (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right w403448] at neg
  rw [w401404.w360990 hq.w228972.eqv (w501424 d) hL]
  linarith
end w787681

end w357961.w080701
