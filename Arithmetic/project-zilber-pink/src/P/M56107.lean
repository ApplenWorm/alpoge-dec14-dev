module

public import P.M72947
public import P.M13513

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w710531 w794165 w436754)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w439512
variable [W.IsDense] {ϱ w457498 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
  {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L)
include hγ hL
theorem w503833 (c : ℝ≥0) : v201174 D η l j (c * ϱ) (c • γ) L = c • v201174 D η l j ϱ γ L := by
  have e : w662315 η l j (c * ϱ) (c • γ) = c • w662315 η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, w662315]; split_ifs <;> simp [mul_add] <;> ring
  rw [v201174, v201174, e]; exact (w625531 (w935758 hγ) (fun _ => w485894.const 0) c hL).2.1
include hγ'
theorem w423351 : v201174 D η l j (ϱ + w457498) (γ + γ') L = v201174 D η l j ϱ γ L ⊞₂ v201174 D η l j w457498 γ' L := by
  have e : w662315 η l j (ϱ + w457498) (γ + γ') = w662315 η l j ϱ γ + w662315 η l j w457498 γ' := by
    funext i μ; simp only [Pi.add_apply, w662315]; split_ifs <;> simp [add_mul] <;> ring
  rw [v201174, v201174, v201174, e]; exact (w625531 (w935758 hγ) (w935758 hγ') 0 hL).1
theorem w570456 (h : w478944 p η l) :
    dist (v201174 D η l j ϱ γ L) (v201174 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂w099946 p := by
  rw [v758105, ← w206583, ← w206583, w797418 h hγ hγ hL, w797418 h hγ' hγ' hL, w797418 h hγ hγ' hL,
    ← (D.w470404 w509575).trans (D.w288990 (by have := h.w868376; omega)), w485894.w451501
        (D.B w509575).w122488 hγ hγ']
  ring
end w439512

private theorem w743615 {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 := by
  exact integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])
section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem w532896 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist
    (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]; simpa [← hx] using hr.sqrt
variable [w903466 X]
private theorem w826453 (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => w530770 (x n) b) atTop (𝓝 (w530770 a b)) := by
  exact (((w903466.w491093 (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem w369078 [v767560 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => w903466.w933315 _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem w759002 {K : Type} [Field K] {M : w322504.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, w623087 Ξ (x n)
        (y n)) : w623087 Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b))))
    fun n => ?_) (w794165 _ _ _)
  linarith [w436754 Ξ a (x n) b, w436754 Ξ (x n) (y n) b, w710531 Ξ a (x n), w710531 Ξ
      (y n) b,
    show w831518 Ξ (x n) (y n) = 0 from h n]
end Limits

section Helpers
variable [W.IsDense] {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L)
private theorem w324855 : (Finsupp.single 0 1 : v954643 p) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
include hL
private theorem w567540 (h : w478944 p η l) {ϱ γ} (hγ : w485894 p γ) {x : W.M.F}
    (hx : w623087 (w532075 W (j + 1) L) x (v201174 D η l j ϱ γ L)) : w521195 x := by
  have := (w623087.w117678 hL (by have := h.w868376; omega) (w935758 hγ) hx).1 0
  rwa [w903466.zero_smul', w360789] at this
end Helpers

namespace w787681
open _root_.w357961.w534253.w357961.w080701.w151609 hiding w503833
open w439512
variable [W.IsDense] (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w823148 : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨w485894.const 0, (hG.w649889 h j.le_succ).1, by simpa using (hG.w649889 h j.le_succ).2.2.1,
    fun L hL => by simp [w900365 h hG hL], by rw [O.Z.w646749 w324855, w360789, one_smul],
    fun L hL => (hG.w368337 h hL).2⟩
theorem v752160 : O.Lift 1 1 (w419586 G) := by
  exact ⟨w485894.const 1, hG.w628497 h, by simpa using hG.w310133 h,
      fun L hL => by simp [(hG.w351929 h hL).1],
    by rw [O.w586834 h hG (w140190 0), w688438, one_smul], fun L hL => (hG.w368337 h hL).1⟩
variable {O} {ϱ w457498 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : w583508 W (j + 1)}
theorem Lift.w610311 (hq : O.Lift ϱ γ q) {a : w617383 p j} (ha : w135277 a ≠ 0) :
    O.w779923 (q (w864189 a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (w135277 a) := by
  obtain ⟨g, rfl⟩ := w080288 ha
  have e := fun {x : w583508 W (j + 1)} (hx : Eqv x) => ((O.T.w250846 g _).trans (congrArg O.T.w779923.w392085
    ((w482659 g _).trans (hx.w371603 g (w140190 0))))).symm
  exact (e hq.w228972.eqv).trans ((congrArg _ hq.w779923).trans ((w127528 _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((w919229 _ _ _ _).trans
    (congrArg _ (e (hG.w649889 h j.le_succ).1.eqv).symm))
    (by rw [← w688438 (j := j) 0]; exact O.w844495 h hG hq.w740982 g (w140190 0)))))
theorem Lift.w414198 (hq : O.Lift ϱ γ q) (g : w234091 p j) (i : ℕ) : w160238 G g (Finsupp.single i ϱ) (q (w864189
    (v099498 g i))) := by
  exact w800500 h hG g i hq.w228972.eqv hq.le hq.w552201
private theorem Lift.v509008 (hq : O.Lift ϱ γ q) : q (w864189 (v663444 0)) ∈ w996485 G 1 := by
  simpa only [w981806] using (hq.w414198 h hG 1 0).v509008
theorem Lift.w360990 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') {L} (hL : w369767 L) :
    w530770 (q L) (q' L) = ϱ * w457498 * (j * v489123 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂w099946 p := by
  have pl := O.w992054 h hG (O.w721076 h hG 1 hq.w740982 w324855) (O.w721076 h hG 1 hq'.w740982 w324855) ϱ w457498
  simp only [w981806] at pl
  rw [Eqv.w360990 hq.w228972.eqv hq'.w228972.eqv (w575947 0) hL, ← O.w944127 h hG (hq.v509008 h hG) (hq'.v509008 h hG),
    hq.w779923, hq'.w779923, pl.1, O.Z.w418773 hq.w740982 hq'.w740982 w324855, O.v008408 h hG]
theorem Lift.v930172 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : w369767 L) :
    dist (q L) (q' L) = dist (v201174 D η l j ϱ γ L) (v201174 D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [v758105, ← w206583, hq.w360990 h hG hq hL, hq'.w360990 h hG hq' hL,
      hq.w360990 h hG hq' hL,
    w797418 h hq.w740982 hq.w740982 hL, w797418 h hq'.w740982 hq'.w740982 hL, w797418 h hq.w740982 hq'.w740982 hL]
theorem Lift.v633342 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[w099946 p] γ') {L}
    (hL : w369767 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.v930172 h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    w570456 hq.w740982 hq'.w740982 hL h, w743615 e]
theorem Lift.v791575 (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : w369767 L) :
    q (fun ω => β * L ω) = q L := by
  have hd : w117678 p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [w580187]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : w617383 p j := (β : ZMod (p ^ (j + 1))) • v663444 0 with w986238
  have ha : w135277 a ≠ 0 := by rw [w986238, w740991, w688438]; exact smul_ne_zero hd w324855
  have fa : w864189 a = fun ω => β * w864189 (v663444 0 : w617383 p j) ω := by rw [w986238]; exact w246463 (ι := w509575) _ _
  obtain ⟨g, hg⟩ := w080288 ha
  have w845128 : q (w864189 a) ∈ w996485 G 1 := hg ▸ (w160238.congr h hG (hq.w414198 h hG g 0) (by
    rw [w222033, w222033, hg, w981806, fa, w715882 (fun _ _ e => congrArg (β.1 * ·) e)
      fun _ _ e => (Units.mul_right_inj β).1 e] : _ = v821188 W w509575 1 (Finsupp.single 0 ϱ))).v509008
  obtain ⟨σ, rfl⟩ := w369767.conj (w575947 (j := j) 0) hL
  rw [← hq.w228972.eqv σ _ (w575947 0), show (fun ω => β.1 * w205776 σ (w864189 (v663444 0 : w617383 p j)) ω) = w205776 σ
      (w864189 a) by
    rw [fa]; rfl, ← hq.w228972.eqv σ _ (w501424 ha), O.w208921 h hG w845128 (hq.v509008 h hG) (by
    rw [hq.w610311 h hG ha, hq.w779923, w787681.G', w787681.G', fa,
      (hG.w649889 h j.le_succ).2.2.2.1 β _ (w575947 0), w986238, w740991, w688438,
          O.Z.w777231 hq.w740982 hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E := by
  exact ⟨hq.w740982.smul c, ⟨hq.w228972.eqv.smul c, fun E hE u hu =>
      (w126598 c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.w228972.w252960 E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL => by rw [w126598, hq.w552201 L hL]; push_cast; ring,
    by beta_reduce; rw [O.w827884 c, hq.w779923, w658576, smul_smul, O.Z.w306921 hq.w740982 c w324855],
    fun L hL => by
      rw [w503833 hq.w740982 hL c]
      exact (w550239 _ _ _ c).trans (by rw [(hq.w305471 L hL : w831518 _ _ _ = 0), mul_zero])⟩
private theorem Lift.w433596 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') {L} (hL : w369767 L) :
    w623087 (w532075 W (j + 1) L) (q L ⊞₂ q' L) (v201174 D η l j (ϱ + w457498) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.w763413
  have k := w802348 (D := D) hL hB
  rw [w423351 hq.w740982 hq'.w740982 hL]
  exact (w885876 k.1 (k.2.2.2.1 _ (w935758 hq.w740982)) (k.2.2.2.1 _
      (w935758 hq'.w740982))
    (hq.w305471 L hL) (hq'.w305471 L hL)).2 ((w797418 h hq.w740982 hq'.w740982 hL).trans
        (hq.w360990 h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') : O.Lift (ϱ + w457498)
    (γ + γ') fun E => q E ⊞₂ q' E := by
  have hN : ∀ L, w369767 L → w521195 (q L ⊞₂ q' L) := fun L hL =>
    w567540 hL h (hq.w740982.add hq'.w740982) (hq.w433596 h hG hq' hL)
  have pl := O.w992054 h hG (O.w721076 h hG 1 hq.w740982 w324855) (O.w721076 h hG 1 hq'.w740982 w324855) ϱ w457498
  simp only [w981806] at pl
  refine ⟨hq.w740982.add hq'.w740982, ⟨hq.w228972.eqv.box hq'.w228972.eqv, hN⟩, fun E E' hE => ?_, fun L hL => ?_,
    ?_, fun L hL => hq.w433596 h hG hq' hL⟩
  · have hS : w369767 (v908891 (fun ω => E ω + E' ω) E') := hE.w153800 id
    have pr := fun {Z} (w512847 : w369767 (v908891 Z E')) => w986775 w512847.v255836 (hq.w228972.w252960 _ w512847.v206528)
      (hq'.w228972.w252960 _ w512847.v206528) (hN _ w512847.v206528) (hq.w228972.eqv.v062926 w512847.v206528) (hq'.w228972.eqv.v062926 w512847.v206528)
      ((w401404.smul ϱ).v062926 hE.snd) ((w401404.smul w457498).v062926 hE.snd)
    beta_reduce
    rw [← w224828, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.w763413
    have k := w802348 (D := D) hL hB
    have u := (w885876 k.1 (k.2.2.2.1 _ (w935758 (hq.w740982.add hq'.w740982)))
      (k.2.2.2.1 _ (w935758 (ϱ := 1) (w485894.const 0)))
      (hq.w433596 h hG hq' hL) (hG.w368337 h hL).2).1.trans_eq
      (w797418 (γ' := 0) h (hq.w740982.add hq'.w740982) (w485894.const 0) hL)
    have lo := w828581 (G.up (j + 1) L) (q L) (q' L)
    rw [w044525 (G.up _ L) (q L), w044525 (G.up _ L) (q' L), w044525 (G.up _ L), hq.w552201 L hL,
      hq'.w552201 L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.w500710 h hG (hq.v509008 h hG) (hq'.v509008 h hG), hq.w779923, hq'.w779923, pl.2,
        O.Z.w793539 hq.w740982 hq'.w740982 w324855]
theorem w003433 {w142515 : ℕ → ℝ → ℝ≥0} {qs : ℕ → w583508 W (j + 1)} (hq : ∀ n, O.Lift ϱ (w142515 n)
    (qs n))
    (hγ : w485894 p γ) (e : Tendsto (fun n => ∫ μ, ((w142515 n μ : ℝ) - γ μ) ^ 2 ∂w099946 p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : w369767 L) => w532896 e fun n => w570456 (D := D) (ϱ := ϱ)
      (j := j) (hq n).w740982 hγ hL h
  have ql := fun {L} (hL : w369767 L) => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn => ((hq m).v930172 h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have w962180 := fun {L} (hL : w369767 L) => w759002 (ql hL) (dl hL) fun n => (hq n).w305471 _ hL
  refine ⟨fun L => limUnder atTop (qs · L), hγ, ⟨fun g E hE => ?_, fun E hE => w567540 hE h hγ
      (w962180 hE)⟩,
    fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => w962180 hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n => (hq n).w228972.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (w369078 (ql (hE.w153800 id).v206528) tendsto_const_nhds)
      ((w369078 (ql hE.v206528) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (w826453 (ql hL) _)
      (tendsto_const_nhds.congr fun n => ((hq n).w552201 L hL).symm)
  · exact tendsto_nhds_unique (O.T.w779923.w178083.continuous.tendsto _ |>.comp (ql (w575947 0)))
      ((w369078 tendsto_const_nhds (w532896 e fun n => by
        rw [O.Z.w407832 (hq n).w740982 hγ w324855, O.v008408 h hG])).congr fun n => (hq n).w779923.symm)
theorem Lift.v296260 (hq : O.Lift ϱ γ q) {L} (hL : w369767 L) :
    w530770 (w851296 W L) (q L) = ϱ * (j * v489123 η) + ∫ μ, (γ μ : ℝ) ∂w099946 p := by
  have top := (w022300 (p := p) (j := j) 1 0).top (W := W)
  have w377402 := (w758887 h hG 1 0).v509008
  have w098071 := (w520398 h hG 1 (Finsupp.single 0 (-1))).v509008
  have mG := (w769052 h hG 1 0).v509008
  have w097175 := O.w136977 h hG hq.w740982 0 0
  rw [w055356] at w098071
  simp only [w981806] at top w377402 mG
  rw [← top] at w377402
  have o := O.w500710 h hG w098071 w377402
  rw [w355368] at o
  rw [Eqv.w360990 w401404 hq.w228972.eqv (w575947 0) hL, ← top, ← O.w944127 h hG w377402 (hq.v509008 h hG), hq.w779923,
    w903466.w478944.w772878 ((w661912 _ _).trans (o.symm.trans O.T.w779923.w401747))
        (w903466.w478944.smul ?_ ϱ) ?_, w659468,
    O.w944127 h hG w377402 mG, w097175.1, if_pos rfl, top, (hG.w649889 h j.le_succ).2.2.2.2.1 _ (w575947 0),
        O.v008408 h hG]
  · rw [w903466.w478944, O.w944127 h hG mG w377402, O.w944127 h hG mG w098071, add_comm]
    exact w290553 (((hG.w649889 h j.le_succ).1.eqv.v062926 (w575947 0)).on (le_of_eq
        (w022300 1 0).symm))
  · rw [w903466.w478944, w044525, w044525 _ (O.w779923 _), w097175.1, w097175.2, add_neg_cancel]
end w787681

end w357961.w534253.w357961.w080701
