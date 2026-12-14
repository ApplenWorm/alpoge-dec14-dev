module

public import P.M32292

namespace w357961.w534253.w357961.w080701.w623087
export _root_.w357961.w080701.w623087 (v419109)
end w357961.w534253.w357961.w080701.w623087
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w710531 w264918 v777704)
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

private theorem w929836 {X : Type} [MetricSpace X] [w903466 X] [v767560 X]
    {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : w903466.w478944 n n' a) (hb : w903466.w478944 n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + w225675 n ^ 2 + 2 * (w530770 n a - w530770 n b) := by
  rw [v758105, v758105, w909958, w044525 (a ⊞₂ n) b, w903466.w478944.w828581 h ha hb, w044525 b a,
    w044525 b n, w044525 a n]
  ring
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {η l : ℝ}

private theorem w148360 (η l : ℝ) (_ : ℕ) : w485894 p (w609296 η l) := by
  exact w856684 η l
private theorem w111790 (η l : ℝ) (_ : ℕ) : w485894 p (1 - w609296 η l) := by
  exact (w485894.const (p := p) 1).v121055 (w856684 (p := p) η l).1
private theorem w527523 {j : ℕ} {L : w131897 → ZMod (p ^ j)} (hL : w369767 L) :
    w688233 D η l j L ⊞₂ w744239 D η l j L = w851296 W L ∧ w530770 (w688233 D η l j L) (w744239 D η l j L) = 0 := by
  have w254759 : ∀ μ, w609296 η l μ = 0 ∨ w609296 η l μ = 1 := fun μ => by
    by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
  have hs := w625531 (D := D) (w111790 η l) (w148360 η l) 1 hL
  rw [w688233, w744239, ← hs.1, hs.2.2, ← w918709 hL]
  constructor
  · congr 1
    funext i μ
    rcases w254759 μ with h0 | h0 <;> simp [h0]
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (ae_of_all _ fun μ => by
      rcases w254759 μ with h0 | h0 <;> simp [h0])
variable {n : ℕ} {E E' : w131897 → ZMod (p ^ (n + 1))} (hE : w369767 (v908891 E E'))
private def w141667 (E E' : w131897 → ZMod (p ^ (n + 1))) : w131897 → ZMod (p ^ (n + 1)) :=
  w644145 E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem w257266 (E E' : w131897 → ZMod (p ^ (n + 1))) : w141667 E E' = w141667 E' E := by
  funext ω
  simp [w141667, w644145, w111980, w020511, v957874, w536684, ZMod.val_one, add_comm]
include hE
omit [W.IsDense] in
private theorem w596455 : w369767 (v908891 (w141667 E E') E') ∧ w369767 (v908891 (w141667 E E') E) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hE
  refine ⟨w401204 ((1 : ZMod p) : OnePoint (ZMod p)) hE, ?_⟩
  rw [w257266]
  exact w401204 ((1 : ZMod p) : OnePoint (ZMod p)) (w250976.2 ⟨h₂, h₁, h₁₂.symm⟩)
private theorem w267381 : w075987 W _ ![E, E'] = w075987 W _ ![w141667 E E', E] := by
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hE
  rw [w257266]
  refine Eq.trans ?_ (w933111.w267720 (W := W)
    (w549847 E' E ((1 : ZMod p) : OnePoint (ZMod p)))
    (w644385.2 (w250976.2 ⟨h₂, h₁, h₁₂.symm⟩))).symm
  unfold w075987
  rw [w441121, w441121]
  exact w661912 _ _
private theorem w890013 {𝒦 : Set W.M.F} (w209780 : w228368 D ![E, E'] 𝒦) :
    ∃ Y', w744239 D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, v050344 E x → w903466.w478944 (w744239 D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, w903466.w478944 (w744239 D η l _ E') Y' x) ∧
    w903466.w478944 (w744239 D η l _ E') Y' (w688233 D η l _ (w141667 E E')) := by
  obtain ⟨T, -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := w250976.1 (w596455 hE).1
  have w370372 : w762319 (w744239 D η l (n + 1)) := w309439 (w148360 η l)
  have w912468 : w762319 (w688233 D η l (n + 1)) := w309439 (w111790 η l)
  have ker : ∀ ω ω', v908891 E E' ω = v908891 E E' ω' ↔
      v908891 (w141667 E E') E' ω = v908891 (w141667 E E') E' ω' := fun ω ω' => by
    have := (w549847 E E' (1 : ZMod p)).v569334 ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, w521195 z ∧ B.w662836 z := fun z hz => ⟨w209780.w252960 z hz,
    ((w209780.fix z hz).mono (Z' := v908891 E E') fun ω ω' e =>
      funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have w393202 : w744239 D η l _ E ∈ 𝒦 := w209780.w901719 (w148360 η l) 0
  have w496766 : w744239 D η l _ E' ∈ 𝒦 := w209780.w901719 (w148360 η l) 1
  have w879939 : w688233 D η l _ E ∈ 𝒦 := w209780.w901719 (w111790 η l) 0
  have w566954 : w688233 D η l _ E' ∈ 𝒦 := w209780.w901719 (w111790 η l) 1
  have mF : w851296 W E ∈ 𝒦 := (w527523 (D := D) (η := η) (l := l) h₁).1 ▸ w209780.flat.box _ w879939 _ w393202
  have w871141 := w209780.flat.box _ mF _ w566954
  have sum : w744239 D η l _ E' ⊞₂ (w851296 W E ⊞₂ w688233 D η l _ E') = B.top W := by
    rw [w661912, w209780.flat.v084743 mF w566954 w496766, (w527523 h₂).1, hB.top, (w878789 h₁₂).1]
  obtain ⟨w224517, -, -, w990904⟩ := v387518 (on _ w496766) (on _ w871141) sum
  simp only [w224517.w584887] at w990904
  have w427920 : B.w662836 (w688233 D η l _ (w141667 E E')) :=
    ((w912468.eqv.v062926 h₃).mono fun ω ω' e => congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge
  refine ⟨_, w224517, fun x hx => (w990904 x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (w990904 x (on x hx).2).2 ?_, (w990904 _ w427920).2 ?_⟩
  · have := w828581 x (w851296 W E) (w688233 D η l _ E')
    rw [w044525 x (w688233 ..), w145035 h₁₂.symm (w912468.w252960 _ h₂) (w912468.eqv.v062926 h₂) hx] at this
    rw [hB.top, (w075432 h₁₂ hx).1, w044525 x (w744239 ..),
      w145035 h₁₂.symm (w370372.w252960 _ h₂) (w370372.eqv.v062926 h₂) hx]
    linarith
  · rw [← sum, w209780.flat.add _ w496766 _ w871141 _ hx]
  · obtain ⟨w896557, h'⟩ := w904035 D (w644385.2 (w596455 hE).1)
    have w775305 : ∀ {Z : w131897 → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (w141667 E E') Z → v050344 Z y →
        w530770 (w688233 D η l _ (w141667 E E')) y = 0 := fun h => w145035 h (w912468.w252960 _ h₃) (w912468.eqv.v062926 h₃)
    have w284285 : w688233 D η l _ (w141667 E E') ⊞₂ w688233 D η l _ E' = w688233 D η l _ E ⊞₂ w688233 D η l _ E' :=
      w373925 _ hE (w111790 η l)
    have cS : w688233 D η l _ (w141667 E E') ∈ w896557 := h'.w901719 (w111790 η l) 0
    have w597710 : w744239 D η l _ (w141667 E E') ∈ w896557 := h'.w901719 (w148360 η l) 0
    have top : B.top W = w851296 W (v908891 (w141667 E E') E') :=
      hB.top.trans (w715882 (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
    have e₁ : w530770 (w688233 D η l _ (w141667 E E')) (B.top W) = w225675 (w688233 D η l _ (w141667 E E')) ^ 2 := by
      rw [top, (w075432 h₃₂ (w912468.eqv.v062926 h₃)).1, ← (w527523 (D := D) (η := η) (l := l) h₃).1,
        h'.flat.add _ cS _ w597710 _ cS, w206583, (w527523 h₃).2, add_zero]
    have e₂ := w828581 (w688233 D η l _ (w141667 E E')) (w744239 D η l _ E)
      (w688233 D η l _ (w141667 E E') ⊞₂ w688233 D η l _ E')
    have e₃ := w828581 (w688233 D η l _ (w141667 E E')) (w688233 D η l _ (w141667 E E')) (w688233 D η l _ E')
    rw [w206583, w775305 h₃₂ (w912468.eqv.v062926 h₂)] at e₃
    rw [w775305 (w250976.1 (w596455 hE).2).2.2 (w370372.eqv.v062926 h₁)] at e₂
    rw [e₁, w775305 h₃₂ (w370372.eqv.v062926 h₂), ← (w527523 (D := D) (η := η) (l := l) h₁).1,
      w661912 (w688233 D η l _ E), w209780.flat.v084743 w393202 w879939 w566954, ← w284285]
    linarith
private theorem w940455 (c ϱ t : ℝ≥0) {x : W.M.F} (hx : v050344 E x) :
    (w225675 (c • w744239 D η l _ E) - w225675 x) ^ 2 + w225675 (c • w688233 D η l _ (w141667 E E')) ^ 2 +
      w225675 (ϱ • w744239 D η l _ E') ^ 2 ≤
      dist ((c • w688233 D η l _ (w141667 E E') ⊞₂ (c • w744239 D η l _ E ⊞₂ ϱ • w744239 D η l _ E'))
        ⊞₂ t • w075987 W _ ![E, E'])
        (x ⊞₂ t • w075987 W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := w250976.1 (w596455 hE).1
  have h₃₁ := (w250976.1 (w596455 hE).2).2.2
  have w370372 : w762319 (w744239 D η l (n + 1)) := w309439 (w148360 η l)
  have w912468 : w762319 (w688233 D η l (n + 1)) := w309439 (w111790 η l)
  obtain ⟨𝒦, w209780⟩ := w904035 D (w644385.2 hE)
  obtain ⟨Y', w224517, w439829, w560084, w674722⟩ := w890013 (η := η) (l := l) hE w209780
  have w224517 := w586972 w224517 ϱ
  have w919333 := (w674722.smul c).v391426 ϱ
  have w864074 := ((w439829 _ (w370372.eqv.v062926 h₁)).smul c).v391426 ϱ
  have w981479 := ((w560084 _ w209780.w267720).smul t).v391426 ϱ
  have w322294 := (w439829 x hx).v391426 ϱ
  have w044465 := w919333.box w224517 w864074
  have w775305 : ∀ {Z : w131897 → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → v050344 Z y →
      w530770 (ϱ • w744239 D η l _ E') y = 0 := fun h hy => by
    rw [w126598, w145035 h.symm (w370372.w252960 _ h₂) (w370372.eqv.v062926 h₂) hy, mul_zero]
  have w464974 := (w140289 _).1.smul c _ (w912468.eqv.v062926 h₃)
  have w387513 := (w140289 _).1.smul c _ (w370372.eqv.v062926 h₁)
  rw [← w903466.w478944.v084743 w224517 w919333 w864074, w661912 _ (t • _), ← w903466.w478944.v084743 w224517 w981479 w044465,
    w661912 (t • _), w929836 w224517 (w044465.box w224517 w981479) (w322294.box w224517 w981479),
    w044465.w772878 w224517 w981479, w322294.w772878 w224517 w981479, w919333.w772878 w224517 w864074, w775305 h₃₂ w464974, w775305 h₁₂ w387513,
    w775305 h₁₂ hx, add_zero, sub_self, mul_zero, add_zero, add_le_add_iff_right]
  obtain ⟨w896557, h'⟩ := w904035 D (w644385.2 (w596455 hE).2)
  have w922812 : c • w688233 D η l _ (w141667 E E') ∈ w896557 := h'.flat.smul c _ (h'.w901719 (w111790 η l) 0)
  have w117776 : c • w744239 D η l _ E ∈ w896557 := h'.flat.smul c _ (h'.w901719 (w148360 η l) 1)
  have mQ : t • w532075 W _ (w141667 E E') ∈ w896557 := h'.flat.smul t _ (h'.w596062 0)
  have w717005 : t • w532075 W _ E ∈ w896557 := h'.flat.smul t _ (h'.w596062 1)
  have w268104 := (w140289 _).1.smul t _ (w027643 (W := W) h₃).2
  have w568150 := (w140289 _).1.smul t _ (w027643 (W := W) h₁).2
  have split : t • w075987 W _ ![E, E'] = t • w532075 W _ (w141667 E E') ⊞₂ t • w532075 W _ E := by
    rw [w267381 hE, w075987, w441121, w658576]
    rfl
  have w502183 := h'.flat.box _ w922812 _ mQ
  rw [split, h'.flat.w593003 w922812 w117776 mQ w717005, w661912 x,
    ← (w408906 h₃₁ (h'.w252960 _ mQ) w268104 w568150 hx).2,
    (w986775 h₃₁ (h'.w252960 _ w502183) (h'.w252960 _ mQ) (h'.w252960 _ (h'.flat.box _ w502183 _ mQ))
      ((w140289 _).1.box _ w464974 _ w268104) w268104 ((w140289 _).1.box _ w387513 _ w568150)
      ((w140289 _).1.box _ w568150 _ hx)).1,
    w661912 (c • w688233 ..), dist_comm, w809199, add_comm, add_le_add_iff_left, w661912,
    ← w809199 (t • w532075 W _ E) x, ← w809199 (t • w532075 W _ E) (c • w744239 ..),
    dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h : w478944 p η l) {G : w583508 W (n + 1)} (hG : w767388 D η l (n + 1) G) {c ϱ : ℝ≥0} (w041845 : c ≤ ϱ)
include h hG w041845
private theorem w185798 : w623087 (w075987 W _ ![E, E']) (c • w851296 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • w688233 D η l _ (w141667 E E') ⊞₂ (c • w744239 D η l _ E ⊞₂ ϱ • w744239 D η l _ E')) := by
  have w745764 := (w250976.1 hE).2.1
  have w240064 := (w250976.1 (w596455 hE).1).1
  set s1 : OnePoint (ZMod p) := ((1 : ZMod p) : OnePoint (ZMod p)) with hs1
  have hL := (w250976.1 (w418397 hE s1).1).1
  have one : ∀ i, w485894 p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => w485894.const 1
  have hc := w816636 (D := D) (s := s1) (γ := c • (fun _ => 1 : ℕ → ℝ → ℝ≥0))
    (γ' := ϱ • (fun _ => w609296 η l : ℕ → ℝ → ℝ≥0)) (x := c • w851296 W (w339665 E E' s1))
    (y := ϱ • G E') hE (le_trans (by norm_num) h.w868376) (fun i => (one i).smul c)
    (fun i => (w148360 η l i).smul ϱ) ((w140289 _).1.smul c _ (w866599 hL.1))
    ((w140289 E').1.smul ϱ _ (hG.w228972.eqv.v062926 w745764))
    (by rw [(w625531 one one c hL).2.1, w918709 hL]; exact w623087.v419109 _ _)
    (by
      change w623087 (w532075 W _ E') _ (w901719 D _ _ E')
      rw [(w625531 (w148360 η l) (w148360 η l) ϱ w745764).2.1]
      exact (hG.w305471 E' w745764).smul ϱ)
  have w706694 : w339665 E E' s1 = fun ω => E ω + E' ω :=
    funext fun ω => by simp [hs1, w339665, ZMod.val_one]
  change w623087 _ _ (w901719 D _ _ (w141667 E E') ⊞₂ w901719 D _ _ E') at hc
  rw [(w625531 one one c w240064).2.1, w918709 w240064,
    (w625531 (w148360 η l) (w148360 η l) ϱ w745764).2.1,
    ← (w527523 (D := D) (η := η) (l := l) w240064).1, w706694] at hc
  refine hc.trans (w922032 (t := 0) ?_)
  congr 1
  change _ ⊞₂ ϱ • w744239 D η l _ E' = _
  set Y := w744239 D η l (n + 1)
  obtain ⟨K₁, hK₁⟩ := w904035 D (w644385.2 (w596455 hE).1)
  obtain ⟨K₂, hK₂⟩ := w904035 D (w644385.2 hE)
  have c₁ : w688233 D η l _ (w141667 E E') ∈ K₁ := (hK₁.w788873 (w111790 η l)).1
  have y₁ : Y (w141667 E E') ∈ K₁ ∧ Y E' ∈ K₁ := hK₁.w788873 (w148360 η l)
  have y₂ : Y E ∈ K₂ ∧ Y E' ∈ K₂ := hK₂.w788873 (w148360 η l)
  have w284285 : Y (w141667 E E') ⊞₂ Y E' = Y E ⊞₂ Y E' := w373925 s1 hE (w148360 η l)
  have split : ϱ • Y E' = c • Y E' ⊞₂ (ϱ - c) • Y E' := by
    rw [w224828, add_tsub_cancel_of_le w041845]
  have k₁ := hK₁.flat
  have k₂ := hK₂.flat
  rw [split, w658576, k₁.v084743 (k₁.smul c _ c₁) (k₁.smul c _ y₁.1)
      (k₁.box _ (k₁.smul c _ y₁.2) _ (k₁.smul _ _ y₁.2)),
    ← k₁.v084743 (k₁.smul c _ y₁.1) (k₁.smul c _ y₁.2) (k₁.smul _ _ y₁.2), ← w658576 c, w284285,
    w658576 c, k₂.v084743 (k₂.smul c _ y₂.1) (k₂.smul c _ y₂.2) (k₂.smul _ _ y₂.2)]
theorem w767388.w980146 {x : W.M.F} (hx : v050344 E x) :
    w530770 (c • w851296 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ w225675 (c • G E) * w225675 x := by
  obtain ⟨u, hu⟩ : ∃ u, u = c • w851296 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' := ⟨_, rfl⟩
  have hN := w185798 hE h hG w041845
  rw [← hu] at hN ⊢
  rw [w889675 c, (hG.w305471 E (w250976.1 hE).1).v008408.2.1, ← w889675 c]
  set a := w225675 (c • w744239 D η l _ E)
  have key : ∀ y, v050344 E y → (a - w225675 y) ^ 2 ≤ dist u y ^ 2 :=
    fun y hy => (Real.sq_sqrt (sq_nonneg _)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_ciInf fun t => (Real.sqrt_le_sqrt ((w940455 hE c ϱ t hy).trans'
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)))).trans
        (Real.sqrt_sq dist_nonneg).le).trans ((hN.w271828 y).symm.le.trans (w710531 _ _ _))) 2)
  by_contra! hlt
  have hδ : 0 < 2 * (w530770 u x - a * w225675 x) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) * (2 * (w530770 u x - a * w225675 x)) = w225675 u ^ 2 + 1 :=
    ⟨⟨_, div_nonneg (by positivity) hδ.le⟩, div_mul_cancel₀ _ hδ.ne'⟩
  have k := key (s • x) ((w140289 E).1.smul s x hx)
  rw [v758105, w889675 s x, w659468 s u x] at k
  nlinarith [k, hs, sq_nonneg a]
end w357961.w534253.w357961.w080701
