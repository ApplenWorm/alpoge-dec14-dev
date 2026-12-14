module

public import P.M70199
public import P.M28240
public import P.M37220

namespace w357961.w534253.w357961.w080701.w352282
export _root_.w357961.w080701.w352282 (w853008 w773520 w503970)
end w357961.w534253.w357961.w080701.w352282
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (v981940 w686456 w548543)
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
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ}

theorem w654768 (c : ZMod p) : w117678 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have hc : c.val < p ^ (j + 1) :=
    (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [w117678, ZMod.val_cast_of_lt hc, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem w174063 : w117678 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  have e : (((1 : ZMod p).val : ℕ) : ZMod (p ^ (j + 1))) = 1 := by rw [ZMod.val_one, Nat.cast_one]
  rw [← e, w654768]
theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b := by
  exact Finsupp.ext fun l => w142077 (a l) (b l)
theorem w740991 (c : ZMod (p ^ (j + 1))) (a : w617383 p j) : w135277 (c • a) = w117678 p 0 c • w135277 a := by
  exact Finsupp.ext fun l => w197875 c (a l)
theorem w618105 (g : w234091 p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![w135277 (v099498 g a), w135277 (v099498 g b)] := by
  obtain ⟨w774495, -, hb, -⟩ := w045009 (p := p) (n := j)
  have := (w598981 (p := p) h).map' (w774495 g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, w688438]
theorem w479567 (g : w234091 p j) (a : ℕ) : w135277 (v099498 g a) ≠ 0 := by
  simpa using (w618105 g (a := a) (b := a + 1) (by omega)).ne_zero 0
omit [Fact p.Prime] in
theorem w787545 {g : w234091 p j} {a b : ℕ} {x : w617383 p j} (h : x ∈ w467740 g {a, b}) :
    w704569 (w864189 x) (v908891 (w864189 (v099498 g a)) (w864189 (v099498 g b))) := by
  simp only [w467740, Finset.coe_pair, Set.image_pair] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  have e₁ : w864189 (v099498 g a) ω = w864189 (v099498 g a) ω' := congrArg Prod.fst e
  have e₂ : w864189 (v099498 g b) ω = w864189 (v099498 g b) ω' := congrArg Prod.snd e
  simp only [w864189, w964112, w246463] at e₁ e₂ ⊢
  rw [e₁, e₂]
abbrev w321856 (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def w252377 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, w321856 j (6 : ZMod p); 1, w321856 j (2 : ZMod p)]
theorem w057836 (h : w478944 p η l) : IsUnit (w321856 j (6 : ZMod p) - w321856 j (2 : ZMod p)) := by
  rw [w791363]
  intro z
  have e := w142077 (p := p) (w321856 j (6 : ZMod p) - w321856 j (2 : ZMod p)) (w321856 j (2 : ZMod p))
  rw [sub_add_cancel, z, zero_add, w654768, w654768] at e
  exact w976379 h (by linear_combination e)
theorem w282015 (h : w478944 p η l) : IsUnit (w252377 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, w252377, Matrix.det_fin_two_of]
  convert (w057836 (j := j) h).neg using 1
  ring
structure Base (g : w234091 p j) : Prop where
  w042391 : v099498 g 0 + w321856 j (6 : ZMod p) • v099498 g 1 = v663444 0
  two : v099498 g 0 + w321856 j (2 : ZMod p) • v099498 g 1 = v663444 1
  sp : w467740 g {0, 1} = w467740 1 {0, 1}

theorem w894557 (h : w478944 p η l) : ∃ g : w234091 p j, Base g := by
  obtain ⟨u, hu⟩ := w057836 (j := j) h
  set w550517 := w321856 j (6 : ZMod p)
  set c2 := w321856 j (2 : ZMod p)
  obtain ⟨Y, w948063⟩ : ∃ Y : w617383 p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (v663444 0 - v663444 1) := ⟨_, rfl⟩
  have hY : (w550517 - c2) • Y = v663444 0 - v663444 1 := by rw [w948063, smul_smul, ← hu, Units.mul_inv, one_smul]
  have w727708 := sub_add_cancel (v663444 0 : w617383 p j) (w550517 • Y)
  have e2 : v663444 0 - w550517 • Y + c2 • Y = v663444 1 := by linear_combination (norm := module) -hY
  have w : LinearIndependent (ZMod p)
      ![w135277 (v663444 0 - w550517 • Y + w550517 • Y), w135277 (v663444 0 - w550517 • Y + c2 • Y)] := by
    rw [w727708, e2, w688438, w688438]; exact w598981 zero_ne_one
  rw [w486378, w486378, w740991, w740991, w654768, w654768] at w
  obtain ⟨g, w586492, g1⟩ := w439512.w787784 (a := v663444 0 - w550517 • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      (by simpa using w)).1
  have e0 : v663444 0 ∈ w467740 (1 : w234091 p j) {0, 1} := w094216 1 (by simp)
  have e1 : v663444 1 ∈ w467740 (1 : w234091 p j) {0, 1} := w094216 1 (by simp)
  have w556062 : Y ∈ w467740 (1 : w234091 p j) {0, 1} := w948063 ▸ Submodule.smul_mem _ _ (sub_mem e0 e1)
  have w215507 : v099498 g 0 + w550517 • v099498 g 1 = v663444 0 := by rw [w586492, g1]; exact w727708
  have s2 : v099498 g 0 + c2 • v099498 g 1 = v663444 1 := by rw [w586492, g1]; exact e2
  have m : ∀ c, v099498 g 0 + c • v099498 g 1 ∈ w467740 g {0, 1} := fun c =>
    add_mem (w094216 g (by simp)) (Submodule.smul_mem _ c (w094216 g (by simp)))
  refine ⟨g, w215507, s2, w460078 ?_ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  · exact ⟨w586492 ▸ sub_mem e0 (Submodule.smul_mem _ _ w556062), g1 ▸ w556062⟩
  · exact ⟨by show v663444 0 ∈ w467740 g {0, 1}; rw [← w215507]; exact m _,
      by show v663444 1 ∈ w467740 g {0, 1}; rw [← s2]; exact m _⟩
namespace Base
variable {g : w234091 p j} (hg : Base g)
include hg
theorem w113641 : w694725 p j 0 = fun ω => w864189 (v099498 g 0) ω + w321856 j (6 : ZMod p) * w864189 (v099498 g 1) ω := by
  funext ω
  show w864189 (v663444 0) ω = _
  rw [← hg.w042391]
  simp only [w864189, w964112, w246463]
theorem w901984 : w694725 p j 1 = fun ω => w864189 (v099498 g 0) ω + w321856 j (2 : ZMod p) * w864189 (v099498 g 1) ω := by
  funext ω
  show w864189 (v663444 1) ω = _
  rw [← hg.two]
  simp only [w864189, w964112, w246463]
theorem w325211 : v957874 (w252377 p j 0) ![w864189 (v099498 g 0), w864189 (v099498 g 1)] = w694725 p j 0 := by
  rw [hg.w113641]
  funext ω
  simp [v957874, w252377, Fin.sum_univ_two]
theorem w317746 : v957874 (w252377 p j 1) ![w864189 (v099498 g 0), w864189 (v099498 g 1)] = w694725 p j 1 := by
  rw [hg.w901984]
  funext ω
  simp [v957874, w252377, Fin.sum_univ_two]
theorem w966344 : w704569 (v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) (w835325 p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), v099498 g l ∈ w467740 (1 : w234091 p j) {0, 1} := fun l hl =>
    hg.sp ▸ w094216 g hl
  intro ω ω' e
  exact Prod.ext (w787545 (m 0 (by simp)) ω ω' e) (w787545 (m 1 (by simp)) ω ω' e)
theorem w371281 : w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  have e := congrArg w135277 hg.w042391
  have d : w117678 p 0 (w321856 j (6 : ZMod p)) = 6 := w654768 _
  rw [w486378, w740991, d, w688438] at e
  exact e
theorem w848412 : w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  have e := congrArg w135277 hg.two
  have d : w117678 p 0 (w321856 j (2 : ZMod p)) = 2 := w654768 _
  rw [w486378, w740991, d, w688438] at e
  exact e
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem w173688 {a : w131897 → Γ} {b : w131897 → Δ} {c : w131897 → Θ} (h : w369767 (v908891 (v908891 a b) c)) :
    w369767 (v908891 b (v908891 a c)) := by
  exact w879404 h (((Equiv.prodComm Γ Δ).prodCongr (Equiv.refl Θ)).trans
    (Equiv.prodAssoc Δ Γ Θ)).bijective
theorem w185264 [W.IsDense] [AddCommGroup Γ] {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • w851296 W E) {L A : w131897 → Γ} {Y : w131897 → Δ} (h : w369767 (v908891 (v908891 L Y) A))
    {y : W.M.F}
    (hN : w521195 y) (hy : v050344 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • w851296 W A = (y ⊞₂ x L) ⊞₂ ϱ • w851296 W A := by
  obtain ⟨w600288, w871664, i⟩ := w250976.1 h
  have hL := (w250976.1 w600288).1
  have w031146 : Indep L A := i.mono (w918754 L Y) fun _ _ e => e
  have iY := (w250976.1 (w173688 h)).2.2
  have w427552 : v050344 (v908891 L A) (ϱ • w851296 W A) :=
    ((w140289 A).1.smul ϱ _ (w866599 w871664.1)).mono (w240671 L A)
  rw [← (w408906 iY hN hy ((hx.v062926 (w250976.1 (w082672 (w250976.2
      ⟨hL, w871664, w031146⟩))).1).mono fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e) w427552).2,
    ← (w408906 iY hN hy ((hx.v062926 hL).mono (w918754 L A)) w427552).2,
    (w548543 hx hle hL w031146 fun a => a : x (fun ω => L ω + A ω) ⊞₂ _ = _)]

private theorem w790023 [W.IsDense] {x y : (w131897 → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : w762319 x) (hy : w762319 y) (lx : Le x fun E => ϱ • w851296 W E) (ly : Le y fun E => ϱ • w851296 W E)
    {E₁ E₂ A : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 (v908891 E₁ E₂) A)) {τ : w328301}
    (t₁ : w205776 τ E₁ = fun ω => E₁ ω + A ω) (t₂ : w205776 τ E₂ = E₂) (w563421 : w205776 τ A = A)
    (v : OnePoint (ZMod p)) :
    τ • (w501155 x y E₁ E₂ v ⊞₂ ϱ • w851296 W A) = w501155 x y E₁ E₂ v ⊞₂ ϱ • w851296 W A := by
  obtain ⟨u, w871664, i⟩ := w250976.1 hE
  obtain ⟨l, c, -⟩ := w418397 (p := p) u v
  obtain ⟨w977210, w259060, -⟩ := w250976.1 l
  rw [w497732, smul_comm τ ϱ, w700113 τ w871664.1, w563421, w501155, w497732, hx.eqv τ _ w977210, hy.eqv τ _ w259060]
  cases v with
  | infty =>
    erw [t₁, t₂]
    exact w185264 hy.eqv ly hE (hx.w252960 _ w977210) (hx.eqv.v062926 w977210)
  | coe s =>
    have t : w205776 τ (w339665 (p := p) E₁ E₂ s) = fun ω => w339665 (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω => by
        have a : E₁ (τ.1.symm ω) = E₁ ω + A ω := congrFun t₁ ω
        have b : E₂ (τ.1.symm ω) = E₂ ω := congrFun t₂ ω
        show E₁ (τ.1.symm ω) + _ * E₂ (τ.1.symm ω) = E₁ ω + _ * E₂ ω + A ω
        rw [a, b]
        ring
    rw [t, show w205776 τ (w734374 (p := p) E₁ E₂ s) = _ from t₂, w661912 (x _), w661912 (x _)]
    exact w185264 hx.eqv lx (w250976.2 ⟨l, w871664, i.mono c fun _ _ e => e⟩)
      (hy.w252960 _ w259060) (hy.eqv.v062926 w259060)
end Shift

variable {D : v873289 W} {G : w583508 W j}
structure w569116 (O : w787681 D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : v050344 (w835325 p j 0 1) u
  w414198 : w160238 G 1 (w496734 {0, 1} c) u
  w779923 : O.w779923 u = c • (O.G' (v663444 0) ⊞₂ O.G' (v663444 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  w305471 : w623087 (w106172 W j) u (v201174 D η l j c a (w694725 p j 0) ⊞₂ v201174 D η l j c a' (w694725 p j 1))
  shift : ∃ τ : w328301, w205776 τ (w694725 p j 0) = (fun ω => w694725 p j 0 ω + w694725 p j 2 ω) ∧
    w205776 τ (w694725 p j 1) = (fun ω => w694725 p j 1 ω + w694725 p j 2 ω) ∧ w205776 τ (w694725 p j 2) = w694725 p j 2 ∧
    τ • (c • w851296 W (w694725 p j 2) ⊞₂ u) = c • w851296 W (w694725 p j 2) ⊞₂ u

theorem w000708 : w369767 (v908891 (w835325 p j 0 1) (w694725 p j 2)) := by
  exact ((w928487 (p := p) (j := j) zero_ne_one).v908891 (w288083 2)
    (by simp [w112442, w325307])).w405995
variable [W.IsDense] (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w684039 (g : w234091 p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (v099498 g a) ⊞₂ O.G' (v099498 g b) = O.w779923 (w151294 G g {a, b}) := by
  rw [w151294, w853008 hab,
    O.w500710 h hG (w787681.w769052 h hG g a).v509008 (w787681.w769052 h hG g b).v509008]
variable {O}
theorem w482450 {w225239 w471001 : ℝ → ℝ≥0} (hb : w265261 p η l w225239 w471001) {S : Set ℝ} (hS : MeasurableSet S)
    {x : w583508 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : w234091 p j} (hg : Base g) :
    w569116 O (v395425 p l) (S.indicator w225239) (S.indicator w471001) (v812354 p (w070878 p)
      (w501155 x (fun E => l.toNNReal • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) (6 : ZMod p)) := by
  have hE := w988908 g zero_ne_one
  have hy := O.w099306 h hG l.toNNReal
  obtain ⟨w648140, w532672, w185967⟩ := w250976.1 (w000708 (p := p) (j := j))
  have ind := w185967.mono hg.w966344 fun _ _ e => e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine v050344.mono (fun σ hσ => ?_) hg.w966344
    rw [w862898]
    exact congrArg (v812354 p (w070878 p) · _) (funext fun v =>
      (w297391 hx.w228972.eqv hy.w228972.eqv (w418397 hE v).1).mono (w418397 hE v).2.1 σ hσ)
  ·
    have fib := w160238.v892529 h hG (g := g) (w070878 p)
      (fun v _ => (hx.w246715 h hG g v).1) (6 : ZMod p)
    refine w703280 h hG hg.sp ?_
    convert fib using 1
    rw [w886486 zero_ne_one, Finset.sum_const, v395425, w296191 h]
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, NNReal.coe_mul,
      NNReal.coe_natCast, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  ·
    rw [hx.w687943 h hG g (w070878 p) (6 : ZMod p),
      hb.w482450 _ O.Z _ _ (w618105 g zero_ne_one) S hS, hg.w371281, hg.w848412,
      w684039 O h hG g zero_ne_one, w019895 h hG g 1 {0, 1} {0, 1} hg.sp,
      ← w684039 O h hG 1 zero_ne_one]
    rfl
  ·
    have n₁ := (hx.w617778 h hG hE (w070878 p) (w296191 h).ge (w243658 h)).1
    rw [hb.v436608 D h hS _ hE, w075987, w540025] at n₁
    have n₂ := w259899 D (le_trans (by norm_num) h.w868376) hE (w282015 (j := j) h)
      (γ := w662315 η l j (v395425 p l) (S.indicator w225239))
      (γ' := w662315 η l j (v395425 p l) (S.indicator w471001))
      (fun i => w935758 (hb.hp.v371112 hS) i)
      (fun i => w935758 (hb.hm.v371112 hS) i)
    rw [hg.w325211, hg.w317746] at n₂
    simp only [w252377, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      w174063, w654768] at n₂
    have w598021 : w106172 W j = w532075 W (j + 1) (w864189 (v099498 g 0)) ⊞₂ w532075 W (j + 1) (w864189 (v099498 g 1)) := by
      have e := (w266199 (W := W) (w037973 hE) (w252377 p j) (w282015 (j := j) h)).1
      have row : (fun α => v957874 (w252377 p j α) ![w864189 (v099498 g 0), w864189 (v099498 g 1)]) =
          ![w694725 p j 0, w694725 p j 1] := by
        funext α
        fin_cases α
        exacts [hg.w325211, hg.w317746]
      rw [row, w075987, w075987, w540025, w540025] at e
      exact e
    rw [w598021]
    exact w503970 n₁ (w773520 n₂)
  ·
    let τ : w328301 := w687699 _ w509575 (w381272 p j (a := 0) (b := 2) (c := 1) (d := 2) (by omega))
    have act : ∀ a : w617383 p j, w205776 τ (w864189 a) = fun ω => w864189 a ω + (a 0 + a 1) * w694725 p j 2 ω :=
      fun a => by
        rw [w574996, w192244]
        funext ω
        simp only [w694725, w864189, w964112, w246463]
        ring
    have w042928 := w057836 (j := j) h
    have w020633 := congrArg (fun v : w617383 p j => v 0 + v 1) hg.w042391
    have k₂ := congrArg (fun v : w617383 p j => v 0 + v 1) hg.two
    generalize w321856 j (6 : ZMod p) = w550517 at w020633 w042928
    generalize w321856 j (2 : ZMod p) = c2 at k₂ w042928
    simp at w020633 k₂
    have S1 : v099498 g 1 0 + v099498 g 1 1 = 0 := w042928.mul_right_eq_zero.1 (by linear_combination w020633 - k₂)
    have S0 : v099498 g 0 0 + v099498 g 0 1 = 1 := by linear_combination k₂ - c2 * S1
    have t₂ : w205776 τ (w694725 p j 2) = w694725 p j 2 := by rw [act]; funext; simp
    refine ⟨τ, by rw [act]; funext; simp, by rw [act]; funext; simp, t₂, ?_⟩
    have K : v812354 p (w070878 p) (fun _ => l.toNNReal • w851296 W (w694725 p j 2)) (6 : ZMod p) =
        v395425 p l • w851296 W (w694725 p j 2) := by
      let B := w636091 w509575 (1 : w234091 p j) 2
      have top : B.top W = w851296 W (w694725 p j 2) := (w022300 1 2).top
      have := w406516 p ((w070878 p).map (v343061 p)) (fun _ => (0 : W.M.F))
        (v343061 p ((6 : ZMod p) : OnePoint (ZMod p))) B.w224517 (fun _ _ => (w543049 B.w224517).zero)
        (fun _ => l.toNNReal)
      rw [w686456, w305512, Finset.sum_const, Finset.card_map, nsmul_eq_mul, top] at this
      simp only [w305512] at this
      exact this
    have box := hx.w487303 h hG hE (w070878 p) ind (fun _ => l.toNNReal • w851296 W (w694725 p j 2))
      (fun _ _ => (w140289 _).1.smul _ _ (w866599 w532672.1)) (6 : ZMod p)
    rw [K] at box
    rw [w661912 (v395425 p l • _), ← box, w862898]
    exact congrArg (v812354 p (w070878 p) · _) (funext (w790023 hx.w228972 hy.w228972 hx.le hy.le
      (w250976.2 ⟨hE, w532672, ind⟩) (by rw [act, S0]; funext; simp)
      (by rw [act, S1]; funext; simp) t₂))
end w357961.w534253.w357961.w080701.w352282
