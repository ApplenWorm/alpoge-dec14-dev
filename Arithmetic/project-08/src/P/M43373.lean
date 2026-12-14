module

public import P.M67855
public import P.M02152
public import P.M69044

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ}

theorem w654768 (c : ZMod p) : w117678 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [w117678, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem w174063 : w117678 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using w654768 (p := p) (j := j) 1
theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b := Finsupp.ext fun l => w142077 (a l) (b l)
theorem w740991 (c : ZMod (p ^ (j + 1))) (a : w617383 p j) : w135277 (c • a) = w117678 p 0 c • w135277 a :=
  Finsupp.ext fun l => w197875 c (a l)
theorem w618105 (g : w234091 p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![w135277 (v099498 g a), w135277 (v099498 g b)] := by
  obtain ⟨c, -, hc, -⟩ := w045009 (p := p) (n := j)
  have := (w598981 (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, w688438]
theorem w479567 (g : w234091 p j) (a : ℕ) : w135277 (v099498 g a) ≠ 0 := (w618105 g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem w787545 {g : w234091 p j} {a b : ℕ} {x : w617383 p j} (h : x ∈ w467740 g {a, b}) :
    w704569 (w864189 x) (v908891 (w864189 (v099498 g a)) (w864189 (v099498 g b))) := by
  rw [w467740, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [w864189, w964112, w246463, w246463]
  exact w733382 (v908891 (w864189 (v099498 g a)) (w864189 (v099498 g b))) fun y => c * y.1 + c' * y.2

abbrev w321856 (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def w252377 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, w321856 j (6 : ZMod p); 1, w321856 j (2 : ZMod p)]
theorem w057836 (h : w478944 p η l) : IsUnit (w321856 j (6 : ZMod p) - w321856 j (2 : ZMod p)) := by
  rw [w791363]
  intro e
  have := w142077 (w321856 j (6 : ZMod p) - w321856 j (2 : ZMod p)) (w321856 j (2 : ZMod p))
  rw [e, sub_add_cancel, w654768, w654768] at this
  exact w976379 h (by linear_combination this)
theorem w282015 (h : w478944 p η l) : IsUnit (w252377 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, w252377, Matrix.det_fin_two_of]
  simpa using (w057836 h).neg

structure Base (g : w234091 p j) : Prop where
  w042391 : v099498 g 0 + w321856 j (6 : ZMod p) • v099498 g 1 = v663444 0
  two : v099498 g 0 + w321856 j (2 : ZMod p) • v099498 g 1 = v663444 1
  sp : w467740 g {0, 1} = w467740 1 {0, 1}

theorem w894557 (h : w478944 p η l) : ∃ g : w234091 p j, Base g := by
  obtain ⟨k, hk⟩ := w911203 (p := p) (n := j)
    ![v663444 0 + w321856 j (6 : ZMod p) • v663444 1, v663444 0 + w321856 j (2 : ZMod p) • v663444 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : v954643 p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (w976379 h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [w486378, w740991, w688438, w654768, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have w042391 : v099498 k⁻¹ 0 + w321856 j (6 : ZMod p) • v099498 k⁻¹ 1 = v663444 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : v099498 k⁻¹ 0 + w321856 j (2 : ZMod p) • v099498 k⁻¹ 1 = v663444 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, w042391, two, w460078 ?_ ?_⟩
  · obtain ⟨u, hu⟩ := w057836 (j := j) h
    have m₁ : v099498 k⁻¹ 1 ∈ w467740 (1 : w234091 p j) {0, 1} := by
      have : v099498 k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (v663444 0 - v663444 1) := by
        rw [← w042391, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (w094216 1 (l := 0) (by simp)) (w094216 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq w042391 ▸ sub_mem (w094216 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show v663444 0 ∈ _ from w042391 ▸ add_mem (w094216 _ (by simp)) (Submodule.smul_mem _ _ (w094216 _ (by simp))),
      show v663444 1 ∈ _ from two ▸ add_mem (w094216 _ (by simp)) (Submodule.smul_mem _ _ (w094216 _ (by simp)))⟩

namespace Base
variable {g : w234091 p j} (hg : Base g)
include hg
theorem w113641 : w694725 p j 0 = fun ω => w864189 (v099498 g 0) ω + w321856 j (6 : ZMod p) * w864189 (v099498 g 1) ω := by
  rw [w694725, ← hg.w042391, w864189, w964112, w246463]
theorem w901984 : w694725 p j 1 = fun ω => w864189 (v099498 g 0) ω + w321856 j (2 : ZMod p) * w864189 (v099498 g 1) ω := by
  rw [w694725, ← hg.two, w864189, w964112, w246463]
theorem w325211 : v957874 (w252377 p j 0) ![w864189 (v099498 g 0), w864189 (v099498 g 1)] = w694725 p j 0 := by
  rw [hg.w113641]; funext ω; simp [v957874, w252377]
theorem w317746 : v957874 (w252377 p j 1) ![w864189 (v099498 g 0), w864189 (v099498 g 1)] = w694725 p j 1 := by
  rw [hg.w901984]; funext ω; simp [v957874, w252377]
theorem w966344 : w704569 (v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) (w835325 p j 0 1) := fun a b e =>
  Prod.ext (w787545 (g := 1) (hg.sp ▸ w094216 g (by simp)) a b e) (w787545 (g := 1) (hg.sp ▸ w094216 g (by simp)) a b e)
theorem w371281 : w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← w688438 (j := j), ← hg.w042391, w486378, w740991, w654768]; rfl
theorem w848412 : w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← w688438 (j := j), ← hg.two, w486378, w740991, w654768]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem w173688 {a : w131897 → Γ} {b : w131897 → Δ} {c : w131897 → Θ} (h : w369767 (v908891 (v908891 a b) c)) : w369767 (v908891 b (v908891 a c)) :=
  w879404 h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem w185264 [W.IsDense] [AddCommGroup Γ] {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • w851296 W E) {L A : w131897 → Γ} {Y : w131897 → Δ} (h : w369767 (v908891 (v908891 L Y) A)) {y : W.M.F}
    (hN : w521195 y) (hy : v050344 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • w851296 W A = (y ⊞₂ x L) ⊞₂ ϱ • w851296 W A := by
  obtain ⟨-, u, i⟩ := w250976.1 (w173688 h)
  obtain ⟨w977210, w871664, -⟩ := w250976.1 u
  have w427552 : v050344 (v908891 L A) (ϱ • w851296 W A) := ((w140289 A).1.smul ϱ _ (w866599 w871664.1)).mono (w240671 L A)
  rw [← (w408906 i hN hy ((hx.v062926 (w250976.1 (w082672 u)).1).mono
      (w733382 (v908891 L A) fun x => x.1 + x.2)) w427552).2,
    ← (w408906 i hN hy ((hx.v062926 w977210).mono (w918754 L A)) w427552).2, hle L A u]
end Shift

variable {D : v873289 W} {G : w583508 W j}
structure w569116 (O : w787681 D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : v050344 (w835325 p j 0 1) u
  w414198 : w160238 G 1 (w496734 {0, 1} c) u
  w779923 : O.w779923 u = c • (O.G' (v663444 0) ⊞₂ O.G' (v663444 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  w305471 : w623087 (w106172 W j) u (v201174 D η l j c a (w694725 p j 0) ⊞₂ v201174 D η l j c a' (w694725 p j 1))
  shift : ∃ τ : w328301, w205776 τ (w694725 p j 0) = (fun ω => w694725 p j 0 ω + w694725 p j 2 ω) ∧
    w205776 τ (w694725 p j 1) = (fun ω => w694725 p j 1 ω + w694725 p j 2 ω) ∧ w205776 τ (w694725 p j 2) = w694725 p j 2 ∧
    τ • (c • w851296 W (w694725 p j 2) ⊞₂ u) = c • w851296 W (w694725 p j 2) ⊞₂ u

theorem w000708 : w369767 (v908891 (w835325 p j 0 1) (w694725 p j 2)) :=
  ((w928487 zero_ne_one).v908891 (w288083 2) (by simp [w112442, w325307])).w405995

variable [W.IsDense] (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w684039 (g : w234091 p j) {a b : ℕ} (hab : a ≠ b) : O.G' (v099498 g a) ⊞₂ O.G' (v099498 g b) = O.w779923 (w151294 G g {a, b}) := by
  rw [w151294, w853008 hab]
  exact (w526243 h hG O.T (w669379 ((O.w823148 h hG).w414198 h hG g a))
    (w669379 ((O.w823148 h hG).w414198 h hG g b))).2.1.symm

variable {O}
theorem w482450 {w225239 w471001 : ℝ → ℝ≥0} (hb : w265261 p η l w225239 w471001) {S : Set ℝ} (hS : MeasurableSet S) {x : w583508 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : w234091 p j} (hg : Base g) :
    w569116 O (v395425 p l) (S.indicator w225239) (S.indicator w471001) (v812354 p (w070878 p)
      (w501155 x (fun E => l.toNNReal • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) (6 : ZMod p)) := by
  have hE := w988908 g zero_ne_one
  have ny := w238697 (O.w823148 h hG).w228972 l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), v050344 (v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)))
      (w501155 x (fun E => l.toNNReal • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) v) := fun v =>
    (w297391 hx.w228972.eqv ny.eqv (w418397 hE v).1).mono (w418397 hE v).2.1
  refine ⟨((w296129 _).fib _ _ _ fun v _ => fix v).mono hg.w966344, w703280 h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := w160238.v892529 h hG (w070878 p) (fun v _ => (hx.w246715 h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [w886486 zero_ne_one, v395425, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.w687943 h hG, hb.w482450 _ _ _ _ (w618105 g zero_ne_one) S hS, hg.w371281, hg.w848412,
      w684039 O h hG g zero_ne_one, w019895 h hG g 1 _ _ hg.sp, ← w684039 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.w617778 h hG hE (w070878 p) (w296191 h).ge (w243658 h)).1
    have n₂ := w259899 D (by linarith [h.w868376]) hE (w282015 h)
      (w935758 (η := η) (l := l) (j := j) (ϱ := v395425 p l) (hb.hp.v371112 hS))
      (w935758 (η := η) (l := l) (j := j) (ϱ := v395425 p l) (hb.hm.v371112 hS))
    have e := (w266199 (W := W) (w037973 hE) _ (w282015 h)).1
    rw [w075987, w075987, w540025, w540025, hg.w325211, hg.w317746] at e
    rw [hb.v436608 D h hS _ hE, w075987, w540025] at n₁
    rw [hg.w325211, hg.w317746] at n₂
    simp only [w252377, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, w174063, w654768] at n₂
    rw [w106172, e]
    exact w503970 n₁ (w773520 n₂)
  · obtain ⟨-, w871664, iA⟩ := w250976.1 (w000708 (p := p) (j := j))
    have i := iA.mono hg.w966344 fun _ _ e => e
    have u₃ := w250976.2 ⟨hE, w871664, i⟩
    obtain ⟨w275999, -, iX⟩ := w250976.1 (u₃.comp (w546029 (Equiv.prodAssoc _ _ _)) :
      w369767 (v908891 (w864189 (v099498 g 0)) (v908891 (w864189 (v099498 g 1)) (w694725 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := w707265 w275999 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, w864189 (v099498 g 0) (τ.1.symm ω) = w864189 (v099498 g 0) ω + w694725 p j 2 ω := congrFun t₁
    have w393421 : ∀ ω, w864189 (v099498 g 1) (τ.1.symm ω) = w864189 (v099498 g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have w563421 : w205776 τ (w694725 p j 2) = w694725 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, w563421, ?_⟩
    · rw [hg.w113641]; funext ω; simp only [Function.comp_apply, tX, w393421]; ring
    · rw [hg.w901984]; funext ω; simp only [Function.comp_apply, tX, w393421]; ring
    rw [w661912, v395425, ← w786064 w871664 i.symm _ _ fun v _ => fix v]
    refine (w747817 {τ}).fib _ _ _ (fun v w573381 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 w573381
    obtain ⟨w977210, fL, -⟩ := w418397 hE (s : OnePoint (ZMod p))
    obtain ⟨w036002, w308694, -⟩ := w250976.1 w977210
    have w951282 : w205776 τ (w339665 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) (s : OnePoint (ZMod p))) =
        fun ω => w339665 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) (s : OnePoint (ZMod p)) ω + w694725 p j 2 ω := by
      funext ω; simp only [w339665, Function.comp_apply, tX, w393421]; ring
    rw [e, Function.Embedding.coeFn_mk, w501155, w497732, w497732, hx.w228972.eqv τ _ w036002, ny.eqv τ _ w308694, smul_comm, w700113 τ w871664.1,
      w563421, w951282, show w205776 τ (w734374 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) (s : OnePoint (ZMod p))) = _ from funext w393421,
      w661912 (x _), w661912 (x _)]
    exact w185264 hx.w228972.eqv hx.le (w250976.2 ⟨w977210, w871664, i.mono fL fun _ _ e => e⟩) (ny.w252960 _ w308694)
      (ny.eqv.v062926 w308694)

end w357961.w080701.w352282
