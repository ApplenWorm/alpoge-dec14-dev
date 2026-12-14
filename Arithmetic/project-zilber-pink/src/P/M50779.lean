module
public import P.M78089
import P.M50673
import P.M39212

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v746865
variable {A : v746865} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open v747052 v747052.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem v719688 [DecidableEq ι] : w837720 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem v146168 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    w837720 R (s * t) = w837720 R s * w837720 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] [Fintype μ] in
private theorem w443614 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    w837720 R (Matrix.fromCols s t) = Matrix.fromCols (w837720 R s) (w837720 R t) := by
  ext i (j | j) <;> rfl
omit [Fintype ι] [Fintype κ] in
private theorem w969091 {ι' κ' : Type} (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    w837720 R (Matrix.fromBlocks s 0 0 t) = Matrix.fromBlocks (w837720 R s) 0 0 (w837720 R t) := by
  ext (i | i) (j | j) <;> simp [w837720]
end Cast

private theorem w325085 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    w373349 (s * t) S = w373349 s (w373349 t S) := by
  simp only [w373349, v146168, v747052.Sub.v708928]
private theorem w286086 {K : Type} [Field K] {M : w322504.{0} K} (U : ι → M.Sub Unit) :
    w904492.w264436 U = Finset.univ.inf fun j => (U j).v663963 (w837720 K (w051120 ℤ fun _ : Unit => j)) := by
  simp only [w837720, ← Int.coe_castRingHom, w008080, Finset.inf_univ_eq_iInf]
  rfl
private theorem v288430 {K : Type} [Field K] {M : w322504.{0} K} {J : Type} [Fintype J] (X : J → M.Sub ι) :
    v747052.Sub.v361912 X = Finset.univ.inf fun j => (X j).v663963 (w837720 K (w051120 ℤ fun i : ι => (i, j))) := by
  rw [w198665 X]
  simp only [w837720, ← Int.coe_castRingHom, w008080]
private theorem w244894 {K : Type} [Field K] {M : w322504.{0} K} [DecidableEq ι] (U : ι → M.Sub Unit)
    (j : ι) :
    (U j).map (w051120 K fun _ : Unit => j).transpose ≤
      Finset.univ.inf fun k => (U k).v663963 (w051120 K fun _ : Unit => k) := by
  rintro _ ⟨x, hx, rfl⟩
  refine w942522.2 fun k _ => w004256.2 ?_
  by_cases h : k = j
  · subst h
    simpa [w830422, w051120] using hx
  · simp only [w830422, w051120, Matrix.transpose_apply, h, ite_false, _root_.zero_smul,
      Finset.sum_const_zero]
    exact (U k).1.zero_mem
private theorem w826002 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.w199037 ℓ (s.inf fun j => (S j).v663963 (w837720 ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.w199037 ℓ (S j)).v663963 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, inf_top_eq]
    exact (A.w546284 ℓ).w557385 A.mass
  | insert j s hj ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.w373948, ih]
    ac_rfl
theorem w557385 : A.w199037 ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.w546284 ℓ).w557385 A.mass
theorem w422231 : A.w199037 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.w546284 ℓ).w422231
theorem w569206 (S S' : A.M.Sub ι) : A.w199037 ℓ (S ⊓ S') = A.w199037 ℓ S ⊓ A.w199037 ℓ S' :=
  (A.w546284 ℓ).w569206 S S'
theorem w178566 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.w199037 ℓ (v569334 t S) = A.w199037 ℓ S ⊓ v747052.Sub.v663963 t ⊥ := by
  change A.w199037 ℓ (S ⊓ v747052.Sub.v663963 (w837720 ℚ t) ⊥) = _
  rw [A.w373948, w422231]
theorem w359457 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.w199037 ℓ (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = v747052.Sub.v361912 fun j => A.w199037 ℓ (S j) := by
  classical
  rw [v288430, w826002, w198665]
  refine inf_eq_right.2 fun x hx => v998217.2 fun p => ?_
  have hj := w004256.mp ((w942522.mp hx) p.2 (Finset.mem_univ _))
  exact v998217.1 ((A.w087250 ℓ (S p.2)).1.2.1 hj) p.1
open Classical in
theorem w983020 (U : ι → A.M.Sub Unit) : A.w199037 ℓ (w904492.w264436 U) =
    Finset.univ.inf fun j => (A.w199037 ℓ (U j)).v663963 fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [w286086, w826002]
  refine inf_eq_right.2 fun x hx => v998217.2 fun j => ?_
  have hj := w004256.mp ((w942522.mp hx) j (Finset.mem_univ j))
  exact v998217.1 ((A.w087250 ℓ (U j)).1.2.1 hj) ()
theorem w104988 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.w199037 ℓ (w373349 t S) = (A.w199037 ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.w536965 ℓ t S)
  have hq : w837720 ℚ s * w837720 ℚ t = 1 := by
    rw [← v146168, h, v719688]
  have hsub : (1 : Matrix κ κ ℚ) - w837720 ℚ t * w837720 ℚ s = w837720 ℚ (1 - t * s) := by
    rw [show w837720 ℚ (1 - t * s) = w837720 ℚ 1 - w837720 ℚ (t * s) from
      Matrix.map_sub _ (fun a b => Int.cast_sub a b) _ _, v146168,
      v719688]
  have e : w373349 t S = ((⊤ : A.M.Sub κ) ⊓ v663963 (w837720 ℚ s) S) ⊓ v663963 (w837720 ℚ (1 - t * s)) ⊥ := by
    change map (w837720 ℚ t) S = _
    rw [w677185 hq, hsub, top_inf_eq, inf_comm]
  rw [e, A.w373948, A.w373948, w422231, w677185 h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
theorem w918867 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.w199037 ℓ S).map t) ((A.pl ℓ).T.w857491 ϑ ((A.w199037 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * w322504.w553964 (w373349 t S)) := by
  have hX := A.w087250 ℓ S
  have hK := A.w087250 ℓ (v569334 t S)
  rw [w178566] at hK
  have e := w257410.w194706 t hX.1 hK.1 h
  rw [hK.2, hX.2, w322504.w361357 (w837720 ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (w322504.w847496 _)) (mul_nonneg h (w322504.w847496 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem w128237 [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : w373349 t S = ⊤) :
    A.w546686 ℓ (p * t) S = A.w546686 ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hY : (A.w199037 ℓ S).map t ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.w944867 t _ (A.w087250 ℓ S).1.1
  have hS' : v747052.Sub.map (w837720 ℚ t) S = ⊤ := hS
  have hle : (A.w199037 ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι :=
    (A.w536965 ℓ t S).trans (by rw [hS', w557385])
  have hu : IsUnit (w837720 ℚ p).det := by
    rw [show (w837720 ℚ p).det = ((p.det : ℤ) : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have w167635 : v747052.Sub.map (w837720 ℚ (p * t)) S = ⊤ := by
    rw [v146168, ← v747052.Sub.v708928, hS']
    exact v554012 (Matrix.mul_nonsing_inv _ hu)
  unfold w546686
  rw [w167635, hS', w557385, ← v747052.Sub.v708928, w257410.w062679 A ℓ hp hY hle, w257410.w660854 A ℓ hp,
      add_comm]

theorem w299091 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.w546686 ℓ t S = 0 := by
  change (A.pl ℓ).T.rel (A.w199037 ℓ (w373349 t S)) ((A.w199037 ℓ S).map t) = 0
  rw [w104988 ℓ h, w924590.w616425]
theorem w084943 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w546686 ℓ (s * t) S + (A.pl ℓ).T.rel (A.w199037 ℓ (v569334 s (w373349 t S))) ((A.w199037 ℓ (v569334 (s * t) S)).map t) =
      A.w546686 ℓ s (w373349 t S) + A.w546686 ℓ t S := by
  have hK : (A.w199037 ℓ (v569334 (s * t) S)).map t = (A.w199037 ℓ S).map t ⊓ v747052.Sub.v663963 s ⊥ := by
    rw [w178566, ← v747052.Sub.v915491, w394889]
  have htX : (A.w199037 ℓ S).map t ≤ A.w199037 ℓ (w373349 t S) := A.w536965 ℓ t S
  have hsY : (A.w199037 ℓ (w373349 t S)).map s ≤ A.w199037 ℓ (w373349 s (w373349 t S)) := A.w536965 ℓ s _
  unfold w546686
  rw [show v747052.Sub.map (w837720 ℚ (s * t)) S = w373349 s (w373349 t S) from w325085 s t S, hK, ←
      v747052.Sub.v708928, w178566,
    (A.pl ℓ).T.rel_add (v146988 s htX) hsY, w924590.w865360 _ s htX, add_assoc]
  congr 2
  exact w924590.v518576 _ (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
theorem w919458 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w546686 ℓ (s * t) S ≤ A.w546686 ℓ s (w373349 t S) + A.w546686 ℓ t S :=
  le_self_add.trans_eq (w084943 ℓ s t S)
theorem w374005 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w546686 ℓ (q • t) S = A.w546686 ℓ t S + ENNReal.ofReal (padicValInt ℓ q * w322504.w553964 (w373349 t S)) := by
  classical
  have hc : w837720 ℚ (q • t) = (q : ℚ) • w837720 ℚ t := by
    ext i j
    simp [w837720]
  have hI : v747052.Sub.map (w837720 ℚ (q • t)) S = v747052.Sub.map (w837720 ℚ t) S := by
    refine le_antisymm (hc ▸ w605169 _ _ _) ?_
    conv_lhs => rw [← inv_smul_smul₀ (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0) (w837720 ℚ t), ← hc]
    exact w605169 _ _ _
  have hX : (A.w199037 ℓ S).map t ∈ (A.pl ℓ).T.C κ := (A.pl ℓ).T.w944867 t _ (A.w087250 ℓ S).1.1
  have hm : (A.w199037 ℓ S).map (q • t) = (A.pl ℓ).T.w857491 (padicValInt ℓ q) ((A.w199037 ℓ S).map t) := by
    rw [← A.w282760 ℓ _ hX q hq, v747052.Sub.v708928, Matrix.smul_mul, Matrix.one_mul]
  unfold w546686
  rw [hI, hm, (A.pl ℓ).T.rel_add ((A.pl ℓ).T.w181628 _ (Nat.cast_nonneg _) _ hX) (A.w536965 ℓ t S),
    w918867 ℓ t S (Nat.cast_nonneg _)]
theorem w370578 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.w546686 ℓ (Matrix.fromBlocks t 0 0 t') (w550236 S S') = A.w546686 ℓ t S + A.w546686 ℓ t' S' := by
  unfold w546686
  rw [w969091, w264154, A.w789482, A.w789482, w264154, w924590.w004905]
theorem w018713 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.w546686 ℓ (t.submatrix f.symm e.symm) (v639631 e S) = A.w546686 ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), w223589 ℤ g.symm * w223589 ℤ g = 1 := by
    intro α β _ _ g
    ext a b
    simp [w223589, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hc : ∀ {α β : Type} (g : α ≃ β), w837720 ℚ (w223589 ℤ g) = w223589 ℚ g := by
    intro α β g
    ext a b
    simp [w837720, w223589, apply_ite]
  have key : t.submatrix f.symm e.symm * w223589 ℤ e = w223589 ℤ f * t := by
    ext k i
    simp only [w223589, Matrix.mul_apply, Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp
    simp [← Equiv.eq_symm_apply]
  have hS : v639631 e S = w373349 (w223589 ℤ e) S := by
    change v747052.Sub.map (w223589 ℚ e) S = v747052.Sub.map (w837720 ℚ (w223589 ℤ e)) S
    rw [hc]
  unfold w546686
  rw [show v747052.Sub.map (w837720 ℚ (t.submatrix f.symm e.symm)) (v639631 e S) = w373349 (w223589 ℤ f) (w373349 t S)
      by
      rw [hS]
      change w373349 _ (w373349 (w223589 ℤ e) S) = _
      rw [← w325085, ← w325085, key],
    hS, w104988 ℓ (hP e) S, w104988 ℓ (hP f) (w373349 t
        S), v747052.Sub.v708928, key, ← v747052.Sub.v708928,
    w924590.w101176 _ (hP f)]
theorem w655422 (g : w354531 v642603) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w546686 ℓ t ((A.act.hom g).app ι S) = A.w546686 ℓ t S := by
  unfold w546686
  have hC : ∀ {α : Type} [Fintype α] (X : A.M.Sub α), A.w199037 ℓ X ∈ (A.pl ℓ).T.C α :=
    fun X => (A.w087250 ℓ X).1.1
  rw [← (A.act.hom g).w169061, ← A.w378212, ← A.w378212, ← (A.w167406 ℓ).map g t _ (hC S),
    (A.w167406 ℓ).rel g _ (hC _) _ ((A.pl ℓ).T.w944867 t _ (hC S))]
theorem w241798 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.w640768 ℓ S S' = A.w884184 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (w550236 S S') := by
  simp only [w640768, w884184, w550236, w443614, v719688, w182493,
    Sub.v117787, A.w789482]
theorem w868590 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.w884184 ℓ t S = (A.w546686 ℓ t S).toReal :=
  rfl
theorem w892656 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.w752167 t S ≠ ∞) : A.w546686 ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem w604224 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.w752167 t S ≠ ∞) : A.v918804 t S = (A.w752167 t S).toReal := by
  unfold v746865.v918804 v746865.w752167
  rw [ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (w892656 ℓ h)]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), w868590]
theorem w337974 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.w752167 t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.w884184 ℓ t S :=
  (ENNReal.summable_toReal h).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), w868590]
theorem w525198 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w752167 (q • t) S = A.w752167 t S + ENNReal.ofReal (w322504.w553964 (w373349 t S) * Real.log |(q : ℝ)|) := by
  have hs : HasSum (fun ℓ : Nat.Primes => Real.log ℓ * (padicValInt ℓ q * w322504.w553964 (w373349 t S)))
      (w322504.w553964 (w373349 t S) * Real.log |(q : ℝ)|) := by
    convert (w000981 q).mul_right (w322504.w553964 (w373349 t S)) using 1
    · funext ℓ
      ring
    · ring
  have e : ∀ ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.w546686 ℓ (q • t) S =
      ENNReal.ofReal (Real.log ℓ) * A.w546686 ℓ t S +
        ENNReal.ofReal (Real.log ℓ * (padicValInt ℓ q * w322504.w553964 (w373349 t S))) := fun ℓ => by
    rw [w374005 ℓ hq, mul_add, ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  unfold v746865.w752167
  rw [tsum_congr e, ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg
    (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496
        _))) hs.summable, hs.tsum_eq]

variable (P : Nat.Primes)
private theorem w913954 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (w837720 ℚ t) ≤ S') : (A.red P S).map (w837720 _ t) ≤ A.red P S' :=
  (A.w738573 P t S).1.trans ((A.red P).monotone h)
private theorem w800330 {J α : Type} [Fintype J] [Fintype α] [DecidableEq ι] (p : J → Matrix α ι ℤ)
    (i : J → Matrix ι α ℤ) (hs : ∑ j, i j * p j = 1) (U : J → A.M.Sub α)
    (hU : ∀ j, (U j).map (w837720 ℚ (i j)) ≤ Finset.univ.inf fun k => (U k).v663963 (w837720 ℚ (p k))) :
    A.red P (Finset.univ.inf fun j => (U j).v663963 (w837720 ℚ (p j))) =
      Finset.univ.inf fun j => (A.red P (U j)).v663963 (w837720 _ (p j)) := by
  refine le_antisymm (Finset.le_inf fun j _ => v750146.1 (w913954 P
      (v750146.2
    (Finset.inf_le (f := fun k => (U k).v663963 (w837720 ℚ (p k))) (Finset.mem_univ j))))) ?_
  refine w730841 _ (fun j => w837720 _ (i j)) ?_ fun j => w913954 P (hU j)
  have e := congrArg (Int.castRingHom (w637941 P)).mapMatrix hs
  simp only [map_sum, _root_.map_one] at e
  rw [← e]
  exact Finset.sum_congr rfl fun j _ => (v146168 _ (i j) (p j)).symm
theorem w771813 : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  w322504.w481802 le_top <| by
    rw [A.w884336, w322504.w038050, w322504.w038050, A.tow058570.mass, (A.res P).mass]
theorem w516836 : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (w322504.w481802 bot_le <| by rw [A.w884336, w322504.w629957, w322504.w629957]).symm
theorem w445812 (U : ι → A.M.Sub Unit) : A.red P (w904492.w264436 U) = w904492.w264436 fun j => A.red P (U j) := by
  classical
  rw [w286086, w286086,
    w800330 P _ (fun j => (w051120 ℤ fun _ : Unit => j).transpose) (w020551 _ ι)]
  intro j
  simpa only [w837720, ← Int.coe_castRingHom, Matrix.transpose_map, w008080] using w244894 U j
theorem w923937 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = v747052.Sub.v361912 fun j => A.red P (S j) := by
  classical
  rw [v288430, v288430,
    w800330 P _ (fun j => (w051120 ℤ fun i : ι => (i, j)).transpose) (w220172 _ ι J)]
  intro j
  rw [← v288430]
  simpa only [w837720, ← Int.coe_castRingHom, Matrix.transpose_map, w008080] using w911958 S j
theorem w675803 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.v663963 (w837720 ℚ t)) ≤ A.red P S ⊓ (A.red P S').v663963 (w837720 _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (v750146.1 (w913954 P (v750146.2 inf_le_right)))
theorem w180512 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.w546686 P t S ≠ ∞) :
    w919496.v560712 (A.red P (w373349 t S)) (X.map (w837720 _ t) : (A.res P).M.Sub κ) +
      w919496.v560712 (A.red P (v569334 t S)) (X ⊓ v747052.Sub.v663963 (w837720 _ t) ⊥) ≤
    w919496.v560712 (A.red P S) X + 2 * A.w884184 P t S := by
  set c := w837720 (w637941 P) t
  set T := A.red P S
  obtain ⟨hI, hrel⟩ := A.w738573 P t S
  have w525960 : w919496.v560712 (A.red P (w373349 t S)) (T.map c) ≤ A.w884184 P t S := by
    rw [w322504.w217093 hI, ← w322504.w462199 hI, w868590]
    exact ENNReal.toReal_mono h hrel
  have hK : A.red P (v569334 t S) ≤ T ⊓ v747052.Sub.v663963 c ⊥ := by
    refine le_inf ((A.red P).monotone inf_le_left) (v750146.1 ?_)
    rw [← w516836 (A := A) P]
    exact w913954 P (v750146.2 inf_le_right)
  have w182131 : w919496.v560712 (A.red P (v569334 t S)) (T ⊓ v747052.Sub.v663963 c ⊥) ≤ A.w884184 P t S := by
    have := w322504.w361357 (w837720 ℚ t) S
    have := w322504.w361357 c T
    have := A.w884336 P (w373349 t S)
    have := A.w884336 P (v569334 t S)
    have := A.w884336 P S
    rw [w322504.w217093 hI] at w525960
    rw [w919496.w640794, w322504.w217093 hK]
    simp only [w373349, v569334] at *
    linarith
  linarith [w322504.w751202 c T X,
    w919496.w654087 (A.red P (w373349 t S)) (T.map c) (X.map c),
    w919496.w654087 (A.red P (v569334 t S)) (T ⊓ v747052.Sub.v663963 c ⊥) (X ⊓ v747052.Sub.v663963 c ⊥)]

end v746865
end w357961
