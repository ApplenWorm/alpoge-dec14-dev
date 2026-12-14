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
private theorem v146168 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 R (s * t) = w837720 R s * w837720 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem w928391 (f : κ → ι) : w837720 R (w051120 ℤ f) = w051120 R f := w008080 (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem w341276 (f : κ → ι) : w837720 R (w051120 ℤ f).transpose = (w051120 R f).transpose := by
  rw [← w928391 R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem w922193 (e : ι ≃ κ) : w223589 R e = w051120 R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [w223589, w051120, h, e.eq_symm_apply]
end Cast
private theorem w325085 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 (s * t) S = w373349 s (w373349 t S) := by
  rw [w373349, v146168, ← Sub.v708928]
private theorem w286086 {K : Type} [Field K] {M : w322504.{0} K} (U : ι → M.Sub Unit) :
    w904492.w264436 U = Finset.univ.inf fun j => (U j).v663963 (w051120 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem v451400 (S : A.M.Sub ι) : (A.pl ℓ).T.v229830 (A.w199037 ℓ S) := (A.w087250 ℓ S).1
private theorem w479518 (S : A.M.Sub ι) : A.w199037 ℓ S ∈ (A.pl ℓ).T.C ι := (v451400 ℓ S).1
private theorem w818011 (S : A.M.Sub ι) : A.w199037 ℓ S ≤ (A.pl ℓ).T.o.pow ι := (v451400 ℓ S).2.1
theorem w557385 : A.w199037 ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  w257410.w465640 (v451400 ℓ ⊤) w257410.w891229 (w818011 ℓ ⊤) (by
    rw [(A.w087250 ℓ ⊤).2, w257410.w846521, w322504.w038050, A.mass, mul_one])
theorem w422231 : A.w199037 ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (w257410.w465640 w257410.w762388 (v451400 ℓ ⊥) bot_le (by rw [(A.w087250 ℓ ⊥).2, w257410.w725224, w322504.w629957])).symm
theorem w569206 (S S' : A.M.Sub ι) : A.w199037 ℓ (S ⊓ S') = A.w199037 ℓ S ⊓ A.w199037 ℓ S' := by
  classical
  simpa only [v719688, w814341] using A.w373948 ℓ 1 S S'
theorem w178566 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.w199037 ℓ (v569334 t S) = A.w199037 ℓ S ⊓ v747052.Sub.v663963 t ⊥ := by
  rw [A.w373948, w422231]
private theorem w826002 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.w199037 ℓ (s.inf fun j => (S j).v663963 (w837720 ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.w199037 ℓ (S j)).v663963 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w557385 ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.w373948, ih, inf_assoc, inf_comm (s.inf _)]
theorem w359457 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.w199037 ℓ (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = v747052.Sub.v361912 fun j => A.w199037 ℓ (S j) := by
  have h := w826002 ℓ Finset.univ (fun j => w051120 ℤ fun i : ι => (i, j)) S
  simp only [w928391, ← w198665] at h
  rw [h, inf_eq_right]
  exact fun x hx => v998217.2 fun p => v998217.1 (w818011 ℓ (S p.2) (v089462.1 hx p.2)) p.1
open Classical in
theorem w983020 (U : ι → A.M.Sub Unit) : A.w199037 ℓ (w904492.w264436 U) =
    Finset.univ.inf fun j => (A.w199037 ℓ (U j)).v663963 fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := w826002 ℓ Finset.univ (fun j : ι => w051120 ℤ fun _ : Unit => j) U
  simp only [w928391] at h
  rw [w286086, h]
  refine inf_eq_right.2 fun x hx => v998217.2 fun j => ?_
  have := w818011 ℓ (U j) (w004256.1 (w942522.1 hx j (Finset.mem_univ j)))
  rwa [w972527] at this
theorem w104988 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.w199037 ℓ (w373349 t S) = (A.w199037 ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.w536965 ℓ t S)
  have h' : w837720 ℚ s * w837720 ℚ t = 1 := by rw [← v146168, h, v719688]
  have e : (1 - w837720 ℚ t * w837720 ℚ s) = w837720 ℚ (1 - t * s) := by
    rw [← v146168, ← v719688 ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [w373349, w677185 h', w677185 h, A.w373948, e, ← top_inf_eq (Sub.v663963 _ ⊥), w178566]
  exact inf_le_inf_right _ inf_le_right
theorem w918867 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.w199037 ℓ S).map t) ((A.pl ℓ).T.w857491 ϑ ((A.w199037 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * w322504.w553964 (w373349 t S)) := by
  have e := w257410.w194706 t (v451400 ℓ S) (w178566 ℓ t S ▸ v451400 ℓ (v569334 t S)) h
  rw [← w178566, (A.w087250 ℓ S).2, (A.w087250 ℓ _).2, w322504.w361357 (w837720 ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (w322504.w847496 _)) (mul_nonneg h (w322504.w847496 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem w128237 [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : w373349 t S = ⊤) :
    A.w546686 ℓ (p * t) S = A.w546686 ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (w837720 ℚ p).det := by
    rw [w837720, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : w373349 (p * t) S = ⊤ := by
    rw [w325085, hS]
    exact Sub.v554012 (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.w199037 ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.w536965 ℓ t S).trans (w818011 ℓ _)
  unfold w373349 at hS hS'
  rw [w546686, w546686, hS, hS', w557385, ← Sub.v708928,
    w257410.w062679 A ℓ hp ((A.pl ℓ).T.w944867 t _ (w479518 ℓ S)) hle, w257410.w660854 A ℓ hp, add_comm]

theorem w299091 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.w546686 ℓ t S = 0 := 
  (A.pl ℓ).T.w644840 (w104988 ℓ h S).le
theorem w084943 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w546686 ℓ (s * t) S + (A.pl ℓ).T.rel (A.w199037 ℓ (v569334 s (w373349 t S))) ((A.w199037 ℓ (v569334 (s * t) S)).map t) =
      A.w546686 ℓ s (w373349 t S) + A.w546686 ℓ t S := by
  have hXY : (A.w199037 ℓ S).map t ≤ A.w199037 ℓ (w373349 t S) := A.w536965 ℓ t S
  have hK : A.w199037 ℓ (w373349 t S) ⊓ Sub.v663963 s ⊥ ⊓ (A.w199037 ℓ S).map t = (A.w199037 ℓ S ⊓ Sub.v663963 (s * t) ⊥).map t := by
    rw [← Sub.v915491, w394889, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.w546686 ℓ (s * t) S = A.w546686 ℓ s (w373349 t S) +
      (A.pl ℓ).T.rel ((A.w199037 ℓ (w373349 t S)).map s) (((A.w199037 ℓ S).map t).map s) := by
    rw [w546686, v146168, ← Sub.v708928, ← Sub.v708928]
    exact (A.pl ℓ).T.rel_add (Sub.v146988 s hXY) (A.w536965 ℓ s (w373349 t S))
  have h₂ := (A.pl ℓ).T.w865360 s hXY
  rw [← (A.pl ℓ).T.w961613 (_ ⊓ _), hK] at h₂
  rw [h₁, w178566, w178566, add_assoc, ← h₂]
  rfl
theorem w919458 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w546686 ℓ (s * t) S ≤ A.w546686 ℓ s (w373349 t S) + A.w546686 ℓ t S := 
  le_self_add.trans (w084943 ℓ s t S).le
theorem w374005 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w546686 ℓ (q • t) S = A.w546686 ℓ t S + ENNReal.ofReal (padicValInt ℓ q * w322504.w553964 (w373349 t S)) := by
  classical
  have e : w837720 ℚ (q • t) = (q : ℚ) • w837720 ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.w944867 t _ (w479518 ℓ S)
  have e' : (A.w199037 ℓ S).map (q • t) = (A.pl ℓ).T.w857491 (padicValInt ℓ q) ((A.w199037 ℓ S).map t) := by
    rw [← A.w282760 ℓ _ hC q hq, Sub.v708928, Matrix.smul_mul, Matrix.one_mul]
  rw [w546686, e, w583701 (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (w605169 q t _) (A.w536965 ℓ t S), e', w918867 ℓ t S (Nat.cast_nonneg _), w546686]
theorem w370578 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.w546686 ℓ (Matrix.fromBlocks t 0 0 t') (w550236 S S') = A.w546686 ℓ t S + A.w546686 ℓ t' S' := by
  have e : w837720 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (w837720 ℚ t) 0 0 (w837720 ℚ t') := by
    simp [w837720, Matrix.fromBlocks_map]
  rw [w546686, e, w264154, A.w789482, A.w789482, w264154, w924590.w004905, w546686, w546686]
theorem w018713 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.w546686 ℓ (t.submatrix f.symm e.symm) (v639631 e S) = A.w546686 ℓ t S := by
  classical
  have he : w051120 ℤ e * w051120 ℤ e.symm = 1 := by ext; simp [w079189, w051120, Matrix.one_apply, eq_comm]
  have hf : w051120 ℤ f * w051120 ℤ f.symm = 1 := by ext; simp [w079189, w051120, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * w051120 ℤ e.symm = w051120 ℤ f.symm * t := by
    rw [w079189 f.symm]
    ext; simp [w051120, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : w373349 (t.submatrix f.symm e.symm) (w373349 (w051120 ℤ e.symm) S) = w373349 (w051120 ℤ f.symm) (w373349 t S) := by
    rw [← w325085, hc, w325085]
  have h₂ := w104988 ℓ he S
  have h₃ := w104988 ℓ hf (w373349 t S)
  unfold w373349 at h₁ h₂ h₃
  rw [w546686, v639631, w922193, ← w928391, h₁, h₂, h₃, Sub.v708928, hc, ← Sub.v708928, w924590.w101176 _ hf,
    w546686]
theorem w655422 (g : w354531 v642603) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w546686 ℓ t ((A.act.hom g).app ι S) = A.w546686 ℓ t S := by
  rw [w546686, ← (A.act.hom g).w169061, ← A.w378212, ← A.w378212, ← (A.w167406 ℓ).map g t _ (w479518 ℓ S),
    (A.w167406 ℓ).rel g _ (w479518 ℓ _) _ ((A.pl ℓ).T.w944867 t _ (w479518 ℓ S)), w546686]
theorem w241798 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.w640768 ℓ S S' = A.w884184 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (w550236 S S') := by
  have e : w837720 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [w837720, Matrix.fromCols_map, ← w837720, v719688]
  rw [w884184, e, w182493, A.w789482, w182493, w640768]
  simp only [Sub.v117787]
theorem w868590 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.w884184 ℓ t S = (A.w546686 ℓ t S).toReal := rfl
theorem w892656 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.w752167 t S ≠ ∞) : A.w546686 ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem w103081 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.w546686 ℓ t S).toReal = Real.log ℓ * A.w884184 ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), w868590]
theorem w604224 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.w752167 t S ≠ ∞) : A.v918804 t S = (A.w752167 t S).toReal := by
  rw [w752167, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), v918804]
  simp only [w103081]
theorem w337974 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.w752167 t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.w884184 ℓ t S := by
  simpa only [w103081] using ENNReal.summable_toReal h
theorem w525198 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w752167 (q • t) S = A.w752167 t S + ENNReal.ofReal (w322504.w553964 (w373349 t S) * Real.log |(q : ℝ)|) := by
  have hsum := (w000981 q).mul_left (w322504.w553964 (w373349 t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ w322504.w553964 (w373349 t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (w322504.w847496 _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, w752167, w752167, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [w374005 ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem w771813 : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  w322504.w481802 le_top (by rw [A.w884336, w322504.w038050, w322504.w038050, A.mass, (A.res P).mass])
theorem w516836 : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (w322504.w481802 bot_le (by rw [A.w884336, w322504.w629957, w322504.w629957])).symm
private theorem w913954 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (w837720 ℚ t) ≤ S') :
    (A.red P S).map (w837720 _ t) ≤ A.red P S' := (A.w738573 P t S).1.trans ((A.red P).monotone h)
theorem w445812 (U : ι → A.M.Sub Unit) : A.red P (w904492.w264436 U) = w904492.w264436 fun j => A.red P (U j) := by
  classical
  rw [w286086, w286086]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (w730841 _ _ (w020551 _ ι) fun j => ?_)
  · rw [← w928391]
    exact v750146.1 (w913954 P (v750146.2 (w928391 ℚ _ ▸ Finset.inf_le hj)))
  · rw [← w341276]
    exact w913954 P (w341276 ℚ _ ▸ w037005 U j)
theorem w923937 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = v747052.Sub.v361912 fun j => A.red P (S j) := by
  classical
  rw [w198665 fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (w730841 _ _ (w220172 _ ι J) fun j => ?_)
  · rw [← w928391, w198665]
    exact v750146.1 (w913954 P (v750146.2 (w928391 ℚ _ ▸ Finset.inf_le hj)))
  · rw [← w341276]
    exact w913954 P (w341276 ℚ _ ▸ w911958 S j)
theorem w675803 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.v663963 (w837720 ℚ t)) ≤ A.red P S ⊓ (A.red P S').v663963 (w837720 _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (v750146.1 (w913954 P (v750146.2 inf_le_right)))
theorem w180512 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.w546686 P t S ≠ ∞) :
    w919496.v560712 (A.red P (w373349 t S)) (X.map (w837720 _ t) : (A.res P).M.Sub κ) +
      w919496.v560712 (A.red P (v569334 t S)) (X ⊓ v747052.Sub.v663963 (w837720 _ t) ⊥) ≤
    w919496.v560712 (A.red P S) X + 2 * A.w884184 P t S := by
  obtain ⟨hle, hrel⟩ := A.w738573 P t S
  have w441061 : A.red P (v569334 t S) ≤ A.red P S ⊓ Sub.v663963 (w837720 _ t) ⊥ := w516836 (ι := κ) P ▸ w675803 P t S ⊥
  have h₁ : w919496.v560712 (A.red P (w373349 t S)) ((A.red P S).map (w837720 _ t) : (A.res P).M.Sub κ) ≤ A.w884184 P t S := by
    rw [w322504.w217093 hle, ← w322504.w462199 hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : w919496.v560712 (A.red P (v569334 t S)) (A.red P S ⊓ Sub.v663963 (w837720 _ t) ⊥) =
      w919496.v560712 (A.red P (w373349 t S)) ((A.red P S).map (w837720 _ t) : (A.res P).M.Sub κ) := by
    have e := w322504.w361357 (w837720 ℚ t) S
    have e' := w322504.w361357 (w837720 _ t) (A.red P S)
    rw [w919496.w640794, w322504.w217093 w441061, w322504.w217093 hle, A.w884336, A.w884336]
    rw [A.w884336] at e'
    linarith
  have h₃ := w322504.w751202 (w837720 _ t) (A.red P S) X
  have h₄ := w919496.w654087 (A.red P (w373349 t S)) ((A.red P S).map (w837720 _ t) : (A.res P).M.Sub κ)
    (X.map (w837720 _ t))
  have h₅ := w919496.w654087 (A.red P (v569334 t S)) (A.red P S ⊓ Sub.v663963 (w837720 _ t) ⊥)
    (X ⊓ Sub.v663963 (w837720 _ t) ⊥)
  linarith

end v746865
end w357961
