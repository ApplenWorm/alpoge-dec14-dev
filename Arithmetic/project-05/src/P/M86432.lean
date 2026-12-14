module

public import P.M58991
public import P.M88990
public import P.M17767
public import P.M38654

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w481759 {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : w837720 R s * w837720 R t = 1 := by
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem w886869 {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : w837720 R (w223589 ℤ e) = w223589 R e := by
  ext k i
  simp [w223589]

theorem w535430 {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : w223589 ℤ e.symm * w223589 ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [w223589, hk.symm]) (by simp)]
  simp [w223589, Matrix.one_apply, eq_comm]

theorem v747052.Sub.w896079 {R : Type} [CommRing R] {M : v747052.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (v747052.Sub.v361912 U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (v747052.Sub.w579179 (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (v747052.Sub.v117787 _)

namespace v746865
variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem w073789 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    v569334 t S = ⊥ := by
  rw [v569334, v747052.Sub.v751309 (w481759 ℚ h), inf_bot_eq]

theorem w740316 (n : A.X ℓ) : A.w689796 ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [w689796, w422231, v556251.w753899 n.pt.2]

theorem w349116 {n : A.X ℓ} (hn : (A.pl ℓ).w907786 n = 0) : A.w689796 ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [w689796, w557385, v556251.w034898 n.pt.2, ← w877358.w907786, hn, mul_zero]

theorem w978424 (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.w689796 ℓ (w550236 S S') n = A.w689796 ℓ S n + A.w689796 ℓ S' n := by
  rw [w689796, w550236, A.w789482, v556251.w375942 (A.w087250 ℓ S).1 (A.w087250 ℓ S').1 n.pt.2, w689796, w689796]

theorem w012712 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.w689796 ℓ (w373349 t S) n = A.w689796 ℓ S n := by
  rw [w689796, w104988 ℓ h, v556251.w056119 h (A.w087250 ℓ S).1 n.pt.2, w689796]

theorem w239479 (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.w689796 ℓ (v639631 e S) n = A.w689796 ℓ S n := by
  classical
  rw [← w012712 ℓ (w535430 e) S n, w373349, w886869]

theorem w419325 (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.w689796 ℓ (w904492.w264436 U) n = ∑ j, A.w689796 ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.w689796 ℓ (w904492.w264436 U) n = ∑ j, A.w689796 ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := w239479 ℓ e (w904492.w264436 (U ∘ e)) n
    rw [w901829.w823166, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [w901829.w791961 (w904492.w264436 U) ⊥, w740316, Fintype.sum_empty]
  · have h := w239479 ℓ (Equiv.optionEquivSumPUnit α) (w904492.w264436 U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [w901829.w823166, e, w901829.w558624, w901829.w778425, w978424, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem w378804 {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).w907786 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.w689796 ℓ (y.step a) n := by
  simp only [(A.pl ℓ).w832949 y hy n hn, w689796, A.w922226]

theorem w308687 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.w546686 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (w550236 S S') =
      (A.pl ℓ).T.rel (A.w199037 ℓ (S ⊔ S')) (A.w199037 ℓ S ⊔ A.w199037 ℓ S') := by
  have cast : w837720 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [w546686, w550236, cast, A.w789482, v747052.Sub.w182493, v747052.Sub.v117787]

theorem w746029 (d : v622112 A) {S S' : A.M.Sub ι} (hS : A.v968609 S) (hS' : A.v968609 S') (n : A.X ℓ) :
    A.w689796 ℓ S n + A.w689796 ℓ S' n - A.w640768 ℓ S S' ≤ A.w689796 ℓ (S ⊔ S') n + A.w689796 ℓ (S ⊓ S') n := by
  classical
  have fin := w892656 ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (w999643 hS hS'))
  rw [w308687] at fin
  simp only [w689796, w569206]
  exact v556251.w772769 (A.w087250 ℓ S).1 (A.w087250 ℓ S').1 (A.w087250 ℓ _).1 ((A.w199037 ℓ).mono.le_map_sup S S') fin n.pt.2

theorem w933927 (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.w199037 P (s.sup S)) (s.sup fun j => A.w199037 P (S j)) := by
  have h := (A.w738573 P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (v747052.Sub.v361912 fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      w837720 R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [w923937, w359457, cast, cast, v747052.Sub.w896079, v747052.Sub.w896079, v747052.Sub.w896079] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.w199037 P (S j)] using h

theorem w103714 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : w510657 y δ R) : w510657 (A.w420401 P y) δ R :=
  hy.v470658 _ _ _

end v746865

namespace v622112
open v746865
variable {A : v746865} (d : v622112 A) {y z : A.M.F} {δ R : ℝ}
include d

theorem w170360 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (P : Nat.Primes) (i : ℤ) :
    w919496.rel ((A.w420401 P (y ⊞₂ z)).step (i * δ)) ((A.w420401 P y ⊞₂ A.w420401 P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.w199037 P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.w199037 P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have fin := d.w320968 hδ w971534 w001209 hy hz P i
  rw [w345391, (w103714 P hy).w823686 hδ (w103714 P hz)]
  rw [hy.w823686 hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (w919496.w895721 _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [w919496.rel, inf_eq_right.2 low, w322504.w230914, w322504.w230914, ← w322504.w462199 low]
  exact ENNReal.toReal_mono fin (w933927 P s S)

theorem w781438 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂w560912.w663959 (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) ≤ 2 * A.v345744 P y z := by
  have hw := w103714 P ((hy.w793731 hδ).box hδ (hz.w793731 hδ))
  have hw' := (w103714 P (hy.w793731 hδ)).box hδ (w103714 P (hz.w793731 hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [w560912.w349975 (by simp only [w194888, w560912.w115079]), w844771 P hδ hy hz,
    w095602 hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => w919496.w644840 (by rw [hw'.w694196.low a (two ▸ ha)]; exact le_top))
      (fun a ha => w919496.w644840 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.w170360 hδ w971534 w001209 hy hz P i

end v622112
end w357961
