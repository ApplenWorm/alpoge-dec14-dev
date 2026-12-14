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
  exact Matrix.map_mul.symm.trans
    ((congrArg (Matrix.map · (Int.castRingHom R)) h).trans (Matrix.map_one _ (map_zero _) (map_one _)))

theorem w886869 {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : w837720 R (w223589 ℤ e) = w223589 R e := by
  ext k i; by_cases h : e i = k <;> simp [w837720, w223589, h]

theorem w535430 {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : w223589 ℤ e.symm * w223589 ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [w223589, Ne.symm hk]) (by simp)]
  by_cases hij : i = j <;> simp [w223589, Matrix.one_apply, hij, eq_comm]

theorem v747052.Sub.w896079 {R : Type} [CommRing R] {M : v747052.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (v747052.Sub.v361912 U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  classical
  show (v747052.Sub.v361912 U).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) = _
  refine le_antisymm (v747052.Sub.w122697.2 fun v w573381 => ?_) (Finset.sup_le fun j _ w hw => ?_)
  · show v089970 M.W _ v ∈ (Finset.univ.sup U).1
    rw [show v089970 M.W (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) v = ∑ j, fun _ => v ((), j) by
      funext ⟨⟩; simp [w830422, Fintype.sum_prod_type, Finset.sum_apply], v747052.Sub.w797022]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => (U j).1) (Finset.mem_univ j) (v747052.Sub.v089462.1 w573381 j)
  · refine v747052.Sub.v501117.2 ⟨fun p => if p.2 = j then w p.1 else 0, v747052.Sub.v089462.2 fun k => ?_, ?_⟩
    · obtain rfl | hk := eq_or_ne k j; exacts [by simpa using hw, by simp only [hk, ite_false]; exact zero_mem _]
    · funext ⟨⟩; simp [w830422, Fintype.sum_prod_type]

namespace v746865
variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem w073789 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    v569334 t S = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  simpa [← w963817, w481759 ℚ h, v834731] using
    congrArg (v089970 A.M.W (w837720 ℚ s)) ((Submodule.mem_bot ℚ).1 hx.2)

theorem w740316 (n : A.X ℓ) : A.w689796 ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [v746865.w689796, w422231]; exact (A.pl ℓ).T.w753899 n.pt.2

theorem w349116 {n : A.X ℓ} (hn : (A.pl ℓ).w907786 n = 0) : A.w689796 ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [w689796, w557385, (A.pl ℓ).T.w034898 n.pt.2, show (A.pl ℓ).T.tow738040.w907786 n.pt.1 = 0 from hn, mul_zero]

theorem w978424 (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.w689796 ℓ (w550236 S S') n = A.w689796 ℓ S n + A.w689796 ℓ S' n := by
  rw [w689796, w689796, w689796, w550236, A.w789482]; exact v556251.w375942 (A.w087250 ℓ S).1 (A.w087250 ℓ S').1 n.pt.2

theorem w012712 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.w689796 ℓ (w373349 t S) n = A.w689796 ℓ S n := by
  rw [w689796, w689796, w104988 ℓ h]; exact v556251.w056119 h (A.w087250 ℓ S).1 n.pt.2

theorem w239479 (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.w689796 ℓ (v639631 e S) n = A.w689796 ℓ S n := by
  classical
  rw [v639631, ← w886869]; exact w012712 ℓ (w535430 e) S n

theorem w419325 (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.w689796 ℓ (w904492.w264436 U) n = ∑ j, A.w689796 ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ U : ι → A.M.Sub Unit, A.w689796 ℓ (w904492.w264436 U) n = ∑ j, A.w689796 ℓ (U j) n) ?_ ?_ ?_ ι
  · intro α β _ e ih U
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [show w904492.w264436 U = v639631 e (w904492.w264436 (U ∘ e)) by rw [w901829.w823166]; congr 1; funext b; simp, w239479, ih]
    exact e.sum_comp (fun b => A.w689796 ℓ (U b) n)
  · intro U; rw [show U = fun _ => ⊥ from funext (·.elim), w901829.w738055, w740316]; simp
  · intro α _ ih U
    rw [show w904492.w264436 U = v639631 (Equiv.optionEquivSumPUnit α).symm (w904492.w264436 (Sum.elim (U ∘ some) fun _ => U none))
      by rw [w901829.w823166]; congr 1; funext o; cases o <;> rfl, w239479, w901829.w558624, w978424, ih,
      w901829.w778425, Fintype.sum_option, add_comm]
    rfl

theorem w378804 {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).w907786 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.w689796 ℓ (y.step a) n := by
  rw [(A.pl ℓ).w832949 y hy n hn]; simp only [v746865.w689796, A.w922226]

theorem w308687 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.w546686 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (w550236 S S') =
      (A.pl ℓ).T.rel (A.w199037 ℓ (S ⊔ S')) (A.w199037 ℓ S ⊔ A.w199037 ℓ S') := by
  simp [w546686, w837720, Matrix.fromCols_map, Matrix.map_one, v747052.Sub.w182493, A.w789482]

theorem w746029 (d : v622112 A) {S S' : A.M.Sub ι} (hS : A.v968609 S) (hS' : A.v968609 S') (n : A.X ℓ) :
    A.w689796 ℓ S n + A.w689796 ℓ S' n - A.w640768 ℓ S S' ≤ A.w689796 ℓ (S ⊔ S') n + A.w689796 ℓ (S ⊓ S') n := by
  classical
  simpa only [v746865.w689796, w640768, w569206] using (A.pl ℓ).T.w772769 (A.w087250 ℓ S).1 (A.w087250 ℓ S').1
    (A.w087250 ℓ (S ⊔ S')).1 (sup_le ((A.w199037 ℓ).monotone le_sup_left) ((A.w199037 ℓ).monotone le_sup_right))
    (by rw [← w308687]; exact w892656 ℓ (d.summable _ _ (w999643 hS hS'))) n.pt.2

theorem w933927 (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.w199037 P (s.sup S)) (s.sup fun j => A.w199037 P (S j)) := by
  have c : ∀ (K : Type) [CommRing K], w837720 K (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) =
      fun _ _ => 1 := fun K _ => by ext; simp [w837720]
  have key := (A.w738573 P (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (v747052.Sub.v361912 fun j : s => S j)).2
  rw [c, c, w923937, w359457, show (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 from rfl,
    v747052.Sub.w896079, v747052.Sub.w896079, v747052.Sub.w896079, Finset.univ_eq_attach, Finset.sup_attach] at key
  convert key using 2 <;> exact le_antisymm
    (Finset.sup_le fun j hj => Finset.le_sup_of_le (Finset.mem_attach s ⟨j, hj⟩) le_rfl)
    (Finset.sup_le fun j _ => Finset.le_sup_of_le j.2 le_rfl)

theorem w103714 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : w510657 y δ R) : w510657 (A.w420401 P y) δ R :=
  ⟨fun a => by simp only [w345391, hy.1 a], by rw [w345391, hy.2.1, w771813],
    fun a ha => by rw [w345391, hy.2.2 a ha, w516836]⟩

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
  have hfin := d.w320968 hδ w971534 w001209 hy hz P i
  simp only [w510657.w823686 hδ (w103714 P hy) (w103714 P hz) i, w345391]
  refine (w919496.w895721 _ (Finset.sup_mono_fun
    (f := fun j : ℤ => A.red P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))
    fun j _ => (A.red P).monotone.map_inf_le _ _)).trans ?_
  rw [w510657.w823686 hδ hy hz i] at hfin ⊢; rw [← w322504.w377411]
  exact ENNReal.toReal_mono hfin (w933927 P _ _)

theorem w781438 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂w560912.w663959 (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) ≤ 2 * A.v345744 P y z := by
  have hX := w103714 P (w510657.box hδ (w510657.w793731 hδ hy) (w510657.w793731 hδ hz))
  have hY := w510657.box hδ (w103714 P (w510657.w793731 hδ hy)) (w103714 P (w510657.w793731 hδ hz))
  have hI := w095602 (r := 2 * ⌊R / δ⌋₊)
    (f := fun a => w919496.rel ((A.w420401 P (y ⊞₂ z)).step a) ((A.w420401 P y ⊞₂ A.w420401 P z).step a)) hδ
    (fun a => by simp only [← hX.1 a, ← hY.1 a])
    (fun a ha => by
      have h : a ≤ -(⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ) := by push_cast at ha; linarith
      simp [top_unique (hX.2.1.symm.trans_le (w560912.anti _ h)), top_unique (hY.2.1.symm.trans_le (w560912.anti _ h)),
        w919496.rel])
    (fun a ha => by simp [hX.2.2 a (by push_cast at ha; linarith), w919496.rel])
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hI
  rw [w560912.w349975 (by simp only [w194888, w560912.w115079]), hI, w844771 P hδ hy hz]
  gcongr with i; exact w170360 d hδ w971534 w001209 hy hz P i

end v622112
end w357961
