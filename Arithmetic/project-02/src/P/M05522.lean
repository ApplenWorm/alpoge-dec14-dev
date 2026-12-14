import P.M83199
import P.M65452
import P.M67768
import P.M20740
import P.M76815

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace w439130.w705092.w151119

private lemma w709611 {O S : Type} [CommRing O] [CommRing S] {P : w042895 O} {n : ℕ}
    (h : P.IsHomogeneous n) (g : O →+* S) (c : S) (y : Fin 3 → S) :
    eval₂ g (fun k => c * y k) P = c ^ n * eval₂ g y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private lemma w192859 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : w042895 A) : v080867 Δ (map f G) = f (v080867 Δ G) := by
  simp only [v080867, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma w737241 {O E S : Type} [CommRing O] [CommRing E] [CommRing S] [Algebra E S]
    (f : O →+* E) (G : w042895 O) (y : Fin 3 → S) (l : Fin 3) :
    w466165 (map f G) y l = eval₂ ((algebraMap E S).comp f) y (pderiv l G) := by
  rw [w466165, pderiv_map, aeval_def, eval₂_map]

theorem w809711 : w427576 := by
  intro hsq δ Δ hδ hΔ O E _ _ _ _ _ _ G x X ρ c i hG w698623 hx hB hc hW
  obtain ⟨w162600, w966046, w435011, -, w168253⟩ := hB
  set f := algebraMap O E with w059655
  have hf : Function.Injective f := IsFractionRing.injective O E
  set κ := HahnSeries.ofPowerSeries ℤ E with w615772
  have hκ : Function.Injective κ := HahnSeries.ofPowerSeries_injective
  set m : (PowerSeries O) →+* PowerSeries E := PowerSeries.map f with w206037
  have hm : Function.Injective m := PowerSeries.map_injective f hf
  set ι : (PowerSeries O) →+* E⸨X⸩ := κ.comp m with w965666
  have hι : Function.Injective ι := hκ.comp hm
  set w889255 : O →+* PowerSeries E := (algebraMap E (PowerSeries E)).comp f with w680591
  choose P hP using fun j => w438592.w868406.w099902.w142036 (X j) (w966046 j).2
  obtain ⟨r, hr⟩ := w438592.w868406.w099902.w142036 ρ w435011
  have hP0 : ∀ j, PowerSeries.constantCoeff (P j) = x j := fun j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hP]
    exact (w966046 j).1
  have hr0 : PowerSeries.constantCoeff r = ρ.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hr]
    rfl
  have w320489 : ∀ (y : Fin 3 → PowerSeries E) (F : w042895 O),
      κ (eval₂ w889255 y F) = eval₂ ((algebraMap E E⸨X⸩).comp f) (fun j => κ (y j)) F := by
    intro y F
    rw [eval₂_comp_left]
    congr 1
  have w940141 : X = fun j => κ (P j) := funext fun j => (hP j).symm
  subst w940141
  have hPG : eval₂ w889255 P G = 0 := by
    apply hκ
    rw [w320489, map_zero, ← w162600, aeval_def, eval₂_map]
  have w215367 : ∀ l, (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l =
      r * eval₂ w889255 P (pderiv l G) := by
    intro l
    apply hκ
    have h1 := congrFun w168253 l
    have h2 := congrFun (w438592.w868406.w099902.w521468 κ P fun k => PowerSeries.derivative (R := E) (P k)) l
    have h3 : (fun k => LaurentSeries.derivative E (κ (P k))) =
        ⇑κ ∘ fun k => PowerSeries.derivative (R := E) (P k) :=
      funext fun k => w438592.w868406.w099902.w151410 (P k)
    rw [map_mul, w320489, hr, ← w737241]
    rw [h2, ← h3]
    exact h1
  set c₀ := c.powerSeriesPart with w495693
  have hcc : c = HahnSeries.single c.order 1 * κ c₀ :=
    (LaurentSeries.single_order_mul_powerSeriesPart c).symm
  have w654677 : PowerSeries.constantCoeff c₀ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using HahnSeries.coeff_order_eq_zero.not.mpr hc
  have hZc : ∀ j (n : ℕ), ∃ a, f a = PowerSeries.coeff n (c₀ * P j) := by
    intro j n
    have h : (c * κ (P j)).coeff ((n : ℤ) + c.order) ∈ (f.range : Set E) := hW j _
    have w562137 : c * κ (P j) = HahnSeries.single c.order 1 * κ (c₀ * P j) := by
      rw [map_mul, ← mul_assoc, ← hcc]
    rw [w562137, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries] at h
    exact RingHom.mem_range.mp h
  choose z hz using hZc
  set Z : Fin 3 → (PowerSeries O) := fun j => PowerSeries.mk (z j) with w634240
  have w677183 : ∀ j, m (Z j) = c₀ * P j := by
    intro j
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hz]
  obtain ⟨w271445, hj0⟩ := Function.ne_iff.mp hx
  have w019127 : Z ≠ 0 := by
    intro w512847
    have h := congrArg PowerSeries.constantCoeff (w677183 w271445)
    rw [w512847, Pi.zero_apply, map_zero, map_zero, map_mul, hP0] at h
    exact mul_ne_zero w654677 hj0 h.symm
  obtain ⟨g, hg0, Y, w515064, w655231⟩ := w438592.w868406.w389885.v916542 Z w019127
  have w597482 : Y ≠ 0 := by
    rintro rfl
    apply w019127
    funext j
    simp [w655231 j]
  set v := m g with w895335
  have w573381 : v ≠ 0 := (map_ne_zero_iff m hm).mpr hg0
  set Ŷ : Fin 3 → PowerSeries E := fun j => m (Y j) with w027749
  have w482259 : (fun k => v * Ŷ k) = fun k => c₀ * P k :=
    funext fun k => by simp only [v, Ŷ, ← map_mul, ← w655231 k, w677183]
  have w016298 : ∀ F : w042895 O, m (eval Y (map (algebraMap O (PowerSeries O)) F)) = eval₂ w889255 Ŷ F := by
    intro F
    rw [eval_map, eval₂_comp_left]
    congr 1
    ext a n
    simp [m, w889255, PowerSeries.coeff_C]
  have w937673 : eval Y (map (algebraMap O (PowerSeries O)) G) = 0 := by
    apply hm
    rw [w016298, map_zero]
    have h := w709611 hG w889255 v Ŷ
    rw [w482259, w709611 hG, hPG, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ w573381)
  have w529048 : ∀ l, v ^ (δ - 1) * eval₂ w889255 Ŷ (pderiv l G) =
      c₀ ^ (δ - 1) * eval₂ w889255 P (pderiv l G) := by
    intro l
    rw [← w709611 hG.pderiv, ← w709611 hG.pderiv, w482259]
  have w484831 : v ^ 2 • (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) =
      c₀ ^ 2 • (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) := by
    have h := congrArg (fun w : Fin 3 → PowerSeries E =>
      w ⨯₃ fun k => PowerSeries.derivative (R := E) (w k)) w482259
    rw [w438592.w868406.w099902.w638212, w438592.w868406.w099902.w638212] at h
    exact h
  set τ := P i ^ (δ - 3) * r with w536454
  have w036682 : ∀ l, τ * eval₂ w889255 Ŷ (pderiv l G) =
      Ŷ i ^ (δ - 3) * (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    have e1 := w529048 l
    have e2 := w215367 l
    have w694113 := congrFun w484831 l
    have w033666 : v * Ŷ i = c₀ * P i := congrFun w482259 i
    have w417236 : (v * Ŷ i) ^ k = (c₀ * P i) ^ k := by rw [w033666]
    simp only [Pi.smul_apply, smul_eq_mul, show k + 3 - 1 = k + 2 by omega] at e1 w694113
    simp only [τ, show k + 3 - 3 = k by omega]
    apply mul_left_cancel₀ (pow_ne_zero (k + 2) w573381)
    linear_combination (P i ^ k * r) * e1 - (v ^ k * Ŷ i ^ k) * w694113 -
      (c₀ ^ 2 * (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l) * w417236 -
      (P i ^ k * c₀ ^ (k + 2)) * e2
  set t := κ τ with w467053
  have w161638 : ∀ l, m (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      eval₂ w889255 Ŷ (pderiv l G) := by
    intro l
    rw [pderiv_map, w016298]
  have w197096 : ∀ l, m ((Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) =
      (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    have h := congrFun (w438592.w868406.w099902.w521468 m Y fun k => PowerSeries.derivative (R := O) (Y k)) l
    have hd : (⇑m ∘ fun k => PowerSeries.derivative (R := O) (Y k)) =
        fun k => PowerSeries.derivative (R := E) (Ŷ k) :=
      funext fun k => (w438592.w868406.w099902.v754637 f (Y k)).symm
    rw [hd] at h
    exact h
  have ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) := by
    intro l
    show κ τ * κ (m _) = κ (m _)
    rw [w161638, ← map_mul, w036682, map_mul m, map_pow m, w197096]
  obtain ⟨l, hl⟩ : ∃ l, eval₂ f x (pderiv l G) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    set w856600 : O →+* AlgebraicClosure E := (algebraMap E (AlgebraicClosure E)).comp f
    have w330347 : Function.Injective w856600 := (algebraMap E (AlgebraicClosure E)).injective.comp hf
    have w107972 : v080867 Δ (map w856600 G) ≠ 0 := by
      rw [w192859]
      exact (map_ne_zero_iff w856600 w330347).mpr w698623
    apply w107972
    refine (hΔ.2.2 (AlgebraicClosure E) (map w856600 G) (hG.map w856600)).mpr
      ⟨fun j => algebraMap E (AlgebraicClosure E) (x j), ?_, ?_⟩
    · intro h0
      apply hx
      funext j
      exact (algebraMap E (AlgebraicClosure E)).injective (by simpa using congrFun h0 j)
    · funext l
      have h := congrArg (algebraMap E (AlgebraicClosure E)) (hcon l)
      rw [map_zero, eval₂_comp_left] at h
      rw [w737241, Algebra.algebraMap_self, RingHom.id_comp]
      exact h
  have w564680 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0 := by
    refine ⟨l, fun h0 => hl ?_⟩
    have h1 := congrArg PowerSeries.constantCoeff (w529048 l)
    have h2 : PowerSeries.constantCoeff (eval₂ w889255 P (pderiv l G)) = eval₂ f x (pderiv l G) := by
      rw [eval₂_comp_left]
      have hx' : (⇑PowerSeries.constantCoeff ∘ P) = x := funext hP0
      rw [hx']
      congr 1
    rw [← w161638, h0, map_zero, mul_zero, map_zero, map_mul, map_pow, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ w654677)
  have w886000 := fun j => w438592.w868406.w863937.w030078 hsq hδ hΔ ι (hG.map (algebraMap O (PowerSeries O))) w937673 (t := t)
    (fun k => ⟨_, (ht k).symm⟩) j
  have w823260 : v080867 Δ (map (algebraMap O (PowerSeries O)) G) =
      algebraMap O (PowerSeries O) (v080867 Δ G) := w192859 _ _ _
  have w283891 : t ^ 2 * ι (v080867 Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    w438592.w868406.w389885.v688444 ι hι w515064 w597482 fun j => (w886000 j).1
  have w745081 : t * ι (v080867 Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    w438592.w868406.w389885.v688444 ι hι w515064 w597482 fun j => (w886000 j).2
  have hconst : ∀ b : PowerSeries E, κ b ∈ ι.range → PowerSeries.constantCoeff b ∈ f.range := by
    rintro b ⟨q, hq⟩
    have hb : m q = b := hκ hq
    refine ⟨PowerSeries.constantCoeff q, ?_⟩
    rw [← hb, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  have w551961 : PowerSeries.constantCoeff τ = x i ^ (δ - 3) * ρ.coeff 0 := by
    simp [τ, hP0, hr0]
  have w419773 : ∀ a : O, ι (algebraMap O (PowerSeries O) a) = κ (PowerSeries.C (f a)) := by
    intro a
    show κ (m _) = _
    congr 1
    ext n
    simp [m, PowerSeries.coeff_C]
  refine ⟨?_, fun w867788 => ?_⟩
  · have h := hconst (τ ^ 2 * PowerSeries.C (f (v080867 Δ G)))
      (by rw [map_mul, map_pow, ← w419773, ← w823260]; exact w283891)
    simpa [w551961] using h
  · have h := w438592.w868406.w529652.w226205 ι hι hG w867788 w515064 w937673 w564680 i ht w698623 (by rw [← w823260]; exact w745081)
    have h' := hconst τ h
    rwa [w551961] at h'

end w439130.w705092.w151119
