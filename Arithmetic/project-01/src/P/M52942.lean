import P.M63483
import P.M48459
import P.M45523
import P.M60546
import P.M06258
import P.M87488

noncomputable section
namespace w439130.v274497
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655
open w439130.v262029.w988133.w233111 (w645369)
open w439130.v262029.w988133.w233111.w895891 (w164211 w772353 w569047)
open w439130.v262029.w988133.w233111.w596211
  (w272356 w656359 w652693)
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)
open Height

namespace w342763

attribute [-instance] HahnSeries.powerSeriesAlgebra

def w637482 (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

def w186943 (k : Type) [Field k] : v294081 (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (w637482 k).symm.toRingHom

variable {k : Type} [Field k]

theorem w091769 (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (w186943 k).A ∧
      (w186943 k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (w186943 k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (w186943 k).A) = w637482 k f := rfl
  simp only [v294081.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((w637482 k).symm (w637482 k f)) = _
  rw [RingEquiv.symm_apply_apply]

theorem w820955 (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (w186943 k).A ∧
      (w186943 k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.algebraMap_apply]
    rfl
  rw [h]
  simpa using w091769 (PowerSeries.C r)

theorem w328942 {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem w856659 (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

theorem w629789 {b : ℕ} {G G' : ℕ → ℕ} (h : v817492.v155653 b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, w350180⟩, w004267⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := w350180 y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [w522146] at h1
    omega
  have w759487 : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have w846214 : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le w759487 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := w004267 x
  omega

theorem w293534 {d : ℕ} {𝓛 : v963597 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (w573381 : w397901 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = w021680 c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [w439130.One.w021125, w164211]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := w573381.2 b i hi
  calc ∑ l, c' b * v b l * w021680 c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, w021680 c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem w616042 {b : ℕ} {G G' : ℕ → ℕ} (w424931 : v817492.v155653 b G G')
    (w468319 : w737740 b G)
    [NumberField k] {d g : ℕ} {𝓛 : v963597 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.v074912 g) (w659003 : w960950 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (w579418 : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : v992012 g f) (w741467 : aeval a f = 0) (w463882 : aeval γ f ≠ 0) :
    w739731 (G' g) (G' g * v319926 c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with w712321
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    w856659
  have w892833 : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with w634853
  have hx' : ∀ l, x' l ∈ (w186943 k).A ∧ (w186943 k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact w091769 (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := w164211 (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [w772353, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (w579418 i hi)
    rw [map_zero, w328942 ψ hψ] at h
    rw [← key]
    exact h
  have het : w991101 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    w272356 _ c 𝓛.R x'
      (w569047 (w186943 k) c 𝓛.R a x' w820955 hx' hzero' w659003)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, w614946⟩ := w468319 g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (w450958.w903527 hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, w328942 ψ w892833]
  rw [hy] at w614946
  have hyA := w091769 (aeval γ f)
  have hyv : (w186943 k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, w328942 (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact w741467
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    w463882 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := w656359 w645369 (w186943 k) w820955
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv w614946
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w875819 := w629789 w424931 g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast w875819
  refine w652693 hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * v319926 c := rfl

end w342763

open w342763 in
theorem w842532 : w342763 := by
  intro w691869 b G G' w424931 _ w468319 k _ _ d g N 𝓛 c a v ξ hdb hsize w659003 htan hξ
  classical
  by_cases hrel : w739731 (G' g) (G' g * v319926 c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, w579418⟩ := w691869 k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) w659003 (w293534 htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra w713276
  exact hrel (w616042 w424931 w468319 hdb hsize w659003 γ (fun l => (hγ l).1) w579418 (hξ i)
    hi w713276)

end w439130.v274497
