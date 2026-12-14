import Mathlib
import P.M98368
import P.M56658
import P.M58626
import P.M80464

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P
namespace w262007

open Polynomial Filter Topology

noncomputable section

theorem w023085 (n : ℕ) : ∀ F : v129527[X], F.Monic → F.natDegree = n →
    ∃ (e : ℕ+) (m : Multiset v129527), F.map (w444202 e) = (m.map fun a => X - C a).prod := by
  induction n with
  | zero =>
    intro F hF hn
    refine ⟨1, 0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, eq_one_of_monic_natDegree_zero hF hn,
      Polynomial.map_one]
  | succ n ih =>
    intro F hF hn
    have w115941 : (F.map ev).Monic := hF.map ev
    have w795580 : (F.map ev).natDegree = n + 1 := by rw [hF.natDegree_map, hn]
    have hF0 : F.map ev ≠ 0 := w115941.ne_zero
    obtain ⟨w253539, hy0⟩ := IsAlgClosed.exists_root (F.map ev) (by
      rw [degree_eq_natDegree hF0, w795580]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨e, y, -, hy⟩ := w844694 F w253539 hF0 hy0
    have w826622 : (F.map (w444202 e)).Monic := hF.map _
    have hQ := mul_divByMonic_eq_iff_isRoot.mpr hy
    have w544475 : (F.map (w444202 e) /ₘ (X - C y)).Monic :=
      (monic_X_sub_C y).of_mul_monic_left (by rw [hQ]; exact w826622)
    have w308868 : (F.map (w444202 e) /ₘ (X - C y)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C y), hF.natDegree_map, hn, natDegree_X_sub_C]
      omega
    obtain ⟨e2, w066881, w304552⟩ := ih _ w544475 w308868
    refine ⟨e2 * e, w444202 e2 y ::ₘ w066881, ?_⟩
    rw [← w439969 w423271, ← Polynomial.map_map, ← hQ, Polynomial.map_mul, w304552,
      Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, map_X, map_C]

def w768416 : w400965 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] where
  toFun f := Germ.map (fun z : ℂ => C z) f
  map_one' := by
    show Germ.map _ ((fun _ => (1 : ℂ) : ℂ → ℂ) : w400965) = ((fun _ => (1 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
  map_mul' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f * g : ℂ → ℂ) : w400965) = Germ.map _ (f : w400965) * Germ.map _ (g : w400965)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
    congr 1
    try (funext z; simp)
  map_zero' := by
    show Germ.map _ ((fun _ => (0 : ℂ) : ℂ → ℂ) : w400965) = ((fun _ => (0 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
    try (funext z; simp)
  map_add' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f + g : ℂ → ℂ) : w400965) = Germ.map _ (f : w400965) + Germ.map _ (g : w400965)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    congr 1
    try (funext z; simp)

def w262003 : v129527 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] := w768416.comp v129527.subtype

theorem w855143 (b : v129527) :
    w262003 b = ((fun s => C (v688623 b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ (b : w400965) = _
  rw [← w559492 b, Germ.map_coe]
  rfl

theorem w321700 (e : ℕ+) (b : v129527) :
    w262003 (w444202 e b) = ((fun s => C (v688623 b (s ^ (e : ℕ))) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ ((b : w400965).compTendsto (fun t : ℂ => t ^ (e : ℕ)) (w322321 e)) = _
  rw [← w559492 b, Germ.coe_compTendsto, Germ.map_coe]
  rfl

theorem w675125 (φ : v129527 →+* Germ (𝓝 (0 : ℂ)) ℂ[X]) (g : v129527 → ℂ → ℂ)
    (hφ : ∀ b, φ b = ((fun s => C (g b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])) (F : v129527[X]) :
    F.eval₂ φ ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) =
      ((fun s => ∑ j ∈ Finset.range (F.natDegree + 1), C (g (F.coeff j) s) * X ^ j :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  rw [eval₂_eq_sum_range]
  calc ∑ j ∈ Finset.range (F.natDegree + 1), φ (F.coeff j) * ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) ^ j
      = ∑ j ∈ Finset.range (F.natDegree + 1),
          Germ.coeRingHom (𝓝 (0 : ℂ)) (fun s => C (g (F.coeff j) s) * X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ]
        rfl
    _ = Germ.coeRingHom (𝓝 (0 : ℂ))
          (∑ j ∈ Finset.range (F.natDegree + 1), fun s => C (g (F.coeff j) s) * X ^ j) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [Finset.sum_fn]
        rfl

theorem w407893 (m : Multiset v129527) (h : v129527 → ℂ → ℂ[X]) :
    (m.map fun y => ((h y : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])).prod =
      ((fun s => (m.map fun y => h y s).prod : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem w186721 (a : v129527) (ha : a ≠ 0) (e : ℕ+) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), v688623 a (s ^ (e : ℕ)) ≠ 0 := by
  obtain ⟨g, hg, hfg⟩ := w689626 a
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), v688623 a z ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply ha
      apply Subtype.ext
      rw [← w559492 a]
      show ((v688623 a : ℂ → ℂ) : w400965) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : w400965)
      exact Germ.coe_eq.mpr (hfg.trans (h.mono fun z hz => hz))
    · filter_upwards [h, hfg.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz']
      exact hz
  have ht : Tendsto (fun s : ℂ => s ^ (e : ℕ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(w322321 e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero _ hs
  exact ht.eventually h1


theorem w050584 : w155249 := by
  classical
  intro F hF
  have hA := w186721 F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
  by_cases hd : F.natDegree = 0
  · refine ⟨1, 0, ?_⟩
    filter_upwards [hA 1] with s hs w hw
    exfalso
    have h2 : (w264126 F (s ^ ((1 : ℕ+) : ℕ))).eval w = v688623 F.leadingCoeff (s ^ ((1 : ℕ+) : ℕ)) := by
      simp [w264126, hd, leadingCoeff]
    exact hs (h2.symm.trans hw.eq_zero)
  have w110546 : 1 ≤ F.natDegree := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨e, m, hm⟩ := w023085 _ _ (monic_integralNormalization hF) rfl
  refine ⟨e, m, ?_⟩
  have key := integralNormalization_eval₂_leadingCoeff_mul w110546 (w262003.comp (w444202 e))
    ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
  rw [← eval₂_map, hm, eval₂_multiset_prod, Multiset.map_map,
    w675125 (w262003.comp (w444202 e)) (fun b s => v688623 b (s ^ (e : ℕ)))
      (fun b => w321700 e b)] at key
  have w728137 : (m.map ((eval₂ w262003 ((w262003.comp (w444202 e)) F.leadingCoeff *
        ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]))) ∘ fun a => X - C a)) =
      m.map fun y => ((fun s => C (v688623 F.leadingCoeff (s ^ (e : ℕ))) * X - C (v688623 y s) :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [w321700, w855143]
    rfl
  rw [w728137, w407893, RingHom.comp_apply, w321700] at key
  have w000881 := Germ.coe_eq.mp key
  filter_upwards [w000881.filter_mono nhdsWithin_le_nhds, hA e] with s hs hAs w hw
  have h2 := congrArg (eval w) hs
  simp only [eval_multiset_prod, Multiset.map_map] at h2
  have h3 : eval w ((C (v688623 F.leadingCoeff (s ^ (e : ℕ))) ^ (F.natDegree - 1) *
      ∑ j ∈ Finset.range (F.natDegree + 1), C (v688623 (F.coeff j) (s ^ (e : ℕ))) * X ^ j)) = 0 := by
    rw [eval_mul]
    have h4 : eval w (∑ j ∈ Finset.range (F.natDegree + 1),
        C (v688623 (F.coeff j) (s ^ (e : ℕ))) * X ^ j) = 0 := hw.eq_zero
    rw [h4, mul_zero]
  have h5 := h2.trans h3
  obtain ⟨v, w573381, w961853⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h5)
  refine ⟨v, w573381, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X] at w961853
  rw [eq_div_iff hAs]
  linear_combination w961853

end

end w262007

theorem w016570 : w226324 := fun F hF => w262007.w023085 _ F hF rfl

theorem w889625 : w155249 := w262007.w050584

theorem w720873 : w260135 := ⟨w844694, w016570, w889625⟩

end w099071.P
