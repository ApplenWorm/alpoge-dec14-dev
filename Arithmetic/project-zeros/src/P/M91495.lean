module

public import P.M52442
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

namespace w516558

variable {p : ℕ} [Fact p.Prime]

theorem w492250 {n : ℕ} (hn : 0 < n) {x y : v608917 p} (hxy : (p : v608917 p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : v608917 p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem w790418 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (v608917 p)}
    (hgh : ∀ a b, (p : v608917 p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => w492250 hn (hgh a b)

theorem w736178 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (v608917 p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem w101521 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (v608917 p)} {g : Matrix B B (v608917 p)}
    (hL : w012146 L) (hg : IsUnit g.det) : w012146 (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := w080701.w702044 p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← w736178]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold w012146
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem w547249 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (v608917 p)) {g h : Matrix B B (v608917 p)}
    (hgh : ∀ a b, (p : v608917 p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : v608917 p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end w516558

open w516558 in
theorem w240892 : w516558 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨w557112, w399197⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a w512847 hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, w736178, ← w790418 hn hgh, ← w736178]
    exact (w557112.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, w752278⟩ := w399197 Z L a w512847 hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, w557215⟩ := w752278 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) w512847 (w101521 (hL i) w557112) (w547249 (L i) hgh)
    have hi : w623087 (w169362 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := w557215 i
    rw [hc] at hi
    exact hi

end w920300.w296662.w565755.v249888
