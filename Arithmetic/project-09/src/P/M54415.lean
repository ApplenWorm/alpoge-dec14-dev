module

public import P.M95002
import P.M25398

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
namespace w765227
variable (X : v287062 a)

def w564969 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (w166090 w383107 (w924615 i) + r • e p 0)
def w383353 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (w564969 X i)
def w573413 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (w564969 X OnePoint.infty r') fun s => w564969 X s (r + s * r')

section w199009
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem w876446 (i r) : w225675 (w564969 X i r) = w225675 (X.f 0) := by
  refine X.w211348 fun h => ?_
  cases i with
  | infty => simpa [w924615] using congrArg (w864331 p 2) h
  | coe s => simpa [w924615] using congrArg (w864331 p 1) h
theorem w231323 : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, w383353 X (X.f 0) i = fun t => X.F (w101917 (w924615 i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := w686975 (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, w383353, w101917]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, w383353, w101917, w564969]
    · rw [h₃ t ht, ← X.w306921 t _ ht]
      simp [w383353, w101917, w564969, smul_inv_smul₀ ht, add_comm]
theorem w906550 (r r' : ZMod p) :
    w573413 X r r' = fun t => X.F (w482381 (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [w573413, w564969, w482381, w924615]
  | coe t =>
    simp only [w573413, w564969, w482381, w924615, OnePoint.elim_some, map_add, _root_.map_smul, w331788, w758855]
    congr 1
    module
theorem w832662 (y y' : M.F) (i) : ∑ t, dist (w383353 X y i t) (w383353 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end w199009

theorem w551695 (g : w921064 p) : w980156 (fun s => X.F (w482381 (g.1 (e p 0)) (g.1 (e p 1)) s)) = w225675 X.w725965 := by
  rw [w221001, ← w343754 (fun s => X.F (w924615 s)) (a.hom g) (a.w553964 g Unit)]
  refine congrArg w980156 (funext fun s => ?_)
  rw [← w482129, ← w643922, ← X.w062493 g _ (w888454 s), w696799.w392085]
theorem w499294 (r r' : ZMod p) : w980156 (w573413 X r r') = w225675 X.w725965 := by
  obtain ⟨g, h₁, h₂⟩ := w262197 (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [w906550, ← h₁, ← h₂, w551695]

namespace w514595
variable {X} {j : ℕ} {c : v174840 M} {η : ℝ} (h : w514595 X j c η)
include h
theorem w157491 (i) : w225675 (w029595 X j c (w924615 i)) = w225675 X.w725965 := by
  obtain ⟨g, hg⟩ := w615419 i
  rw [← hg, ← h.w046898 g (v107074 0), w696799.w392085, w438667, w879535]
theorem w675264 (i) : w225675 X.w725965 - η ≤ w980156 (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := w231323 X
  have w994276 := w441739 (w383353 X (X.f 0) i) (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i)
  rw [w832662, dist_comm, eq, w639365 fun s => X.F (w101917 (w924615 i) s), ← w597825 _ j (0 : K) c,
    ← w029595, h.w157491] at w994276
  linarith [h.w305471]
theorem w696194 (i) : dist ((w351248 (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i)).w467236 j OnePoint.infty c)
    (w029595 X j c (w924615 i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := w231323 X
  have fib : w029595 X j c (w924615 i) = (w351248 (w383353 X (X.f 0) i)).w467236 j OnePoint.infty c := by
    rw [eq, ← w221422 (p := p), w113395 fun s => X.F (w101917 (w924615 i) s), hγ, w291200, w029595]
  rw [fib]
  exact (w628217.w316965 ..).trans ((w240868 ..).trans ((w832662 ..).trans_le h.w305471))
theorem w064146 : w225675 (w590955 (fun i => (w351248 (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i)).w467236 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((w143928.v254319 K p).Q j)⁻¹ • c.z') ≤
    w980156 (fun s => w029595 X j c (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((w143928.v254319 K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (w351248 (w383353 X (δ • c.z) i)).w467236 j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have w224517 : w560912.w880964 (δ • c.z') (δ • c.z) := w586972 ((w661912 _ _).trans c.w224517) δ
  have w990904 (i) : w560912.w746031 (δ • c.z') (δ • c.z) (H i) :=
    (w224517.w584887 _).2 (w478944.v391426 (w478944.symm ((c.w224517.w584887 _).1 (w628217.w112733 _ _ _ _))) δ)
  have w305471 (i) : dist (H i ⊞₂ t • δ • c.z') (w029595 X j c (w924615 i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (w933315 ..).trans (add_le_add (h.w696194 i) ?_)
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left h.w040689 t.2
  have keep := w211827 H w224517 w990904 t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← w980156]
  refine (w441739 _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => w305471 i).trans_eq ?_))
  rw [w630224, mul_add, ← mul_assoc, ht']; ring
theorem w416996 : w980156 (fun s => w029595 X j c (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * w225675 X.w725965 + p * w225675 (X.f 0) := by
  have label (s) : w225675 (w029595 X j c (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      w225675 X.w725965 + p / (p + 1) * w225675 (X.f 0) := by
    have := w933315 (w029595 X j c (w924615 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [w360789, ← w225675, ← w225675, ← w225675, h.w157491, w889675, X.w944535 (w689043 0)] at this
    exact_mod_cast this
  refine (w730866 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [w630224]; field_simp
theorem w284285 : (p ^ 2 + p + 1) * (X.v384309 - p * w225675 (X.f 0) ^ 2) ≤
    w980156 (fun s => w029595 X j c (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * w225675 X.w725965) + p * (2 * η * w225675 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * w225675 X.w725965 + p * w225675 (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((w143928.v254319 K p).Q j)⁻¹
  have count : ∑ i, w225675 (w351248 (w383353 X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', w225675 (w351248 (w573413 X r r')) ^ 2 -
      p * (w225675 (δ • c.z) ^ 2 + ∑ i, ∑ r, w225675 (w564969 X i r) ^ 2) ≤
      w225675 (w590955 (fun i => (w351248 (w383353 X (δ • c.z) i)).w467236 j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := w080701.w284285 j c (w564969 X) OnePoint.infty
  have hη := h.v479103
  have hS := w603083 X.w725965
  have hf := w603083 (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : w225675 X.w725965 ^ 2 - 2 * η * w225675 X.w725965 ≤ w225675 (w351248 (w383353 X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.w675264 i
    rw [← w090020] at h₁
    nlinarith [w603083 (w351248 (w383353 X (δ • c.z) i)), sq_nonneg (w225675 X.w725965 - w225675 (w351248 (w383353 X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : w225675 (δ • c.z) ^ 2 ≤ (w225675 (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (w603083 _) ?_ 2
    unfold w225675
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.w305471]
  have upper := pow_le_pow_left₀ (w603083 _) h.w064146 2
  have bound := mul_le_mul_of_nonneg_left h.w416996 (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [w090020 (w573413 X _ _), w499294, w876446, w630224] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [v384309]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end w514595

end w765227
end w357961.w080701
