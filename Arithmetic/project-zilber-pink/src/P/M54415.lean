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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
namespace w765227
variable (X : v287062 a)
def w564969 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (w166090 w383107 (w924615 i) + r • e p 0)
def w383353 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F :=
  t.elim y (w564969 X i)
def w573413 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (w564969 X OnePoint.infty r') fun s => w564969 X s (r + s * r')
section w199009
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem w876446 (i r) : w225675 (w564969 X i r) = w225675 (X.f 0) := by
  refine X.w211348 fun h0 => ?_
  obtain rfl : r = 0 := by simpa [w176859] using congrArg (w864331 p 0) h0
  rw [zero_smul, add_zero, ← map_zero (w166090 (p := p) w383107)] at h0
  exact w888454 i (w581928 w383107 h0)
theorem w231323 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, w383353 X (X.f 0) i = fun t => X.F (w101917 (w924615 i) (γ • t)) := by
  obtain ⟨γ, hinf, h0, hs⟩ := w686975 (p := p)
  refine ⟨γ, hinf, fun i => funext fun t => ?_⟩
  induction t using OnePoint.rec with
  | infty => simp [w383353, hinf, w101917]
  | coe s =>
    by_cases hs0 : s = 0
    · subst hs0; simp [w383353, w564969, h0, w101917]
    · rw [hs s hs0]
      simp only [w383353, w564969, OnePoint.elim_some, w101917]
      conv_rhs => rw [← X.w306921 s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
theorem w906550 (r r' : ZMod p) :
    w573413 X r r' = fun t => X.F (w482381 (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [w573413, w564969, w482381, w924615]
  | coe s =>
    simp only [w573413, w564969, w482381, w924615, OnePoint.elim_some, map_add, map_smul, w331788,
      w758855]
    congr 1
    module
theorem w832662 (y y' : M.F) (i) :
    ∑ t, dist (w383353 X y i t) (w383353 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht => ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => exact absurd rfl ht
    | coe s => simp [w383353]
end w199009
private theorem w611779 (g : w921064 p) : w980156 (fun s => a.w392085 g (X.F (w924615 s))) = w225675 X.w725965 :=
  w343754 (fun s => X.F (w924615 s)) (a.hom g) (a.w553964 g Unit)
theorem w551695 (g : w921064 p) :
    w980156 (fun s => X.F (w482381 (g.1 (e p 0)) (g.1 (e p 1)) s)) = w225675 X.w725965 := by
  rw [← w611779 X g]
  congr 1 with s
  rw [X.w062493 g _ (w888454 s), w643922, w482129]
theorem w499294 (r r' : ZMod p) : w980156 (w573413 X r r') = w225675 X.w725965 := by
  obtain ⟨g, hg0, hg1⟩ := w262197 (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0)
    (i := 1) (k := 2) (by simp) (by simp) (by simp) (by simp)
  rw [w906550, ← hg0, ← hg1]
  exact w551695 X g
private theorem w489371 (i : OnePoint (ZMod p)) :
    w980156 (fun s => X.F (w101917 (w924615 i) s)) = w225675 X.w725965 := by
  obtain ⟨g, hg⟩ := w615419 (p := p) i
  rw [← w611779 X (w121142 p w383107 g)]
  congr 1 with s
  rw [X.w062493 _ _ (w888454 s), ← hg, ← w565047, w027984]
private theorem w312496 (j : ℕ) (c : v174840 M) :
    ∑ i, w980156 (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i) ^ 2 + ∑ r, ∑ r', w980156 (w573413 X r r') ^ 2 -
        p * (w225675 (((w143928.v254319 K p).Q j)⁻¹ • c.z) ^ 2 + ∑ i, ∑ r, w225675 (w564969 X i r) ^ 2) ≤
      w225675 (w590955 (fun i => (w351248 (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i)).w467236 j
        OnePoint.infty c) OnePoint.infty ⊞₂ (p : ℝ≥0) • ((w143928.v254319 K p).Q j)⁻¹ • c.z') ^ 2 := by
  simp only [← w090020, w904430]
  exact _root_.w357961.w080701.w284285 j c (w564969 X) OnePoint.infty
omit [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w617141 : (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p := by
  push_cast
  field_simp
namespace w514595
variable {X} {j : ℕ} {c : v174840 M} {η : ℝ} (h : w514595 X j c η)
include h
theorem w157491 (i) : w225675 (w029595 X j c (w924615 i)) = w225675 X.w725965 := by
  rw [w029595, w597825, w489371]
theorem w675264 (i) : w225675 X.w725965 - η ≤ w980156 (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, hγ⟩ := w231323 X
  have h1 := w441739 (w383353 X (X.f 0) i) (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i)
  rw [w832662, dist_comm, hγ i, w639365 (fun t => X.F (w101917 (w924615 i) t)) γ,
    w489371] at h1
  linarith [h.w305471]
theorem w696194 (i) :
    dist ((w351248 (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i)).w467236 j OnePoint.infty c)
      (w029595 X j c (w924615 i)) ≤ η := by
  obtain ⟨γ, hinf, hγ⟩ := w231323 X
  have e := w113395 (K := K) (fun t => X.F (w101917 (w924615 i) t)) j c γ OnePoint.infty
  rw [w221422, hinf, w291200, ← hγ i] at e
  rw [w029595, ← e]
  refine (w628217.w316965 _ _ j _ c).trans ((w240868 _ _).trans ?_)
  exact (w832662 X _ _ i).trans_le h.w305471
theorem w064146 :
    w225675 (w590955 (fun i => (w351248 (w383353 X (((w143928.v254319 K p).Q j)⁻¹ • c.z) i)).w467236 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((w143928.v254319 K p).Q j)⁻¹ • c.z') ≤
    w980156 (fun s => w029595 X j c (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set q := ((w143928.v254319 K p).Q j)⁻¹
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  set G := fun i => (w351248 (w383353 X (q • c.z) i)).w467236 j OnePoint.infty c
  have w592256 : (t : ℝ) * (p + 1) = p := w617141
  have hk := w211827 G (c.w224517.symm.smul q)
    (fun s => w560912.w880964.w305559 c.w224517.symm (w628217.w112733 _ j _ c).symm q) t OnePoint.infty
  rw [show ((p : ℝ≥0) + 1) * t = p from mul_div_cancel₀ _ (by positivity)] at hk
  rw [← hk]
  have hd : ∀ s, dist (G s ⊞₂ t • (q • c.z')) (w029595 X j c (w924615 s) ⊞₂ t • X.h 0) ≤
      η + t * η := fun s => by
    refine (w903466.w933315 _ _ _ _).trans (add_le_add (w696194 h s) ?_)
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left h.w040689 t.2
  have hsum := Finset.sum_le_sum (s := .univ) fun s _ => hd s
  rw [w630224] at hsum
  have hle := w441739 (fun s => G s ⊞₂ t • (q • c.z'))
    fun s => w029595 X j c (w924615 s) ⊞₂ t • X.h 0
  change w980156 _ ≤ _
  nlinarith [h.v479103]
theorem w416996 : w980156 (fun s => w029595 X j c (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * w225675 X.w725965 + p * w225675 (X.f 0) := by
  have hs := Finset.sum_le_sum (s := .univ) fun s _ => by
    have hb := w903466.w933315 (w029595 X j c (w924615 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [w903466.w360789] at hb
    change w225675 _ ≤ w225675 _ + w225675 _ at hb
    rwa [w157491 h, w903466.w889675, X.w944535 (w689043 0)] at hb
  rw [w630224] at hs
  refine (w730866 _).trans (hs.trans (le_of_eq ?_))
  linear_combination (w225675 (X.f 0)) * w617141 (p := p)
theorem w284285 : (p ^ 2 + p + 1) * (X.v384309 - p * w225675 (X.f 0) ^ 2) ≤
    w980156 (fun s => w029595 X j c (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * w225675 X.w725965) + p * (2 * η * w225675 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * w225675 X.w725965 + p * w225675 (X.f 0)) +
        ((2 * p + 1) * η) ^ 2) := by
  set z₀ := ((w143928.v254319 K p).Q j)⁻¹ • c.z
  have w725415 := w312496 X j c
  have hs := Finset.sum_le_sum (s := .univ) fun i _ => (by
    nlinarith [sq_nonneg (w980156 (w383353 X z₀ i) - w225675 X.w725965),
      mul_nonneg (w903466.w603083 X.w725965) (sub_nonneg.2 (w675264 h i))] :
    w225675 X.w725965 ^ 2 - 2 * η * w225675 X.w725965 ≤ w980156 (w383353 X z₀ i) ^ 2)
  have hz : w225675 z₀ ≤ w225675 (X.f 0) + η := by unfold w225675; linarith [dist_triangle z₀ (X.f 0) 0, h.w305471]
  simp only [w499294, w876446, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    w612760] at w725415 hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w903466.w603083 _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (w903466.w603083 _) (w064146 h) 2
  have hE := mul_le_mul_of_nonneg_left (w416996 h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.v479103)
  change _ * (w225675 X.w725965 ^ 2 - _) ≤ _
  push_cast at w725415 hs
  nlinarith
end w514595
end w765227
end w357961.w080701
