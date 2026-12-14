module

public import P.M64399
import P.M49599
import P.M11882
import P.M84951
import P.M68071
import P.M26028
import P.M48627

namespace w357961.w534253.w357961.w075803.w952333
export _root_.w357961.w075803.w952333 (w851739)
end w357961.w534253.w357961.w075803.w952333
namespace w357961.w534253.w357961.w075803
export _root_.w357961.w075803 (w584052)
end w357961.w534253.w357961.w075803
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w763856 w626059 w865830 w862496 w040912 w518792)
export _root_.w357961.w080701 (w720462)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803
open _root_.w357961 _root_.w357961.w075803
open w903466

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ} (hM : M.v296260 = 1)

private theorem w404921 {a b : OnePoint K} (h : a ≠ b) :
    w904492.w004295 a 0 0 * w904492.w004295 b 0 1 ≠ w904492.w004295 a 0 1 * w904492.w004295 b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  all_goals first
    | exact absurd rfl h
    | (simp [w904492.w004295]; done)
    | (intro e; apply h; simp_all [w904492.w004295])

private def w480057 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, w904492.w327685 (z v) (ρ v)) : w904492.v999155 M k where
  g v := w904492.w004295 (N v)
  det v := by rw [w904492.w554659]; exact one_ne_zero
  w560302 _ _ h := w404921 (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem w456485 (D : w904492.v999155 M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • w904492.w004295 (N v) 0) : Function.Injective N := by
  intro v w hvw
  by_contra w713276
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨d, hd⟩ := hg w
  have ev : ∀ j, D.g v 0 j = c * w904492.w004295 (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc j
  have w784294 : ∀ j, D.g w 0 j = d * w904492.w004295 (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul, hvw] using congrFun hd j
  apply D.w560302 w713276
  rw [ev, ev, w784294, w784294]
  ring

theorem w372711 (D : w904492.v999155 M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • w904492.w004295 (N v) 0)
    {s : K × K} (hs : s ≠ 0) : v754111 hM N D.z s = (D.h hM).v892529 s := by
  have ex : ∃ E : w904492.v999155 M k, (∀ v, E.g v = w904492.w004295 (N v)) ∧ E.z = D.z :=
    ⟨w480057 (w456485 D hg) D.int, fun _ => rfl, rfl⟩
  unfold v754111
  rw [dite_cond_eq_true (eq_true ex)]
  obtain ⟨w090448, w332046⟩ := ex.choose_spec
  have key := w904492.w519466 ex.choose D (Function.Embedding.refl _) 0
    (fun v => by obtain ⟨c, hc⟩ := hg v; exact ⟨c, by rw [w090448 v]; exact hc⟩)
    (fun v => by rw [w332046]; simp [w560912.w352774])
    (fun w hw => (hw ⟨w, rfl⟩).elim) s 1 one_ne_zero
  simpa [w560912.w352774] using key.symm

theorem w662444 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, w904492.w327685 (z v) (ρ v)) : ∃ D : w904492.v999155 M k, (∀ v, D.g v = w904492.w004295 (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨w480057 hN hz, fun _ => rfl, rfl, rfl⟩
private theorem w687030 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, w904492.w327685 (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : v754111 hM N z s = (w480057 hN hz).v565840.v892529 s := by
  exact w372711 hM (w480057 hN hz) N (fun _ => ⟨1, (one_smul K _).symm⟩) hs

private theorem w682366 (D : w904492.v999155 M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.v565840.v892529 s = 0 := by
  let D₀ : w904492.v999155 M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := w904492.w519466 D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [w904492.w867930 D₀ s hs, w560912.w352774] using drop
theorem w621401 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, w904492.w327685 (z v) ρ) (hz' : ∀ v, ∃ ρ, w904492.w327685 (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (v754111 hM N z s) (v754111 hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ w903466.w225675 (v754111 hM N z s) ≤ ∑ v, w903466.w225675 (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [w687030 hM hN hz hs, w687030 hM hN hz' hs]
  constructor
  · exact w904492.w477901 (w480057 hN hz) (w480057 hN hz') rfl s hs
  · have key := w904492.w477901 (w480057 hN hz) (w480057 (M := M) hN fun _ => w904492.w327685.v665726) rfl s hs
    rwa [w682366 (M := M) (w480057 hN fun _ => w904492.w327685.v665726) (fun _ => rfl) hs] at key
theorem w344588 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, w904492.w327685 (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    w903466.w225675 (v754111 hM N z s) = w903466.w225675 (v754111 hM N z s') := by
  choose ρ hz using hz
  rw [w687030 hM hN hz hs, w687030 hM hN hz hs', ← sq_eq_sq₀ (w603083 _) (w603083 _),
    w560912.w748461, w560912.w748461, w904492.w569116.w212586 _ hs hs']
theorem w692289 : Function.Injective (w447294 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [w447294]
theorem w154408 (ρ : ℕ) (x : M.F) : w904492.w327685 (v708981 ρ x) ρ := by
  refine .w990939 (fun a => ?_) (w560912.w750666 _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [v708981, w560912.w664324, NNReal.coe_natCast, low, high, w560912.w722726, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem w849461 (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem w572821 {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := by
  exact Finset.sum_image fun _ _ _ _ h => hN h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem w458405 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, w904492.w327685 (z v) ρ) (s : OnePoint K) : v568159 p N z s = v754111 hM N z (w904492.v749107 s) := by
  classical
  choose ρ hz using hz
  have w421220 : w904492.v749107 s ≠ 0 := by induction s using OnePoint.rec <;> simp [w904492.v749107]
  have w263977 : ∀ v, (w480057 hN hz).v957874 v (w904492.v749107 (N v)) = 0 := fun v => by
    show w904492.w004295 (N v) 0 0 * (w904492.v749107 (N v)).1 + w904492.w004295 (N v) 0 1 * (w904492.v749107 (N v)).2 = 0
    generalize N v = t
    induction t using OnePoint.rec <;> simp [w904492.w004295, w904492.v749107]
  have H := w904492.v999155.w882868 (w480057 hN hz) (w904492.w143928.v254319 K p) (Finset.univ.image N)
    (Function.extend N z 0) N (fun v => by simp) w263977 fun v => (hN.extend_apply z 0 v).symm
  have e := (w080701.w518792 p (Finset.univ.image N) (Function.extend N z 0)).v591684 H
  simp only [dist_self, Finset.sum_const_zero] at e
  rw [w687030 hM hN hz w421220, v568159, ← w080701.w865830, dist_le_zero.1 e]
  simp only [w904492.w569116.w209835, w904492.w143928.v833934]

theorem w603710 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (v568159 p N z s) (v568159 p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ w903466.w225675 (v568159 p N z s) ≤ ∑ v, w903466.w225675 (z v) := by
  have dist_le : ∀ z z' : Fin k → M.F,
      dist (v568159 p N z s) (v568159 p N z' s) ≤ ∑ v, dist (z v) (z' v) := fun z z' => by
    classical
    have w994276 := w560912.w670827 (w904492.w775528.ev (Λ := w904492.w143928.v254319 K p) (M := M) s) (w904492.w775528.w415611 s)
      (w904492.w775528.w040380 s)
    have d := w994276.dist_le_mul (w080701.v090231 p (Finset.univ.image N) (Function.extend N z 0))
      (w080701.v090231 p (Finset.univ.image N) (Function.extend N z' 0))
    have H := (w080701.w518792 p (Finset.univ.image N) (Function.extend N z 0)).v591684
      (w080701.w518792 p (Finset.univ.image N) (Function.extend N z' 0))
    rw [w572821 hN] at H
    simp only [hN.extend_apply] at H
    rw [NNReal.coe_one, one_mul] at d
    rw [v568159, v568159, ← w080701.w865830, ← w080701.w865830]
    exact d.trans H
  refine ⟨dist_le z z', ?_⟩
  have zero : v568159 p N (fun _ => (0 : M.F)) s = 0 := by
    have w421220 : w904492.v749107 s ≠ 0 := by induction s using OnePoint.rec <;> simp [w904492.v749107]
    rw [w458405 hM p hN (fun _ => ⟨0, w904492.w327685.v665726⟩) s,
      w687030 hM hN (ρ := fun _ => 0) (fun _ => w904492.w327685.v665726) w421220]
    exact w682366 _ (fun _ => rfl) w421220
  have := dist_le z fun _ => 0
  rwa [zero] at this

theorem w333759 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    w903466.w225675 (v568159 p N z s) = w903466.w225675 (v568159 p N z s') := w080701.w862496 p _ _ s s'
theorem w563810 (x y z : M.F) : let h := v568159 p (w447294 K) ![x, y, z] (0 : K)
    w903466.w225675 h ^ 2 ≤ w903466.w530770 x h + w903466.w530770 (y ⊞₂ z) h := by
  rw [v568159, w849461]
  have inj := w692289 (K := K)
  have main := w584052 p hM (w447294 K 0) (w447294 K 1) (w447294 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (w447294 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  exact main
omit hM in
theorem w579752 (W : w058570 K) (g : w354531) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • v568159 p N z s = v568159 p N (fun v => g • z v) s := by
  classical
  refine (w080701.w761758 p _ _ s (W.act.hom g) (W.w610832 g Unit)).symm.trans (w080701.w771558 p _ _ _ s fun v w573381 => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 w573381
  simp only [hN.extend_apply]; rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : w058570 K) {Γ Δ : Type}
theorem w982186 (l : ℝ≥0) {Z : w131897 → Γ} (h : Loc Z) : w903466.w225675 (w501155 W l Z) ^ 2 = l ^ 2 * w080701.H Z := by
  rw [← w080701.w761826 (W := W) h, ← mul_pow, ← w889675]
  rfl
theorem w945764 (l l' : ℝ≥0) {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w080701.w704569 Z' Z) :
    w903466.w530770 (w501155 W l Z) (w501155 W l' Z') = l * l' * w080701.H Z' := by
  rw [← w080701.w040912 (W := W) h h', ← w335579]
  rfl
theorem w101078 (l : ℝ≥0) {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') : dist (w501155 W l Z) (w501155 W l Z') ≤
    l * (√(w080701.H (w080701.v908891 Z Z') - w080701.H Z') + √(w080701.H (w080701.v908891 Z Z') - w080701.H Z)) :=
  (w903466.v039638 l _ _).trans_le (mul_le_mul_of_nonneg_left (w080701.w626059 h h') l.coe_nonneg)
theorem w848454 (g : w354531) (l : ℝ≥0) {Z : w131897 → Γ} (h : Loc Z) : g • w501155 W l Z = w501155 W l (w205776 g Z) :=
  (W.w527087 g l _).trans (congrArg (l • ·) (w080701.w700113 g h))
private theorem w668853 (l : ℝ≥0) {Z : w131897 → Γ} (h : Loc Z) :
    (w501155 W l Z).v008408 = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(w080701.H Z) * z := by
  have law : (W.F (w142571.F (Setoid.ker Z))).v008408 = _ := w080701.w720462 h
  rw [w501155, w560912.w946504, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (w080701.w763856 Z), w080701.w763856 Z]
theorem w585782 (l : ℝ≥0) {Z : w131897 → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (w501155 W l Z) (v708981 ρ (w501155 W l Z)) ≤ 2 + 2 * (l ^ 2 * w080701.H Z) / ρ := by
  have tail := w952333.w851739 (w668853 W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := w560912.w756577 (θ := 0) one_pos (w501155 W l Z)
  have clip := (w560912.w743507 (ρ : ℝ≥0)).dist_le_mul (w501155 W l Z) ((w501155 W l Z).v189190 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (w080701.w763856 Z), NNReal.coe_natCast] at tail
  rw [show w357961.v296260 (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  refine (dist_triangle _ ((w501155 W l Z).v311397 ρ) _).trans ?_
  unfold v708981; linarith [clip.trans round]

end w357961.w534253.w357961.w075803
