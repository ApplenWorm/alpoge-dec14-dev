module

public import P.M46990
import P.M49599
import P.M11882
import P.M84951
import P.M68071
import P.M26028
import P.M48627

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ} (hM : M.v296260 = 1)
set_option linter.unusedSectionVars false

private theorem w404921 {a b : OnePoint K} (h : a ≠ b) :
    w904492.w004295 a 0 0 * w904492.w004295 b 0 1 ≠ w904492.w004295 a 0 1 * w904492.w004295 b 0 0 := by
  cases a <;> cases b <;> simp_all [w904492.w004295, eq_comm]
private def w480057 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, w904492.w327685 (z v) (ρ v)) : w904492.v999155 M k where
  g v := w904492.w004295 (N v)
  det v := by rw [w904492.w554659]; exact one_ne_zero
  w560302 _ _ h := w404921 (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem w456485 (D : w904492.v999155 M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • w904492.w004295 (N v) 0) : Function.Injective N := fun v w e => by
  by_contra hvw
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨c', hc'⟩ := hg w
  refine D.w560302 hvw ?_
  simp only [hc, hc', e, Pi.smul_apply, smul_eq_mul]
  ring

set_option linter.unusedVariables false in
theorem w372711 (D : w904492.v999155 M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • w904492.w004295 (N v) 0)
    {s : K × K} (hs : s ≠ 0) : v754111 hM N D.z s = (D.h hM).v892529 s := by
  have ex : ∃ D' : w904492.v999155 M k, (∀ v, D'.g v = w904492.w004295 (N v)) ∧ D'.z = D.z :=
    ⟨w480057 (w456485 D hg) D.int, fun _ => rfl, rfl⟩
  have w118672 := w904492.w519466 ex.choose D (.refl _) 0 (fun v => (ex.choose_spec.1 v).symm ▸ hg v)
    (fun v => by simp [ex.choose_spec.2, w560912.w352774]) (by simp) s 1 one_ne_zero
  rw [v754111, dite_eq_left ex]
  simpa [w560912.w352774] using w118672.symm
theorem w662444 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, w904492.w327685 (z v) (ρ v)) : ∃ D : w904492.v999155 M k, (∀ v, D.g v = w904492.w004295 (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨w480057 hN hz, fun _ => rfl, rfl, rfl⟩
private theorem w687030 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, w904492.w327685 (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : v754111 hM N z s = (w480057 hN hz).v565840.v892529 s :=
  w372711 hM (w480057 hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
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
  refine ⟨w904492.w477901 (w480057 hN hz) (w480057 hN hz') rfl s hs, ?_⟩
  have := w904492.w477901 (w480057 hN hz) (w480057 hN fun _ => w904492.w327685.v665726) rfl s hs
  rwa [w682366 (w480057 hN fun _ => w904492.w327685.v665726) (fun _ => rfl) hs] at this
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
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := Finset.sum_image hN.injOn

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem w458405 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, w904492.w327685 (z v) ρ) (s : OnePoint K) : v568159 p N z s = v754111 hM N z (w904492.v749107 s) := by
  choose ρ hz using hz
  rw [w687030 hM hN hz (w904492.w420380 s)]
  refine w080701.w986345 p _ _ s _ N (by simp) (fun v => ?_) fun v => (hN.extend_apply z 0 v).symm
  change w904492.w004295 (N v) 0 0 * (w904492.v749107 (N v)).1 + w904492.w004295 (N v) 0 1 * (w904492.v749107 (N v)).2 = 0
  cases N v <;> simp [w904492.w004295, w904492.v749107]
theorem w603710 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (v568159 p N z s) (v568159 p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ w903466.w225675 (v568159 p N z s) ≤ ∑ v, w903466.w225675 (z v) :=
  ⟨(w080701.w228926 p _ _ _ s).trans_eq (by simp only [w572821 hN, hN.extend_apply]),
    (w080701.w575052 p _ _ s).trans_eq (by simp only [w572821 hN, hN.extend_apply])⟩
set_option linter.unusedVariables false in
theorem w333759 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    w903466.w225675 (v568159 p N z s) = w903466.w225675 (v568159 p N z s') := w080701.w862496 p _ _ s s'
theorem w563810 (x y z : M.F) : let h := v568159 p (w447294 K) ![x, y, z] (0 : K)
    w903466.w225675 h ^ 2 ≤ w903466.w530770 x h + w903466.w530770 (y ⊞₂ z) h := by
  have inj := w692289 (K := K)
  have main := w584052 p hM (w447294 K 0) (w447294 K 1) (w447294 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (w447294 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [v568159, w849461]
  exact main
omit hM in
theorem w579752 (W : w058570 K) (g : w354531) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • v568159 p N z s = v568159 p N (fun v => g • z v) s := by
  classical
  refine (w080701.w761758 p _ _ s (W.act.hom g) (W.w610832 g Unit)).symm.trans (w080701.w771558 p _ _ _ s fun v w573381 => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 w573381
  rw [hN.extend_apply, hN.extend_apply]
  rfl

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
  exact (dist_triangle _ ((w501155 W l Z).v311397 ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))

end w357961.w075803
