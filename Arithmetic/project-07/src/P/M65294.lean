module

public import P.M67832
public import P.M26886

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w194274
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {k k' : ℕ}

theorem w377899 {v w : OnePoint K} (h : v ≠ w) :
    w004295 v 0 0 * w004295 w 0 1 ≠ w004295 v 0 1 * w004295 w 0 0 := by
  cases v <;> cases w <;> simp_all [w004295, eq_comm]

def w996675 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (R : ℕ) : v999155 M k where
  g v := w004295 (nd v)
  det v := by rw [w554659]; exact one_ne_zero
  w560302 _ _ h := w377899 (nd.injective.ne h)
  z v := w381057 R (y v)
  R _ := R
  int _ := w179018 R _

theorem w032860 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (R : ℕ) (v : Fin k) :
    (w996675 nd y R).v957874 v (v749107 (nd v)) = 0 := (w068609 _ _).2 rfl

theorem w077376 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem w535660 (D : v999155 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra w713276
  obtain ⟨c, hc⟩ := w077376 (g' := D.g w) (D.det v) (w420380 (nd v)) (hg v) (e ▸ hg w)
  refine D.w560302 w713276 ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem w150310 (R : ℕ) : w381057 R (0 : M.F) = 0 := (w327685.v665726.mono R.zero_le).w381057

theorem w736394 (R : ℕ) {x y : M.F} (h : x ≤ y) : w381057 R x ≤ w381057 R y :=
  fun _ => w560912.w908556 _ h _

theorem w445771 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) (R : ℕ) (x : M.F) :
    w322504.w842033 φ hφ (w381057 R x) = w381057 R (w322504.w842033 φ hφ x) := by
  rw [w381057, w381057, ← w322504.w612431]
  rfl

variable [Infinite K]

theorem w568626 (D : v999155 M k) (D' : v999155 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) (hg' : ∀ v, D'.v957874 (e v) (v749107 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.v565840.v892529 (c • p) = D.v565840.v892529 p := by
  simpa using w519466 D D' e 0 (fun v => w077376 (D.det v) (w420380 _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def w482941 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (R : ℕ) (s : OnePoint K) : w559729 M := (w996675 nd y R).v565840.v892529 (v749107 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → w559729 M) (R R' : ℕ) (s : OnePoint K)

theorem w728175 (D : v999155 M k) (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) (hz : ∀ v, D.z v = w381057 R (y v)) :
    D.v565840.v892529 (v749107 s) = w482941 nd y R s := by
  simpa [w482941] using w568626 (w996675 nd y R) D (.refl _) (w032860 nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (v749107 s) one_ne_zero

theorem w911933 {w258507 : Fin k' ↪ OnePoint K} {y' : Fin k' → w559729 M} (e : Fin k ↪ Fin k') (hn : ∀ v, w258507 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : w482941 w258507 y' R s = w482941 nd y R s := by
  simpa [w482941] using w568626 (w996675 nd y R) (w996675 w258507 y' R) e (w032860 nd y R)
    (fun v => hn v ▸ w032860 w258507 y' R (e v))
    (fun v => congrArg (w381057 R) (hy v)) (fun w hw => (congrArg (w381057 R) (h0 w hw)).trans (w150310 R))
    (v749107 s) one_ne_zero

theorem w280214 : dist (w482941 nd y R s) (w482941 nd y' R' s) ≤ ∑ v, dist (w381057 R (y v)) (w381057 R' (y' v)) :=
  w477901 (w996675 nd y R) (w996675 nd y' R') rfl _ (w420380 s)

theorem w816127 (u : w559729 M) : ∑ v, w530770 (w381057 R (y v)) u ≤ w530770 (w482941 nd y R s) u :=
  v585129 (w996675 nd y R) _ (w420380 s) u

theorem w122465 : (w482941 nd y R s).v463997 = ∑ v, (w381057 R (y v)).v463997 := (w996675 nd y R).w818702 (w420380 s)

theorem w291985 (s' : OnePoint K) (a : ℝ) : val ((w482941 nd y R s).step a) = val ((w482941 nd y R s').step a) :=
  (w657597.w453610 _ (w420380 s)).trans (w657597.w453610 _ (w420380 s')).symm

theorem w408949 (h : ∀ v, y v ≤ y' v) : w482941 nd y R s ≤ w482941 nd y' R s := fun a =>
  w657597.v422210 (w471612 (w996675 nd y R) (w996675 nd y' R) rfl (fun v => w736394 R (h v)) a) _

theorem w050561 (q : Fin k → ℤ) (h : ∀ v, w381057 R' (y' v) = (w381057 R (y v)).v933416 (q v)) :
    w482941 nd y' R' s = (w482941 nd y R s).v933416 (∑ v, q v : ℤ) := by
  simpa [w482941] using w519466 (w996675 nd y R) (w996675 nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (v749107 s) 1 one_ne_zero

theorem w719323 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) :
    w482941 nd (fun v => w322504.w842033 φ hφ (y v)) R s = w322504.w842033 φ hφ (w482941 nd y R s) :=
  w052004 φ hφ (w996675 nd y R) (w996675 nd _ R) rfl (fun v => (w445771 φ hφ R (y v)).symm) _

theorem w420739 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → w559729 M) :
    w482941 nd y R s = w381057 R (y 0) ⊞₂ w381057 R (y 1) := w304244 (w996675 nd y R) _ (w420380 s)

theorem w865879 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → w559729 M) : w482941 nd y R s = w381057 R (y 0) :=
  w781495 (w996675 nd y R) _ (w420380 s)

theorem w197120 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → w559729 M) : w482941 nd y R s = 0 :=
  w867930 (w996675 nd y R) _ (w420380 s)

omit [Infinite K] in
def move (D : v999155 M k) (γ : GL (Fin 2) K) : v999155 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  w560302 v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.w560302 h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem w239434 [DecidableEq K] (γ : GL (Fin 2) K) {w258507 : Fin k ↪ OnePoint K} (h : ∀ v, w258507 v = γ • nd v) :
    w482941 w258507 y R (γ • s) = w482941 nd y R s := by
  rw [← w728175 nd y R s (move (w996675 w258507 y R) γ) (fun v => ?_) fun _ => rfl,
    w385312 (w996675 w258507 y R) (move (w996675 w258507 y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := w199244 γ s
    rw [e]
    exact (w568626 _ _ (.refl _) (w032860 w258507 y R) (w032860 w258507 y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := w199244 γ (nd v)
    have h₀ := w032860 w258507 y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [v999155.v957874, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (w996675 w258507 y R).g v 0 0 * h₁ + (w996675 w258507 y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem w149437 (e : ℕ) (a : K) : (w143928.v254319 K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem w323234 (e : ℕ) {w258507 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (w143928.v254319 K p).up e (w258507 v))
    (hz : ∀ v, w381057 R' (y' v) = (p : ℝ≥0) ^ e • w381057 R (y v)) :
    w482941 w258507 y' R' s = (p : ℝ≥0) ^ e • w482941 nd y R ((w143928.v254319 K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have w167635 : v749107 ((w143928.v254319 K p).up e s) = ((v749107 s).1 ^ p ^ e, (v749107 s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [v749107, w143928.up, ne]
    | coe a => simp [w149437, v749107]
  rw [w482941, w482941, w167635]
  refine v254319 p e (w996675 nd y R) (w996675 w258507 y' R') _ (w420380 s) (fun v a => ?_) hz
  simp only [w996675, h]
  cases w258507 v with
  | infty => fin_cases a <;> simp [w004295, w143928.up, ne]
  | coe b => fin_cases a <;> simp [w149437, w004295, ← iterateFrobenius_def]

end w357961.w080701.w194274
