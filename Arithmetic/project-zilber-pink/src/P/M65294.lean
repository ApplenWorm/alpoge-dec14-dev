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

private theorem w420380 (s : OnePoint K) : v749107 s ≠ 0 := by
  cases s <;> simp [v749107, Prod.ext_iff]

private theorem w524551 (s : OnePoint K) : w004295 s 0 0 * (v749107 s).1 + w004295 s 0 1 * (v749107 s).2 = 0 := by
  cases s <;> simp [w004295, v749107]

theorem w377899 {v w : OnePoint K} (h : v ≠ w) :
    w004295 v 0 0 * w004295 w 0 1 ≠ w004295 v 0 1 * w004295 w 0 0 := by
  cases v <;> cases w <;> simp_all [w004295, eq_comm]

def w996675 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (R : ℕ) : v999155 M k where
  g v := w004295 (nd v)
  det v := by cases nd v <;> simp [w004295, Matrix.det_fin_two]
  w560302 _ _ h := w377899 (nd.injective.ne h)
  z v := w381057 R (y v)
  R _ := R
  int _ := w179018 _ _

theorem w032860 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (R : ℕ) (v : Fin k) :
    (w996675 nd y R).v957874 v (v749107 (nd v)) = 0 := w524551 (nd v)

theorem w077376 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  obtain ⟨p₁, p₂⟩ := p
  simp only at h h'
  rw [Matrix.det_fin_two] at hg
  have hx : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 = 0 := by
    by_contra hx
    refine hp (Prod.mk_eq_zero.2 ⟨mul_left_cancel₀ hx ?_, mul_left_cancel₀ hx ?_⟩)
    · linear_combination g' 0 1 * h - g 0 1 * h'
    · linear_combination g 0 0 * h' - g' 0 0 * h
  refine ⟨(g' 0 0 * g 1 1 - g' 0 1 * g 1 0) / (g 0 0 * g 1 1 - g 0 1 * g 1 0), funext fun j => ?_⟩
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination g 1 0 * hx
  · linear_combination g 1 1 * hx

theorem w535660 (D : v999155 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) :
    Function.Injective nd := by
  refine fun v w hvw => by_contra fun w713276 => ?_
  obtain ⟨c, hc⟩ := w077376 (D.det v) (w420380 (nd w)) (hvw ▸ hg v) (hg w)
  apply D.w560302 w713276
  simp [congrFun hc 0, congrFun hc 1]
  ring

theorem w150310 (R : ℕ) : w381057 R (0 : M.F) = 0 := (w327685.v665726.mono (Nat.zero_le R)).w381057

theorem w736394 (R : ℕ) {x y : M.F} (h : x ≤ y) : w381057 R x ≤ w381057 R y := fun a => by
  simp only [w381057, w560912.w722726]
  exact w560912.w908556 _ h _

theorem w445771 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) (R : ℕ) (x : M.F) :
    w322504.w842033 φ hφ (w381057 R x) = w381057 R (w322504.w842033 φ hφ x) := by
  rw [w381057, w381057, ← w322504.w612431]
  exact w560912.ext (funext fun a => rfl)

variable [Infinite K]

theorem w568626 (D : v999155 M k) (D' : v999155 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) (hg' : ∀ v, D'.v957874 (e v) (v749107 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.v565840.v892529 (c • p) = D.v565840.v892529 p := by
  simpa using w519466 D D' e (fun _ => 0)
    (fun v => w077376 (D.det v) (w420380 (nd v)) (hg v) (hg' v)) (fun v => by simp [hz v]) h0 p c hc

def w482941 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (R : ℕ) (s : OnePoint K) : w559729 M := (w996675 nd y R).v565840.v892529 (v749107 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → w559729 M) (R R' : ℕ) (s : OnePoint K)

theorem w728175 (D : v999155 M k) (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) (hz : ∀ v, D.z v = w381057 R (y v)) :
    D.v565840.v892529 (v749107 s) = w482941 nd y R s := by
  simpa [w482941] using w568626 (w996675 nd y R) D (.refl _) (w032860 nd y R) hg hz
    (fun w hw => absurd ⟨w, rfl⟩ hw) (v749107 s) one_ne_zero

theorem w911933 {w258507 : Fin k' ↪ OnePoint K} {y' : Fin k' → w559729 M} (e : Fin k ↪ Fin k') (hn : ∀ v, w258507 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : w482941 w258507 y' R s = w482941 nd y R s := by
  simpa [w482941] using w568626 (w996675 nd y R) (w996675 w258507 y' R) e (w032860 nd y R)
    (fun v => hn v ▸ w032860 w258507 y' R (e v)) (fun v => congrArg (w381057 R) (hy v))
    (fun w hw => (congrArg (w381057 R) (h0 w hw)).trans (w150310 R)) (v749107 s) one_ne_zero

theorem w280214 : dist (w482941 nd y R s) (w482941 nd y' R' s) ≤ ∑ v, dist (w381057 R (y v)) (w381057 R' (y' v)) :=
  w477901 (w996675 nd y R) (w996675 nd y' R') rfl (v749107 s) (w420380 s)

theorem w816127 (u : w559729 M) : ∑ v, w530770 (w381057 R (y v)) u ≤ w530770 (w482941 nd y R s) u := w904492.v585129 (w996675 nd y R) (v749107 s) (w420380 s) u

theorem w122465 : (w482941 nd y R s).v463997 = ∑ v, (w381057 R (y v)).v463997 := (w996675 nd y R).w818702 (w420380 s)

theorem w291985 (s' : OnePoint K) (a : ℝ) : val ((w482941 nd y R s).step a) = val ((w482941 nd y R s').step a) := by
  simp only [w482941, v999155.w567093]
  exact (w657597.w453610 _ (w420380 s)).trans (w657597.w453610 _ (w420380 s')).symm

theorem w408949 (h : ∀ v, y v ≤ y' v) : w482941 nd y R s ≤ w482941 nd y' R s := fun a => by
  simp only [w482941, w569116.v892529, w023178.w120855]
  exact w657597.v422210 (w471612 (w996675 nd y R) (w996675 nd y' R) rfl (fun v => w736394 R (h v)) a) _

theorem w050561 (q : Fin k → ℤ) (h : ∀ v, w381057 R' (y' v) = (w381057 R (y v)).v933416 (q v)) :
    w482941 nd y' R' s = (w482941 nd y R s).v933416 (∑ v, q v : ℤ) := by
  simpa [w482941] using w519466 (w996675 nd y R) (w996675 nd y' R') (.refl _) q (fun v => ⟨1, (one_smul K _).symm⟩) h
    (fun w hw => absurd ⟨w, rfl⟩ hw) (v749107 s) 1 one_ne_zero

theorem w719323 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) :
    w482941 nd (fun v => w322504.w842033 φ hφ (y v)) R s = w322504.w842033 φ hφ (w482941 nd y R s) :=
  w052004 φ hφ (w996675 nd y R) (w996675 nd (fun v => w322504.w842033 φ hφ (y v)) R) rfl
    (fun v => (w445771 φ hφ R (y v)).symm) (v749107 s)

theorem w420739 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → w559729 M) :
    w482941 nd y R s = w381057 R (y 0) ⊞₂ w381057 R (y 1) :=
  w304244 (w996675 nd y R) (v749107 s) (w420380 s)

theorem w865879 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → w559729 M) : w482941 nd y R s = w381057 R (y 0) := w781495 (w996675 nd y R) (v749107 s) (w420380 s)

theorem w197120 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → w559729 M) : w482941 nd y R s = 0 := w867930 (w996675 nd y R) (v749107 s) (w420380 s)

omit [Infinite K] in
def move (D : v999155 M k) (γ : GL (Fin 2) K) : v999155 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  w560302 v w h e := D.w560302 h <| by
    have hd := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hd)
    linear_combination e
  z := D.z
  R := D.R
  int := D.int

omit [Infinite K] in
private theorem w199244 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (v749107 s).1 + γ 0 1 * (v749107 s).2,
      γ 1 0 * (v749107 s).1 + γ 1 1 * (v749107 s).2) =
      c • v749107 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h₀ => hd (by simp [h₀, h]), by simp [h, v749107]⟩
    · refine ⟨γ 1 0, h, ?_⟩
      simp [h, v749107, mul_div_cancel₀]
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h₀ => hd ?_, by simp [h, v749107]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h₀
    · refine ⟨γ 1 0 * a + γ 1 1, h, ?_⟩
      simp [h, v749107, mul_div_cancel₀]

theorem w239434 [DecidableEq K] (γ : GL (Fin 2) K) {w258507 : Fin k ↪ OnePoint K} (h : ∀ v, w258507 v = γ • nd v) :
    w482941 w258507 y R (γ • s) = w482941 nd y R s := by
  have hE : ∀ v, (move (w996675 w258507 y R) γ).v957874 v (v749107 (nd v)) = 0 := by
    intro v
    obtain ⟨c, -, hc⟩ := w199244 γ (nd v)
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have w573381 := w524551 (w258507 v)
    simp only [v999155.v957874, move, w996675, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h v] at w573381 ⊢
    linear_combination w004295 (γ • nd v) 0 0 * hc.1 + w004295 (γ • nd v) 0 1 * hc.2 + c * w573381
  obtain ⟨c, hc₀, hc⟩ := w199244 γ s
  have h₁ := w385312 (w996675 w258507 y R) (move (w996675 w258507 y R) γ) (↑γ) γ.det_ne_zero (fun _ => rfl) rfl (v749107 s)
  rw [hc] at h₁
  have h₂ := w568626 (w996675 w258507 y R) (w996675 w258507 y R) (.refl _) (w032860 w258507 y R)
    (w032860 w258507 y R) (fun _ => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) (v749107 (γ • s)) hc₀
  rw [← w728175 nd y R s _ hE (fun _ => rfl), h₁, h₂]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem w149437 (e : ℕ) (a : K) : (w143928.v254319 K p).up e (a : OnePoint K) = (a ^ p ^ e : K) := by
  simp [w143928.up, w143928.v254319, coe_frobeniusEquiv, iterate_frobenius]

omit [Infinite K] in
private theorem w919103 (e : ℕ) (s : OnePoint K) :
    ((v749107 s).1 ^ p ^ e, (v749107 s).2 ^ p ^ e) = v749107 ((w143928.v254319 K p).up e s) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => simp [v749107, w143928.up, hp]
  | coe a => rw [w149437]; simp [v749107]

omit [Infinite K] in
private theorem w461347 (e : ℕ) (s : OnePoint K) (i : Fin 2) :
    w004295 ((w143928.v254319 K p).up e s) 0 i = w004295 s 0 i ^ p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => fin_cases i <;> simp [w004295, w143928.up, zero_pow hq]
  | coe a =>
    rw [w149437]
    fin_cases i
    · simp [w004295]
    · show -a ^ p ^ e = (-a) ^ p ^ e
      rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]

theorem w323234 (e : ℕ) {w258507 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (w143928.v254319 K p).up e (w258507 v))
    (hz : ∀ v, w381057 R' (y' v) = (p : ℝ≥0) ^ e • w381057 R (y v)) :
    w482941 w258507 y' R' s = (p : ℝ≥0) ^ e • w482941 nd y R ((w143928.v254319 K p).up e s) := by
  unfold w482941
  rw [← w919103]
  exact w904492.v254319 p e (w996675 nd y R) (w996675 w258507 y' R') (v749107 s) (w420380 s)
    (fun v i => (congrArg (fun t => w004295 t 0 i) (h v)).trans (w461347 p e (w258507 v) i)) hz

end w357961.w080701.w194274
