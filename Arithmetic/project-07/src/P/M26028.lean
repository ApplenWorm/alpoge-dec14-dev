module

public import P.M07097
import P.M18764
import P.M53909
import P.M77897
import P.M65838

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}

theorem w308155 {k' : ℕ} (D : v999155 M k) (D' : v999155 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).v933416 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.v565840.step (a + (∑ v, q v : ℤ)) = D.v565840.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have w221876 : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, w327685 (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have w318804 : ∀ w, w327685 (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).v933416 (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, w221876 w hw]
      exact w327685.v665726
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' w221876 fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← w942256.w786522 D R int, ← w942256.w786522 D' R' w318804]
  exact w942256.w370180 (w942256.w550002 (D := w942256.w669143 D R int) (D' := w942256.w669143 D' R' w318804) hg hz h0 hR w221876) sum a
theorem w519466 {k' : ℕ} (D : v999155 M k) (D' : v999155 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).v933416 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.v565840.v892529 (c • p) = (D.v565840.v892529 p).v933416 (∑ v, q v : ℤ) := by
  refine w560912.ext (funext fun a => ?_)
  change (D'.v565840.step a).v892529 (c • p) = (D.v565840.step (a - (∑ v, q v : ℤ))).v892529 p
  rw [w657597.w407761 _ p hc, ← w904492.w308155 D D' e q hg hz h0, sub_add_cancel]
theorem w471612 (D D' : v999155 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.v565840.step a ≤ D'.v565840.step a := fun e => by
  simpa only [v747052.Sub.w830938] using
    w942256.w564458 (f := 1) hg.symm (fun v b => (v747052.Sub.w830938 _).trans_le (hz v b)) a e
theorem w872631 (D D' : v999155 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.v565840.step a = (D.v565840.step a).w091073 γ := by
  have int : ∀ v, w327685 (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← w942256.w786522 D' D.R int]
  exact w942256.w387875 (D' := w942256.w669143 D' D.R int) γ hg hz rfl _
theorem w385312 (D D' : v999155 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.v565840.v892529 p = D.v565840.v892529 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  w560912.ext (funext fun a => (congrArg (w657597.v892529 · p)
    (w872631 D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (w657597.w154097 _ _ p))
theorem w465458 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (D : v999155 M k) (D' : v999155 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = w322504.w842033 φ hφ (D.z v)) (a : ℝ) :
    D'.v565840.step a = (D.v565840.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := w942256.w532006 D D'
  rw [← w942256.w786522 D R h, ← w942256.w786522 D' R h']
  exact w657597.ext (funext (w942256.w877383 (fun ι _ => w524309 φ hφ ι) (D := w942256.w669143 D R h) (D' := w942256.w669143 D' R h') hg
    (fun v b => congrArg (w560912.step · b) (hz v)) rfl _))
theorem w052004 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (D : v999155 M k) (D' : v999155 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = w322504.w842033 φ hφ (D.z v)) (p : K × K) :
    D'.v565840.v892529 p = w322504.w842033 φ hφ (D.v565840.v892529 p) :=
  w560912.ext (funext fun a => (congrArg (w657597.v892529 · p) (w465458 φ hφ D D' hg hz a)).trans (w657597.w884748 _ φ hφ p))
theorem w761647 {N : w322504.{0} K} (d : w322504.w976979 M N) (D : v999155 M k) (D' : v999155 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.w392085 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    w225675 (D.v565840.v892529 p) ≤ w225675 (D'.v565840.v892529 p') := by
  obtain ⟨R, h, h'⟩ := w942256.w532006 D D'
  rw [← w942256.w618172 D R h, ← w942256.w618172 D' R h']
  set D₁ := w942256.w669143 D R h
  set D₁' := w942256.w669143 D' R h'
  have range : D₁'.w492462 = D₁.w492462 := rfl
  have w453110 : ∑ v, (D₁'.z v).v463997 = ∑ v, (D₁.z v).v463997 :=
    Finset.sum_congr rfl fun v _ => (congrArg w560912.v463997 (hz v)).trans (d.w011751 _)
  have w741925 := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.w492462)) =>
    (d.w554937 _ _).ge.trans (w322504.w168669 (w979658 d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.w584842 hp, ← range, D₁'.w584842 hp', w453110, d.v296260] at w741925
  exact (sq_le_sq₀ (w603083 _) (w603083 _)).1 (by linarith)
theorem w467005 (D : v999155 M k) (f : M.tov747052.w775052) (hf : ∀ v a, ((D.z v).step a).v945542 f ≤ (D.z v).step a) :
    (∀ e, (D.w915440 e).v945542 f ≤ D.w915440 e) ∧ (∀ e e', (D.w977455 e e').v945542 f ≤ D.w977455 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.v565840.v892529 p).step a).v945542 f ≤ (D.v565840.v892529 p).step a :=
  ⟨w942256.w582610 rfl rfl hf, w942256.w852769 rfl rfl hf, fun p _ a => w942256.w909469 (w942256.w564458 rfl hf a) p⟩
theorem w107194 (n n' : M.F) (hn : w560912.w880964 n n') (D : v999155 M k) (hk : ∀ v, w560912.w746031 n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : w560912.w746031 n n' (D.v565840.v892529 p) := fun a => by
  have word : v747052.v968609 {U | w560912.w911999 n n' U} Unit ((D.v565840.v892529 p).step a) := by
    rw [D.w567093, D.w515711 _ hp]
    exact (D.w686196 (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [w322504.w530824] using w322504.w029264 hn (fun _ hU => hU) word
theorem w095113 (c : v174840 M) (D D' : v999155 M k) (hg : D'.g = D.g)
    (hk : ∀ v, w560912.w746031 c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.v565840.v892529 p = D.v565840.v892529 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, w775305, total, w373349, steps, -, w990904⟩ := c.v420153
  refine (w560912.w044329 (w942256.w524022 w775305 total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let w806956 : v999155 M k :=
      { D with z := fun v => (D.z v).v933416 (a v * m : ℤ), R := _, int := fun v => (D.int v).v933416 _ }
    have shift := w308155 D w806956 (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.v565840.step b).v892529 p).v945542 (π m) ≤ _
    rw [← shift]
    refine w942256.w909469 (w942256.w564458 (D := w806956) hg (fun v b' => ?_) _) p
    rw [hz]
    exact w942256.w840072 w373349 (fun b'' => (w990904 _).1 (hk v b'')) (a v) m b'
  · simp only [D.w818702 hp, D'.w818702 hp, hz, w560912.w115079, w560912.w064075, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end w904492
end w357961
