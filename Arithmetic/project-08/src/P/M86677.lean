module

public import P.M75980
import P.M76010
import P.M41742

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem w902598 (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (w741098 g e).map φ = w741098 (g.map φ) e := w175413.w902598 φ g e
theorem w805920 (φ : A →+* B) (p : A × A) (e : ℕ) : (w781849 p e).map φ = w781849 (φ p.1, φ p.2) e := by
  ext u i
  simp [w781849]
theorem w095231 (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (w165934 q e e').map φ = w165934 (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, w165934, w165934, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem w314081 (φ : A →+* B) (α β : A) (e : ℕ) : (w271316 α β e).map φ = w271316 (φ α) (φ β) e := by
  ext i j
  simp [w271316, apply_ite φ]
theorem w132857 (α β : A) (e : ℕ) : w271316 α β e = w165934 (C α * X + C β) e (e + 1) := by
  ext i j
  rw [w165934, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, w271316]
theorem w593872 (e : ℕ) : w741098 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := w175413.w593872 e
theorem w582074 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    w741098 (g * γ) e = w741098 γ e * w741098 g e := w175413.w582074 g γ e
theorem w911748 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : w781849 p e * w741098 γ e =
    w781849 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := w175413.w911748 γ p e
end Ring
theorem w879700 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (w741098 g e).det ≠ 0 :=
  w175413.w879700 hg e
theorem w554659 (s : OnePoint K) : (w004295 s).det = 1 := by
  cases s <;> simp [w004295]
theorem w420380 (s : OnePoint K) : v749107 s ≠ 0 := by
  cases s <;> simp [v749107]
theorem w585828 (s : OnePoint K) : w110438 (w004295 s) = v749107 s ∨ w110438 (w004295 s) = -v749107 s := by
  cases s <;> simp [w004295, w110438, v749107]
theorem w068609 (v s : OnePoint K) :
    w004295 v 0 0 * (v749107 s).1 + w004295 v 0 1 * (v749107 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [w004295, v749107, add_neg_eq_zero, eq_comm]
theorem w828406 {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • v749107 s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [v749107]⟩
  · exact ⟨(a / b : K), b, hb, by simp [v749107, mul_div_cancel₀ a hb]⟩
theorem w199244 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (v749107 s).1 + γ 0 1 * (v749107 s).2, γ 1 0 * (v749107 s).1 + γ 1 1 * (v749107 s).2) = c • v749107 (γ • s) := by
  have w557112 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => w557112 (by simp [h, h']), by simp [v749107, h]⟩
    · exact ⟨γ 1 0, h, by simp [v749107, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => w557112 ?_, by simp [v749107, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [v749107, mul_div_cancel₀ _ h]⟩
private theorem w162701 {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (w165934 q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := w175413.w824963 x
  rw [w175413.w414260 q hf] at hx
  rw [(mul_eq_zero.1 (w175413.w139590 (f' := 0) (w175413.w437831 hm hf) (by simp) hx)).resolve_left hq]
  rfl
theorem w011500 {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    v747052.Sub.v663963 (M := M.tov747052) (w165934 q e (e + m)) ⊥ = ⊥ :=
  v747052.Sub.v360476 (w162701 hq hm)
theorem w599708 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    v747052.Sub.v663963 (M := M.tov747052) (w781849 p (e + 1)) ⊥ = v747052.Sub.map (w271316 p.2 (-p.1) e) ⊤ := by
  have h₀ : w781849 p (e + 1) * w271316 p.2 (-p.1) e = 0 := by
    ext u j
    have h := w175413.v939105 p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, w175413.w772498 p 1, w175413.w772498 p e] at h
    rw [w132857]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine v747052.Sub.w830202 h₀ (w175413.w553436 h₀ ?_ ?_ (by simp))
  · rw [w132857]
    refine w162701 (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, w781849 p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [w781849] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [w781849, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / w781849 p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem v175771 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => w194193 (g i.1) (q i.1) _ i.2 j
    v747052.Sub.map (M := M.tov747052) J ⊤ = ⊤ ∧
      v747052.Sub.v663963 (M := M.tov747052) J ⊥ = v747052.Sub.map (w165934 (∏ v, w881701 (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have w513829 : ∀ x, J.mulVec x = 0 ↔ ∀ v, (w194193 (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have w441061 : ∀ x, J.mulVec x = 0 → ∃ y, (w165934 (∏ v, w881701 (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := w175413.w824963 x
    obtain ⟨u, hu, rfl⟩ := w175413.w771319 hg q w560302 hf ((w513829 _).1 hx)
    exact ⟨_, w175413.w414260 _ hu _⟩
  refine ⟨v747052.Sub.v012573 (w175413.w366266 w441061 (by simp)),
    v747052.Sub.w830202 ?_ w441061⟩
  ext i j
  exact congrFun ((w513829 _).2 (w175413.w354132 hg q (w175413.w600344 j))) i

namespace w143928
variable (Λ : w143928 K)
theorem w463702 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.v485831 f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem w447324 (f : ℕ) (s : OnePoint K) : Λ.v485831 f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem v833934 (s : OnePoint K) : Λ.v485831 0 s = s := by
  cases s <;> rfl
@[simp] theorem w523187 (f : ℕ) (s : OnePoint K) : (v122109 K).v485831 f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem w887152 (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.v485831 (f + 1) s) = Λ.v485831 f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem w799629 (f e : ℕ) (s : OnePoint K) : Λ.v485831 f (Λ.up e s) = Λ.up e (Λ.v485831 f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem w919103 (s : OnePoint K) : v749107 (Λ.up 1 s) = (Λ.φ (v749107 s).1, Λ.φ (v749107 s).2) := by
  cases s <;> simp [v749107, up]
end w143928
end w904492
end w357961
