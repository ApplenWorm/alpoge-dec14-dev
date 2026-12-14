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
  ext; simp [w781849]
theorem w095231 (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (w165934 q e e').map φ = w165934 (q.map φ) e e' := by
  ext; simp only [Matrix.map_apply, w165934, coeff_mul_X_pow', coeff_map]; split_ifs <;> simp
theorem w314081 (φ : A →+* B) (α β : A) (e : ℕ) : (w271316 α β e).map φ = w271316 (φ α) (φ β) e := by
  ext; simp only [Matrix.map_apply, w271316]; split_ifs <;> simp
theorem w132857 (α β : A) (e : ℕ) : w271316 α β e = w165934 (C α * X + C β) e (e + 1) := by
  ext i j; simp [w271316, w165934, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
theorem w593872 (e : ℕ) : w741098 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := w175413.w593872 e
theorem w582074 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    w741098 (g * γ) e = w741098 γ e * w741098 g e := w175413.w582074 g γ e
theorem w911748 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : w781849 p e * w741098 γ e =
    w781849 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := w175413.w911748 γ p e
end Ring
theorem w879700 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (w741098 g e).det ≠ 0 :=
  w175413.w879700 hg e
theorem w554659 (s : OnePoint K) : (w004295 s).det = 1 := by
  cases s <;> simp [w004295, Matrix.det_fin_two]
theorem w420380 (s : OnePoint K) : v749107 s ≠ 0 := by
  cases s <;> simp [v749107, Prod.ext_iff]
theorem w585828 (s : OnePoint K) : w110438 (w004295 s) = v749107 s ∨ w110438 (w004295 s) = -v749107 s := by
  cases s <;> simp [w110438, w004295, v749107]
theorem w068609 (v s : OnePoint K) :
    w004295 v 0 0 * (v749107 s).1 + w004295 v 0 1 * (v749107 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [w004295, v749107, add_neg_eq_zero, eq_comm]
theorem w828406 {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • v749107 s := by
  by_cases h : p.2 = 0
  · refine ⟨OnePoint.infty, p.1, fun h1 => hp (Prod.ext h1 h),
      Prod.ext (by simp [v749107]) (by simp [v749107, h])⟩
  · exact ⟨(p.1 / p.2 : K), p.2, h, Prod.ext (by simp [v749107, mul_div_cancel₀ _ h]) (by simp [v749107])⟩
theorem w199244 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (v749107 s).1 + γ 0 1 * (v749107 s).2, γ 1 0 * (v749107 s).1 + γ 1 1 * (v749107 s).2) = c • v749107 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h0 => hd (by simp [h, h0]), by simp [h, v749107]⟩
    · exact ⟨γ 1 0, h, by simp [h, v749107, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h0 => hd ?_, by simp [h, v749107]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h0
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [h, v749107, mul_div_cancel₀ _ h]⟩
private theorem w162701 {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (w165934 q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := w175413.w824963 x
  rw [w175413.w414260 q hf] at hx
  have h0 : q * f = 0 := w175413.w139590 (w175413.w437831 hm hf)
    (by simp) (hx.trans (funext fun _ => by simp [w175413.v325187]))
  rw [(mul_eq_zero.1 h0).resolve_left hq]; funext; simp [w175413.v325187]
theorem w011500 {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    v747052.Sub.v663963 (M := M.tov747052) (w165934 q e (e + m)) ⊥ = ⊥ :=
  v747052.Sub.v360476 (w162701 hq hm)
theorem w599708 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    v747052.Sub.v663963 (M := M.tov747052) (w781849 p (e + 1)) ⊥ = v747052.Sub.map (w271316 p.2 (-p.1) e) ⊤ := by
  have hl : C p.2 * X + C (-p.1) ≠ 0 := fun h => hp (Prod.ext (by simpa using congrArg (coeff · 0) h)
    (by simpa using congrArg (coeff · 1) h))
  have h0 : w781849 p (e + 1) * w271316 p.2 (-p.1) e = 0 := by
    ext u j
    have e1 : ∀ i : Fin (e + 1), ((i : ℕ) = j + 1 ↔ i = j.succ) := fun i => by simp [Fin.ext_iff]
    have e2 : ∀ i : Fin (e + 1), ((i : ℕ) = j ↔ i = j.castSucc) := fun i => by simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, w781849, w271316, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, e1, e2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_succ, Fin.val_castSucc, Matrix.zero_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.2
    have a1 : e + 1 - 1 - (j + 1) = k := by omega
    have a2 : e + 1 - 1 - j = k + 1 := by omega
    rw [a1, a2]; ring
  have ht : Function.Surjective (w781849 p (e + 1)).mulVec := by
    intro c
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      exact ⟨Pi.single (Fin.last e) (c () / p.1 ^ e), funext fun ⟨⟩ => by simp [w781849]; field_simp⟩
    · exact ⟨Pi.single 0 (c () / p.2 ^ e), funext fun ⟨⟩ => by simp [w781849]; field_simp⟩
  have hs : ∀ y, (w271316 p.2 (-p.1) e).mulVec y = 0 → y = 0 := fun y hy =>
    w162701 hl natDegree_linear_le y (by rwa [w132857] at hy)
  exact v747052.Sub.w830202 h0 (w175413.w553436 h0 hs ht (by simp))
theorem v175771 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => w194193 (g i.1) (q i.1) _ i.2 j
    v747052.Sub.map (M := M.tov747052) J ⊤ = ⊤ ∧
      v747052.Sub.v663963 (M := M.tov747052) J ⊥ = v747052.Sub.map (w165934 (∏ v, w881701 (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have w513829 : ∀ x, J.mulVec x = 0 ↔ ∀ v, (w194193 (g v) (q v) (e + ∑ w, q w)).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun ⟨v, i⟩ => congrFun (h v) i⟩
  have hex : ∀ x, J.mulVec x = 0 → ∃ y, (w165934 (∏ v, w881701 (g v) 0 ^ q v) e (e + ∑ w, q w)).mulVec y = x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := w175413.w824963 x
    obtain ⟨u, hu, rfl⟩ := w175413.w771319 hg q w560302 hf ((w513829 _).1 hx)
    exact ⟨_, w175413.w414260 _ hu _⟩
  have h0 : J * w165934 (∏ v, w881701 (g v) 0 ^ q v) e (e + ∑ w, q w) = 0 := by
    ext r c
    obtain ⟨u, hu, hc⟩ := w175413.w824963 (Pi.single c (1 : K))
    have := congrFun ((w513829 ((w165934 (∏ v, w881701 (g v) 0 ^ q v) e _).mulVec (Pi.single c 1))).2 fun v => by
      rw [hc, w175413.w414260 _ hu]; exact w175413.w354132 hg q hu v) r
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_single] using this
  exact ⟨v747052.Sub.v012573 (w175413.w366266 hex (by simp)),
    v747052.Sub.w830202 h0 hex⟩

namespace w143928
variable (Λ : w143928 K)
theorem w463702 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.v485831 f s) = s := by
  cases s <;> simp [up, v485831, (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f) _]
theorem w447324 (f : ℕ) (s : OnePoint K) : Λ.v485831 f (Λ.up f s) = s := by
  cases s <;> simp [up, v485831, (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f) _]
@[simp] theorem v833934 (s : OnePoint K) : Λ.v485831 0 s = s := by
  cases s <;> simp [v485831]
@[simp] theorem w523187 (f : ℕ) (s : OnePoint K) : (v122109 K).v485831 f s = s := by
  cases s <;> simp [v485831, v122109]
theorem w887152 (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.v485831 (f + 1) s) = Λ.v485831 f s := by
  have h : ∀ x, Λ.φ (Λ.φ.symm^[f] (Λ.φ.symm x)) = Λ.φ.symm^[f] x := fun x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply]
  cases s <;> simp [up, v485831, h]
theorem w799629 (f e : ℕ) (s : OnePoint K) : Λ.v485831 f (Λ.up e s) = Λ.up e (Λ.v485831 f s) := by
  have hc : Function.Commute Λ.φ.symm Λ.φ := fun x => by simp
  cases s <;> simp [up, v485831, (hc.iterate_iterate f e).eq]
theorem w919103 (s : OnePoint K) : v749107 (Λ.up 1 s) = (Λ.φ (v749107 s).1, Λ.φ (v749107 s).2) := by
  cases s <;> simp [up, v749107]
end w143928
end w904492
end w357961
