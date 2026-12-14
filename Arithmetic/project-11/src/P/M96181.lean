module

public import P.M83111
public import P.M76080
public import P.M19157
import P.M77897
import P.M65838

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace w357961.w080701.w755553
open w904492 w903466
variable {K : Type} [Field K] [IsAlgClosed K] {M : w322504.{0} K} {m k : ℕ} {S : w366606 M} (hS : S.tow067741.w083006 m)
  {D D' : v999155 M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = w004295 (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.v240138 ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.w132972 (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : w891620 b (fun v => w543479 (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, w419391 (s : OnePoint K) ((g * (w812066 t * w427728 β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (w812066 t * w427728 β)) i j))
include hS hg hg' hy hz hc h₀

theorem w207952 {c : ℤ} {x : M.W} (hx : x ∈ v602622 ((D.v565840.v892529 (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ v602622 ((D'.v565840.v892529 (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := v153612 S hS
  obtain ⟨w, hw, w573381⟩ := w211147 hg hx
  have hv' := R.w401306 s _ g₀ h₀ _ _ (w216455 (R.π i) w573381)
  have hw' := R.w400259 (z' := w501155 D') hc (fun v a => hR ▸ w510621 S hS (hy v a))
    (fun v a j => hR ▸ w307129.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := w854777 (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, w501155, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact w372106 S (w543479 (l v)) (n v) (hy v a) j hu

theorem v005872 (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • w610807 (S.ρ g₀) S.tow067741.v204373).step a ⊓ (D.v565840.v892529 (s, 1)).step a' ≤
    (D'.v565840.v892529 (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine w876561 fun x ⟨hx, hx'⟩ => ?_
  rw [← w777593, w440119] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := w872898.1 hx
  have back : x₀ ∈ v602622 ((D.v565840.v892529 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := w307129.1 ((w467005 D (S.ρ g₀⁻¹).1 fun v a => S.w789875 (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.w093978 hp).1]
  rw [← w934782 hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine w319274 ((D'.v565840.v892529 (s, 1)).anti ?_) (w207952 hS hg hg' hy hz hc h₀ back i)
    have := w071772 hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem w042374 : D'.v565840.v892529 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • w610807 (S.ρ g₀) S.tow067741.v204373 ⊞₂ D.v565840.v892529 (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (w560912.w044329 (v005872 hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.w818702 hp, D.w818702 hp, hz, w560912.w115079, w560912.w064075, S.w302361, w451259, mul_zero, zero_add]

omit hc h₀ in
theorem w175651 {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = w630136 n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (w484628 : f * y = f' * x) (s : K) :
    D'.v565840.v892529 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.w132972 (w689577 f f' s) ⊞₂ D.v565840.v892529 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := w722993 (w456485 hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := w188078 (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, w484628]) s
  rw [w042374 hS hg hg' hy hz hc h₀, S.w302361, v₀, v₁]
  rfl

end w357961.w080701.w755553
