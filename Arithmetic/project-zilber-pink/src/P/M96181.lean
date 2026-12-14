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
  have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x => by rw [hR]; rfl
  have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x => by rw [hR]; rfl
  obtain ⟨w, hw, hwx⟩ := w211147 hg hx
  have w573381 := R.w401306 s _ g₀ h₀ _ _ (w216455 (R.π i) hwx)
  rw [hρ, hπ] at w573381
  refine w854777 (hg' ▸ hg) (R.w400259 hc (fun v a => ?_)
    (fun v a i x hx => ?_) (fun v a i x hx => ?_) t β i hw) w573381
  · exact hR ▸ w510621 S hS (hy v a)
  · exact (hπ i x).symm ▸ w319274 ((hy v a).1 i) (w872898.2 ⟨x, hx, rfl⟩)
  · rw [hρ, hπ, w501155, hz, w366606.w132972]
    convert w372106 S (w543479 (l v)) (n v) (hy v a) i hx using 3
    push_cast
    ring

theorem v005872 (a a' : ℝ) :
    (((2 * G : ℕ) : ℝ≥0) • w610807 (S.ρ g₀) S.tow067741.v204373).step a ⊓ (D.v565840.v892529 (s, 1)).step a' ≤
      (D'.v565840.v892529 (s, 1)).step (a + a') := by
  have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u => by
    rw [map_inv]; exact congrArg (fun f : M.tov747052.w775052 => f.1 u) (Units.inv_mul (S.ρ g₀))
  refine w876561 fun y hy' => ?_
  have h₁ := w319274 inf_le_left hy'
  rw [← w777593, w440119] at h₁
  obtain ⟨u, hu, rfl⟩ := w872898.1 h₁
  have hu' : u ∈ v602622 ((D.v565840.v892529 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have := w319274 ((w467005 D (S.ρ g₀⁻¹).1 fun v a => S.w789875 (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
      (w872898.2 ⟨_, w319274 inf_le_right hy', rfl⟩)
    rw [inv] at this
    simpa only [D.w567093, w904492.v999155.v498322, Int.ceil_intCast] using this
  rw [← w934782 hS u, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : (S.π i).1 u = 0
  · simp [h0]
  refine w319274 ((D'.v565840.v892529 (s, 1)).anti ?_) (w207952 hS hg hg' hy hz hc h₀ hu' i)
  push_cast
  linarith [w071772 hu h0, Int.le_ceil a']

theorem w042374 :
    D'.v565840.v892529 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • w610807 (S.ρ g₀) S.tow067741.v204373 ⊞₂ D.v565840.v892529 (s, 1) := by
  refine (w560912.w044329 (v005872 hS hg hg' hy hz hc h₀) ?_).symm
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  simp [w560912.w115079, w560912.w064075, w736408, ← S.w209998, D.w818702 hp, D'.w818702 hp, hz, w451259]

omit hc h₀ in
theorem w175651 {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = w630136 n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (w484628 : f * y = f' * x) (s : K) :
    D'.v565840.v892529 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.w132972 (w689577 f f' s) ⊞₂ D.v565840.v892529 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := w722993 (w456485 hg) hG h h' hd
  have hcol : w455305 f * g 1 0 = w455305 f' * g 0 0 := by
    rw [e₀, e₁, mul_div_assoc', mul_div_assoc', ← map_mul, ← map_mul, w484628]
  obtain ⟨t, β, g₀, f₀, f₁, h₀⟩ := w188078 hf hcol s
  rw [w042374 hS hg hg' hy hz hc h₀, S.w302361, f₀, f₁]; rfl

end w357961.w080701.w755553
