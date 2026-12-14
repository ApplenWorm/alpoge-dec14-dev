module

public import P.M95702
public import P.M23016
import P.M25508

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev w250134 (M : w322504.{0} K) := w628217 (w143928.v254319 K p) M
def v090231 (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) : w250134 p M :=
  haveI : Nonempty (w250134 p M) := ⟨0⟩
  limUnder atTop fun f => ((w143928.v254319 K p).Q f)⁻¹ • (w215214 (w143928.v254319 K p) N z f).v565840.w034975 (w143928.v254319 K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → w559729 M)
omit [Infinite K] in
private theorem w293448 (v : OnePoint K) : Tendsto (w359520.w501155 (w143928.v254319 K p) · (z v)) atTop (𝓝 (z v)) :=
  w359520.w293448 _ (Fact.out : p.Prime).one_lt _
theorem w272751 : Tendsto (fun f => ((w143928.v254319 K p).Q f)⁻¹ •
    (w215214 (w143928.v254319 K p) N z f).v565840.w034975 (w143928.v254319 K p) f) atTop (𝓝 (v090231 p N z)) :=
  haveI := w560912.v452909 (L := w775528 (w143928.v254319 K p) M)
  haveI : Nonempty (w250134 p M) := ⟨0⟩
  (w904492.w359520.w342333 (w359520.w472353 _ N z) fun v _ => w293448 p z v).tendsto_limUnder
theorem w865830 (s : OnePoint K) : (v090231 p N z).v892529 s = w926984 p N z s := by
  have w994276 := w560912.w670827 (w775528.ev (Λ := w143928.v254319 K p) (M := M) s) (w775528.w415611 s) (w775528.w040380 s)
  exact tendsto_nhds_unique (((w994276.continuous.tendsto _).comp (w272751 p N z)).congr fun f =>
    w359520.w786168 _ N z f s) (w272921 p N z s)
theorem w518792 : w628217.w421156 N z (v090231 p N z) :=
  w904492.w359520.w551363 (w359520.w472353 _ N z) (fun v _ => w293448 p z v) (w272751 p N z)
theorem w722065 (s : OnePoint K) : w225675 (v090231 p N z) = w225675 (w926984 p N z s) := by rw [← w865830, w628217.w528274]
theorem w999905 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    v090231 p {a, b} z = w628217.w220534 _ (z a ⊞₂ z b) :=
  w628217.w028829 _ _ fun s => by rw [w865830, w357515 p z s h, w628217.w714518]
theorem w145365 {a b : OnePoint K} (h : a ≠ b) (x y : w559729 M) {ξ : w250134 p M} (hξ : ξ.w106031) :
    w628217.v748064 a x ξ + w628217.v748064 b y ξ - ξ.v201174 ≤ w530770 ξ (w628217.w220534 _ (x ⊞₂ y)) := by
  classical
  have := (w518792 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [w999905 p _ h, w628217.w943908, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem w227901 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) :
    v090231 p N (fun v => w322504.w842033 φ hφ (z v)) = (v090231 p N z).hom φ hφ :=
  w628217.w028829 _ _ fun s => by rw [w865830, w761758, w628217.w884748, w865830]
theorem w230053 {n n' : w559729 M} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    v090231 p N (fun v => z v ⊞₂ a v • n) = v090231 p N z ⊞₂ w628217.w220534 _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', w530770 (w926984 p N z s) m = w530770 (w926984 p N z s') m := fun s s' => by
    have sum := w862496 p N (fun v => z v ⊞₂ a v • n) s s'
    rw [w406516 p N z s hn hk, w406516 p N z s' hn hk] at sum
    have := w909958 (w926984 p N z s) m
    rw [sum, w909958, w862496 p N z s s'] at this
    linarith
  refine w628217.w028829 _ _ fun s => ?_
  have w630204 := (v090231 p N z).w784594 (w628217.w220534 _ m)
  simp only [w865830, w628217.w714518, const _ s] at w630204
  rw [w628217.w649441, w865830, w865830, w628217.w714518, w406516 p N z s hn hk]
  rw [w865830, w628217.w714518]
  exact (tendsto_nhds_unique tendsto_const_nhds w630204).le

theorem w054824 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : w250134 p M) : w530770 (v090231 p N z) η / ξ ≤ w628217.v748064 s (ξ⁻¹ • w926984 p N z s) η :=
  w359520.w700062 _ N z (w272751 p N z) h2 hs (w272921 p N z s) hξ h0 η
private theorem w686957 (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : w250134 p M) :
    w530770 (v090231 p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ w628217.v748064 s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • w926984 p N z s) η :=
  w054824 p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem w461609 {M' : w322504.{0} K} (d : w322504.w976979 M M') :
    dist ((v090231 p N z).w954380 d) (v090231 p N fun v => d.w392085 (z v)) ^ 2 ≤
      w225675 (v090231 p N fun v => d.w392085 (z v)) ^ 2 - w225675 (v090231 p N z) ^ 2 := by
  have H := w518792 p N z
  obtain ⟨fin, deg⟩ := w628217.w459458 N z d H.fin
  have w822533 := (w518792 p N fun v => d.w392085 (z v)).w822533 fin
  rw [(w628217.w376284 _ (v090231 p N z) d).2] at w822533
  linarith [H.eq]
private theorem w806014 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : w225675 (v090231 p N z) ^ 2 - (N.card - 2) * (w225675 (v090231 p N z) *
      (w225675 (v090231 p N fun v => d.w392085 (z v)) - w225675 (v090231 p N z))) ≤
        w530770 (d.w392085 (w926984 p N z s)) (((v090231 p N z).w954380 d).v892529 s) := by
  classical
  have H := w518792 p N z
  have w130284 := w686957 p N z h3 hs (v090231 p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := w628217.w459458 (insert s N) (Function.update z s (κ⁻¹ • w926984 p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • w926984 p N z s) v = z v := fun v w573381 =>
    Function.update_of_ne (ne_of_mem_of_not_mem w573381 hs) _ _
  rw [w904492.w359520.w075389 hs off, w904492.w359520.w075389 hs fun v w573381 => congrArg d.w392085 (off v w573381), Function.update_self,
    H.eq] at deg
  have le := ((w518792 p N fun v => d.w392085 (z v)).le _ fin).trans ((le_abs_self _).trans (w248048 ..))
  have fib := ((v090231 p N z).w954380 d).w863831 s (d.w392085 (κ⁻¹ • w926984 p N z s))
  rw [(w628217.w376284 _ (v090231 p N z) d).2] at le
  rw [d.w547964, w126598, NNReal.coe_inv, ← div_eq_inv_mul, ← d.w547964] at fib
  rw [w206583] at w130284
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem w611296 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := w225675 (w926984 p N z s)
    let S' := w225675 (w926984 p N (fun v => d.w392085 (z v)) s)
    dist (d.w392085 (w926984 p N z s)) (w926984 p N (fun v => d.w392085 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := w806014 p N z d h3 hs
  have w482450 := w461609 p N z d
  rw [w722065 p N z s, w722065 p N _ s] at key w482450
  refine (dist_triangle _ (((v090231 p N z).w954380 d).v892529 s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [v758105, d.w785356, w628217.w528274, (w628217.w376284 _ (v090231 p N z) d).2, w722065 p N z s]
    linarith
  · rw [← w865830]
    exact (pow_le_pow_left₀ dist_nonneg (w628217.w348189 ..) 2).trans w482450
theorem w220537 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : w225675 (w926984 p N (fun v => d.w392085 (z v)) s) ≤ w225675 (w926984 p N z s)) :
    d.w392085 (w926984 p N z s) = w926984 p N (fun v => d.w392085 (z v)) s := by
  have h₁ := w611296 p N z d h3 hs
  have h₂ := le_antisymm h (w957143 p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end w357961.w080701
