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
theorem w272751 : Tendsto (fun f => ((w143928.v254319 K p).Q f)⁻¹ •
    (w215214 (w143928.v254319 K p) N z f).v565840.w034975 (w143928.v254319 K p) f) atTop (𝓝 (v090231 p N z)) :=
  (w357961.w904492.w359520.w342333 (fun f => w359520.w472353 _ N z f)
    fun v _ => w359520.w293448 _ (Fact.out : p.Prime).one_lt (z v)).tendsto_limUnder
theorem w865830 (s : OnePoint K) : (v090231 p N z).v892529 s = w926984 p N z s := by
  have hf : LipschitzWith 1 (fun ξ : w250134 p M => ξ.v892529 s) := LipschitzWith.mk_one fun ξ η => w628217.w348189 ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (w272751 p N z)).congr
    fun f => w359520.w786168 _ N z f s) (w272921 p N z s)
theorem w518792 : w628217.w421156 N z (v090231 p N z) :=
  w357961.w904492.w359520.w551363 (fun f => w359520.w472353 _ N z f)
    (fun v _ => w359520.w293448 _ (Fact.out : p.Prime).one_lt (z v)) (w272751 p N z)
theorem w722065 (s : OnePoint K) : w225675 (v090231 p N z) = w225675 (w926984 p N z s) := by
  rw [← w865830 p N z s, w628217.w528274]
theorem w999905 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    v090231 p {a, b} z = w628217.w220534 _ (z a ⊞₂ z b) :=
  w628217.w028829 _ _ fun s => by rw [w865830, w357515 p z s h, w628217.w714518]
theorem w145365 {a b : OnePoint K} (h : a ≠ b) (x y : w559729 M) {ξ : w250134 p M} (hξ : ξ.w106031) :
    w628217.v748064 a x ξ + w628217.v748064 b y ξ - ξ.v201174 ≤ w530770 ξ (w628217.w220534 _ (x ⊞₂ y)) := by
  classical
  have H := (w518792 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [w999905 p _ h] at H
  simpa [w628217.w943908, Finset.sum_pair h, h.symm] using H
theorem w227901 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) :
    v090231 p N (fun v => w322504.w842033 φ hφ (z v)) = (v090231 p N z).hom φ hφ :=
  w628217.w028829 _ _ fun s => by rw [w865830, w761758, w628217.w884748, w865830]
theorem w230053 {n n' : w559729 M} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    v090231 p N (fun v => z v ⊞₂ a v • n) = v090231 p N z ⊞₂ w628217.w220534 _ ((∑ v ∈ N, a v) • n) := by
  have w974735 : ∑ v ∈ N, w530770 (z v) n ≤ w530770 (v090231 p N z) (w628217.w220534 _ n) := by
    rw [w044525, ← w628217.w915378]; exact (w518792 p N z).le _ (by simp [w628217.w106031, w628217.w060490])
  refine w628217.w028829 _ _ fun s => ?_
  rw [w628217.w649441 _ _ s ?_, w865830, w865830, w628217.w714518, w406516 p N z s hn hk a]
  rw [w628217.w714518, w865830, w628217.w591086, w659468, w659468]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ w974735) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v w573381 => (w560912.w880964.w083920 hn).1 (hk v w573381))
  linarith [w269580 p N z s n', w560912.w880964.w572674 hn (w926984 p N z s)]

theorem w054824 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : w250134 p M) : w530770 (v090231 p N z) η / ξ ≤ w628217.v748064 s (ξ⁻¹ • w926984 p N z s) η :=
  w359520.w700062 _ N z (w272751 p N z) h2 hs (w272921 p N z s) hξ h0 η
theorem w461609 {M' : w322504.{0} K} (d : w322504.w976979 M M') :
    dist ((v090231 p N z).w954380 d) (v090231 p N fun v => d.w392085 (z v)) ^ 2 ≤
      w225675 (v090231 p N fun v => d.w392085 (z v)) ^ 2 - w225675 (v090231 p N z) ^ 2 := by
  have H := w518792 p N z
  obtain ⟨hfin, w795580⟩ := w628217.w459458 N z d H.fin
  have hs := (w518792 p N fun v => d.w392085 (z v)).w822533 hfin
  rw [(w628217.w376284 (v090231 p N z) (v090231 p N z) d).2] at hs
  linarith [H.eq]
private theorem w936117 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : w225675 (v090231 p N z) ^ 2 - (N.card - 2) * (w225675 (v090231 p N z) *
      (w225675 (v090231 p N fun v => d.w392085 (z v)) - w225675 (v090231 p N z))) ≤
        w530770 (d.w392085 (w926984 p N z s)) (((v090231 p N z).w954380 d).v892529 s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have w130284 := w054824 p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (v090231 p N z)
  rw [w206583, div_le_iff₀ hcpos] at w130284
  have e : ∀ v ∈ N, Function.update z s (c⁻¹ • w926984 p N z s) v = z v := fun v w573381 =>
    Function.update_of_ne (by rintro rfl; exact hs w573381) _ _
  have H := w518792 p N z
  have D1 := w357961.w904492.w359520.w075389 hs e (v090231 p N z)
  obtain ⟨hfin, w795580⟩ := w628217.w459458 (insert s N) (Function.update z s (c⁻¹ • w926984 p N z s)) d H.fin
  have D2 := w357961.w904492.w359520.w075389 hs (fun v w573381 => congrArg d.w392085 (e v w573381)) ((v090231 p N z).w954380 d)
  simp only [Function.update_self] at D1 D2
  have cf := w628217.w863831 (ξ := (v090231 p N z).w954380 d) (s := s) (z := d.w392085 (c⁻¹ • w926984 p N z s))
  rw [d.w547964, w126598, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (w518792 p N fun v => d.w392085 (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (w248048 ((v090231 p N z).w954380 d) (v090231 p N fun v => d.w392085 (z v)))
  rw [(w628217.w376284 (v090231 p N z) (v090231 p N z) d).2] at hcs
  rw [d.w547964] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
theorem w611296 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := w225675 (w926984 p N z s)
    let S' := w225675 (w926984 p N (fun v => d.w392085 (z v)) s)
    dist (d.w392085 (w926984 p N z s)) (w926984 p N (fun v => d.w392085 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have hip := w936117 p N z d h3 hs
  have h2 := w461609 p N z d
  rw [w722065 p N z s, w722065 p N _ s] at hip h2
  have h1 : dist (d.w392085 (w926984 p N z s)) (((v090231 p N z).w954380 d).v892529 s) ^ 2 ≤ 2 * (N.card - 2) * (S * (S' - S)) := by
    rw [v758105, d.w785356, w628217.w528274, (w628217.w376284 (v090231 p N z) (v090231 p N z) d).2, w722065 p N z s]
    linarith
  refine (dist_triangle _ _ _).trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt h1)) ?_)
  rw [← w865830]
  exact (w628217.w348189 _ _ s).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
theorem w220537 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : w225675 (w926984 p N (fun v => d.w392085 (z v)) s) ≤ w225675 (w926984 p N z s)) :
    d.w392085 (w926984 p N z s) = w926984 p N (fun v => d.w392085 (z v)) s := by
  have he : w225675 (w926984 p N (fun v => d.w392085 (z v)) s) = w225675 (w926984 p N z s) := le_antisymm h (w957143 p N z s d s)
  simpa [he] using w611296 p N z d h3 hs
end w357961.w080701
