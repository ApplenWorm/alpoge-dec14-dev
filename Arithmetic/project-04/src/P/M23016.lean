module

public import P.M12300
public import P.M35400
import P.M16614

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 w388037
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → w559729 M) (s : OnePoint K)
theorem w957143 {M' : w322504.{0} K} (d : w322504.w976979 M M') (s') :
    w225675 (w926984 p N z s) ≤ w225675 (w926984 p N (fun v => d.w392085 (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.w392085 (c • x) = c • d.w392085 x := w560912.w903514 _ _ _
  have cont : Continuous d.w392085 := (w560912.w670827 _ (d.w554937 Unit) (d.w572680 Unit)).continuous
  have lim := w102451 p N (fun v _ => (cont.tendsto _).comp (w293448 p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((w673148 p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := w172938 p N f z
  obtain ⟨D', hD'⟩ := w844463 p N f (y := fun v => d.w392085 (w501155 p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ w374423 d (w419663 p f (z v))⟩
  have level := w761647 d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (w420380 (v485831 p f s)) (w420380 (v485831 p f s'))
  rw [hD.fib, hD'.fib, w889675, w889675] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (w306083 p f).bot_lt)
theorem w275538 {n n' : w559729 M} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) :
    w560912.w746031 n n' (w926984 p N z s) :=
  have w403448 := hn.w426676
  w922036 p N (𝒟 := {S | w560912.w911999 n n' S}) w403448.2.1 w403448.1 w403448.2.2.2.2 (w107194 n n' hn) hk s
private theorem w614105 {n n' : w559729 M} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    w926984 p N (fun v => w501155 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • w501155 p f n) s =
      w926984 p N (fun v => w501155 p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • w501155 p f n := by
  obtain ⟨c, -, hc, w990904⟩ := w957648 hn (inv_ne_zero (w306083 p f)) 0 (p ^ f * f)
  rw [inv_inv, w560912.w352774, ← w848454] at hc
  have w403448 := hn.w426676
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • w501155 p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (w306083 p f), mul_comm]
  have int : ∀ v, w327685 ((p : ℝ≥0) ^ (f + f) • w501155 p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (w419663 p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := w844463 p N (f + f) (y := fun v => w501155 p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := w844463 p N (f + f)
    (y := fun v => w501155 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • w501155 p f n) fun v _ =>
      ⟨_, by rw [w658576, mult]; exact (int v).box (c.int.smul _)⟩
  have w351979 : ∀ v, w560912.w746031 c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, w560912.w927538 (w306083 p _)]
    exact w990904 _ (w931825 p (𝒟 := {S | w560912.w911999 n n' S}) w403448.2.1 w403448.1 (hk _ (w651890 N v)) f _)
  have level := w095113 c D D' (hD'.g.trans hD.g.symm) w351979 (fun v => m (v272779 N v))
    (fun v => by rw [hD'.z, hD.z, w658576, mult]) _ (w420380 (v485831 p (f + f) s))
  rw [hD.fib, hD'.fib, w607899 N m, ← mult, ← w658576, Nat.cast_sum, Finset.sum_div] at level
  exact w823548 (w306083 p _) level
theorem w406516 {n n' : w559729 M} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    w926984 p N (fun v => z v ⊞₂ a v • n) s = w926984 p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := w102451 p N
    (fun v _ => w369078 (w293448 p (z v)) (w279163 (w460202 p (a v)) (w293448 p n))) s
  have right := w369078 (w673148 p N z s)
    (w279163 (tendsto_finsetSum N fun v _ => w460202 p (a v)) (w293448 p n))
  exact tendsto_nhds_unique left (right.congr fun f => (w614105 p N z s hn hk f _).symm)
theorem w116213 {𝒰 𝒰' : Set (v885827 M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, v747052.v968609 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, v747052.v968609 𝒰' Unit ((z' v).step a)) :
    w926984 p N (fun v => z v ⊞₂ z' v) s = w926984 p N z s ⊞₂ w926984 p N z' s := by
  refine tendsto_nhds_unique
    (w102451 p N (fun v _ => w369078 (w293448 p (z v)) (w293448 p (z' v))) s)
    ((w369078 (w673148 p N z s) (w673148 p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := w172938 p N f z
  obtain ⟨E', w745764⟩ := w172938 p N f z'
  obtain ⟨E'', w005286⟩ := w844463 p N f (y := fun v => w501155 p f (z v) ⊞₂ w501155 p f (z' v)) fun v _ =>
    ⟨_, by rw [w658576]; exact (w419663 p f _).box (w419663 p f _)⟩
  have w395860 : ∀ {𝒱 : Set (v885827 M)} {y : w559729 M}, (∀ a, v747052.v968609 𝒱 Unit (y.step a)) →
      ∀ a, v747052.v968609 𝒱 Unit (((p : ℝ≥0) ^ f • w501155 p f y).step a) := fun hy a => by
    rw [w560912.w927538 (w306083 p _)]
    exact w931825 p (𝒟 := {A | v747052.v968609 _ Unit A}) (v747052.v968609.top _) (.bot _) hy f _
  have level := w904492.add h E E' E'' (fun v => hE.z v ▸ w395860 (hz _ (w651890 N v)))
    (fun v => w745764.z v ▸ w395860 (hz' _ (w651890 N v))) ⟨w745764.g.trans hE.g.symm, w005286.g.trans hE.g.symm⟩
    (fun v => by rw [w005286.z, hE.z, w745764.z, w658576]) _ (w420380 (v485831 p f s))
  rw [hE.fib, w745764.fib, w005286.fib, ← w658576] at level
  exact (w823548 (w306083 p _) level).symm
end w357961.w080701
