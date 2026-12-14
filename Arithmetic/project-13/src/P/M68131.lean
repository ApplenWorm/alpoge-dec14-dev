module

public import P.M16449
public import P.M74502
public import P.M63356
import P.M32500

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
theorem w509764 {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.w668408 (y v)) :
    S.w623087 (fun p => S.A.w420401 p.2 (S.w881442 (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (w447294 _) (fun v => S.A.w420401 p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine w790515 ((w142713 one_le_two fun v => w566324 (h v)).2.mono fun p hp => ?_)
  rwa [← w176003] at hp
theorem w821318 {Z : Fin 2 → w453644} {z} (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.w648824 Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.w113581, Indep (fun ω α => E p α ω) (w080701.v908891 (w454046 (q p.1) (l₁ p.1)) (w454046 (q p.1) (l₂ p.1)))) ∧
      S.w623087 (fun p => v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (w447294 _)
          (fun v => w954871 (S.ζ p) (E p) v ⊞₂ v687841 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (w447294 _) (w954871 (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ w392362 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := w913560.w104564 w512847.1 w512847.w519313
  obtain ⟨I, hI⟩ := hE.w731748
  have adm : ∀ v, S.w668408 (S.rep (S.v930430 Z v)) := fun v => (S.w851747 _).1
  choose I' hI' using fun v i => ((adm v).fin i).w086469
  choose q odd hq using fun i => w492833 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => w731748 (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [w913560.w508728.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have w457948 : S.v974137 q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, w913560.w141350 (hq.mono fun i h => h.2.2), S.w790758] with i h lq ⟨w513829, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    w457948.v395425 adm hd (fun i v => hI' v i _ ?_) (S.w894752 w512847 hz hE)⟩
  · exact w080701.w188743 hp w020749 ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem w905599 {Z : Fin 2 → w453644} {z} (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.w648824 Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => w903466.w225675 (v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (w447294 _)
        (w954871 (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.w113581
      (𝓝 (S.w744042 (S.v319415.ζ 1 (Z 0)) (S.v319415.ζ 1 (Z 0 + Z 1)) (S.v319415.ζ 1 (Z 1)))) := by
  have rep := fun v => S.w851747 (S.v930430 Z v)
  have lim := (S.w707216 (rep 0) (rep 1) (rep 2)).comp R.w150986
  have w994276 : S.w623087 (fun p => w958327 S.A p.2 fun v => S.A.w420401 p.2 (S.rep (S.v930430 Z v) p.1))
      fun p => w958327 S.A p.2 (w954871 (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (w603710 (S.A.res p.2).mass p.2 w692289 _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.w894752 w512847 hz hE v)
  refine ((S.w509764 fun v => (rep v).1).trans w994276).w795797 ?_
  simp only [v746865.w466093]
  exact lim

theorem w413790 (hn : 0 < R.n) : ∀ (Z : Fin 2 → w453644) z, R.v490046 Z z → (∀ α, 0 < R.v115716 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.w744042 (S.v319415.ζ 1 (Z 0)) (S.v319415.ζ 1 (Z 0 + Z 1)) (S.v319415.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z w512847 _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, w305471⟩ := S.w821318 w512847 hz
  have e := IsLittleO.tendsto_div_nhds_zero w305471
  have N := S.w905599 w512847 hz hE
  have k := S.w590038.comp R.w150986
  have k₁ := S.w527027.comp R.w150986
  have g := R.w439712.comp R.w150986
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have w176568 := S.w918485 (by positivity) (w913560.w141350 (hq.mono fun i h => h.2.2))
  filter_upwards [S.w870895, hE.1, hi, tendsto_comap.eventually R.w450365, R.w150986.eventually
    (hq.and (w176568.and ((w913560.w508728.eventually_ge_atTop 2).and (S.w035727.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, w153466, w702372⟩
  have w847787 : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.w164950 hw (by linarith)).2.2.2
  have w047994 : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have w105579 : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' w847787]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (w823167 hζ hu)
  refine w743867 w702372 f₁ f₂ (w889149 hζ hu w105579 hl hi hε (one_div_le_one_div_of_le two_pos w153466) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((w933315 _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end v232698

end w357961.w075803
