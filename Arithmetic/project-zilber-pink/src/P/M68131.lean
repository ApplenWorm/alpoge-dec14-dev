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
private theorem w002706 {w w' : Fin 3 → S.v286093} (h : ∀ v, S.w623087 (w v) (w' v)) :
    S.w623087 (fun p => w958327 S.A p.2 (w · p)) fun p => w958327 S.A p.2 (w' · p) := by
  refine IsBigO.trans_isLittleO (g := fun p => ∑ v, dist (w v p) (w' v p)) (.of_bound' (.of_forall fun p => ?_))
    (IsLittleO.sum (s := Finset.univ) fun v _ => h v)
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
  exact (w603710 (S.A.res p.2).mass p.2 w692289 (w · p) (w' · p) _).1

theorem w509764 {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.w668408 (y v)) :
    S.w623087 (fun p => S.A.w420401 p.2 (S.w881442 (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (w447294 _) (fun v => S.A.w420401 p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine w790515 (((w142713 (k := 1) (by norm_num) fun v => w566324 (h v)).2).mono fun p hp => ?_)
  convert hp using 3
  exact w176003 fun v => y v p.1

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
  obtain ⟨w556726, hIE⟩ := hE.w731748
  choose q odd hq using fun i => w492833 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose Iy w248812 using fun v i => ((S.w851747 (S.v930430 Z v)).1.fin i).w086469
  let I i := w556726 i ∪ Finset.univ.biUnion fun v => Iy v i
  choose l₁ l₂ w713276 hd using fun i => w731748 (q i) (I i)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i * (2 * R.P₀ i) ^ R.n :=
    (R.w508728.eventually_gt_atTop 0).mono fun i h =>
      mul_pos h (pow_pos (mul_pos two_pos (Nat.cast_pos.2 (Nat.ceil_pos.2 (pow_pos h 10)))) _)
  have hq' := pos.mono fun i h => hq i h
  have mod : S.v974137 q l₁ l₂ (11 * R.n + 2) := ⟨by positivity, by
    filter_upwards [hq', w913560.w141350 (hq'.mono fun i h => h.2.2), S.w790758] with i h hl w605702
    exact ⟨h.1, odd i, w713276 i, hl.trans (mul_le_mul_of_nonneg_left w605702.1 (by positivity))⟩⟩
  refine ⟨q, l₁, l₂, E, hE, hq'.mono fun i h => ⟨w713276 i, h.2⟩, ?_, ?_⟩
  · filter_upwards [hIE] with p hp
    exact w080701.w188743 hp w020749
      ((hd p.1).mono_left Finset.subset_union_left)
  · exact mod.v395425 (y := fun v => S.rep (S.v930430 Z v)) (fun v => (S.w851747 _).1) hd
      (fun i v => w248812 v i (I i) ((Finset.subset_biUnion_of_mem (fun v => Iy v i) (Finset.mem_univ v)).trans
        Finset.subset_union_right))
      fun v => S.w894752 w512847 hz hE v

theorem w905599 {Z : Fin 2 → w453644} {z} (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.w648824 Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => w903466.w225675 (v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (w447294 _)
        (w954871 (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.w113581
      (𝓝 (S.w744042 (S.v319415.ζ 1 (Z 0)) (S.v319415.ζ 1 (Z 0 + Z 1)) (S.v319415.ζ 1 (Z 1)))) := by
  have rep := fun v => S.w851747 (S.v930430 Z v)
  have lim : Tendsto (fun p : ℕ × Nat.Primes => w903466.w225675 (S.A.w420401 p.2 (S.w881442 (S.rep (S.v930430 Z 0) p.1)
      (S.rep (S.v930430 Z 1) p.1) (S.rep (S.v930430 Z 2) p.1))) / S.lam p.1) R.w113581
      (𝓝 (S.w744042 (S.v930430 Z 0) (S.v930430 Z 1) (S.v930430 Z 2))) :=
    ((S.w707216 (rep 0) (rep 1) (rep 2)).comp R.w150986).congr fun p => by
      simp only [Function.comp_apply, v746865.w466093]
  exact ((S.w509764 (y := fun v => S.rep (S.v930430 Z v)) fun v => (rep v).1).trans
    (S.w002706 fun v => S.w894752 w512847 hz hE v)).w795797 lim

theorem w413790 (hn : 0 < R.n) : ∀ (Z : Fin 2 → w453644) z, R.v490046 Z z → (∀ α, 0 < R.v115716 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.w744042 (S.v319415.ζ 1 (Z 0)) (S.v319415.ζ 1 (Z 0 + Z 1)) (S.v319415.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z w512847 _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, w305471⟩ := S.w821318 w512847 hz
  set h0 : S.v286093 := fun p => v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (w447294 _) (w954871 (S.ζ p) (E p))
    (0 : AlgebraicClosure (ZMod p.2))
  set fs : S.v286093 := fun p => w392362 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)
  set e : ℕ × Nat.Primes → ℝ := fun p => dist (v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (w447294 _)
    (fun v => w954871 (S.ζ p) (E p) v ⊞₂ v687841 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
    (0 : AlgebraicClosure (ZMod p.2))) (h0 p ⊞₂ fs p)
  set N : ℕ × Nat.Primes → ℝ := fun p => w903466.w225675 (h0 p)
  set g : ℕ × Nat.Primes → ℝ := fun p => √(1 / R.v594492 p.1)
  set k : ℕ × Nat.Primes → ℝ := fun p => S.w374330 p.1 / (S.lam p.1 : ℝ) ^ 2
  have w641148 := R.w150986.eventually ((hq.and (R.w508728.eventually_ge_atTop 2)).and
    ((S.w918485 (by positivity) (w913560.w141350 (hq.mono fun i h => h.2.2))).and
      (S.w035727.eventually_gt_atTop 0)))
  have ev : ∀ᶠ p in R.w113581, (2 * k p - 3 / 2 * (S.w978420 p.1 / S.lam p.1)) * R.n ≤ √(R.n * k p) *
      (2 * √(Real.log 2) + 2 * (e p / S.lam p.1 + √(5 * (R.n * k p) - (N p / S.lam p.1) ^ 2))) +
      30 * (g p * √(R.n * k p) + g p) := by
    filter_upwards [S.w870895, hE.1, hi, w641148, tendsto_comap.eventually R.w450365]
      with p hζ hu hind ⟨⟨⟨w713276, w436262, _⟩, w367541⟩, ⟨w338389, fL⟩, lp⟩ w247121
    have w857491 := (R.w164950 w247121 (by linarith)).2.2.2
    have pow : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by gcongr; exact_mod_cast w857491
    have one : (1 : ℝ) ≤ (2 * R.P₀ p.1) ^ R.n :=
      one_le_pow₀ (by exact_mod_cast (p.2.2.two_le.trans w857491).trans' (by norm_num))
    have w423175 : 2 ≤ q p.1 := by exact_mod_cast w367541.trans ((le_mul_of_one_le_right (by linarith) one).trans w436262)
    have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      nlinarith
    have key := w889149 hζ hu w423175 w713276 hind hε (one_div_le_one_div_of_le (by norm_num) w367541) le_rfl
    have hP := w823167 hζ hu
    dsimp only at hP
    have w771921 := w743867 (l := ((S.lam p.1 : ℝ≥0) : ℝ)) (e := e p) (N := N p) (by exact_mod_cast lp) w338389 fL
      (key.trans (by
        gcongr
        calc _ ≤ e p + dist (h0 p ⊞₂ fs p) (v918797 (S.ζ p) (E p) ⊞₂ fs p) := dist_triangle _ _ _
          _ ≤ e p + dist (h0 p) (v918797 (S.ζ p) (E p)) := by
            gcongr
            exact (w933315 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
          _ ≤ _ := by gcongr; exact (le_abs_self _).trans (Real.abs_le_sqrt hP)))
    simpa only [NNReal.coe_natCast] using w771921
  have kl : Tendsto k R.w113581 (𝓝 S.κ) := S.w590038.comp R.w150986
  have w733344 : Tendsto g R.w113581 (𝓝 0) := R.w439712.comp R.w150986
  have sq := (kl.const_mul (R.n : ℝ)).sqrt
  have lhs := ((kl.const_mul 2).sub ((S.w527027.comp R.w150986).const_mul (3 / 2))).mul_const (R.n : ℝ)
  have rhs := (sq.mul ((tendsto_const_nhds (x := 2 * √(Real.log 2))).add ((w305471.tendsto_div_nhds_zero.add
    ((((kl.const_mul (R.n : ℝ)).const_mul 5).sub ((S.w905599 w512847 hz hE).pow 2)).sqrt)).const_mul 2))).add
    (((w733344.mul sq).add w733344).const_mul 30)
  simpa only [zero_add, zero_mul, add_zero, mul_zero] using le_of_tendsto_of_tendsto lhs rhs ev
end v232698

end w357961.w075803
