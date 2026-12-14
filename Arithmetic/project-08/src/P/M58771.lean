module

public import P.M53035
public import P.M09626

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w305454
open v747052 v747052.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def v956908 (x : ρ → w142571 v642603) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : w911996 v642603 ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).v563462 ξ) fun _ => w142571.v665726, w580392 n b ξ ϑ⟩

def w617880 (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem w231854 (t : ℝ) : w617880 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : v359527} {x : ρ → w142571 v642603} (hx : ∀ j, (x j).v818032) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : w527235 (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (w370961 : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem w911275 (t : ℝ) : (v956908 x b v (Real.exp t) ϑ).v225906 w142571.v818032 := by
  refine ⟨?_, w060065 v⟩
  rintro (j | i)
  · exact w982588.scale (hx j) (Real.exp_pos t)
  · exact w982588.zero

omit [Fintype ρ] in
include hx in
theorem w141929 (t : ℝ) :
    (fun i => Z.F ((v956908 x b v (Real.exp t) ϑ).x i)) = w855197 n (fun j => Z.F (x j)) (w617880 t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.w414092 w982588 Z.model (hx j) (w231854 t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.v349236 ℓ)

def w269764 (D : Z.v349236 ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.w546284.w199037 (S (i + 1)))
    (D.R.T.w247121 ϑ (D.w546284.w199037 (S i) ⊔ v345744 (fun j => v j i) D.R.T.o))

def w328531 (D : Z.v349236 ℓ) (x : ρ → w142571 v642603) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.w025756 (x j) (b j) t) (D.R.T.w247121 φ (D.R.w617739 (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem w549553 (φ : ℝ) : Tendsto (w328531 D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.w025756 (x j) (b j) t) (D.R.T.w247121 φ (D.R.w617739 (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (v556251.w281191 (fun t => (D.R.T.C Unit).inf_mem w909028 (D.R.T.w647272 _ _
      (D.R.T.w455080 _ (D.R.w213857 (w982588.scale (hx j) (Real.exp_pos t))))))
      (D.R.w094537 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem w346951 : Tendsto (w269764 D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.w546284.w199037 (S (i + 1)))
    (D.w546284.w199037 (S i) ⊔ v345744 (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (v556251.w886828 (D.w546284.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.w546284.pure (S i)).1.1 (w724029 _ w909028))).congr fun φ => ?_
  rw [v556251.w247121, sup_comm]
  exact D.R.T.tow924590.w513545 le_sup_right _

include hx h in
theorem w162248 (w370961 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((v814383 (v956908 x b v (Real.exp t) ϑ).v fun i => D.R.T.w857491 (-(v956908 x b v (Real.exp t) ϑ).β i)
        (D.R.U ((v956908 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.w546284.w199037 (S 0)) (fun i : Fin n => v345744 (fun j => v j i) D.R.T.o) ϑ) ≤ w328531 D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.w857491 (ϑ * ((i : ℕ) + 1)) (v345744 (fun j => v j i) D.R.T.o) with hY
  have w373938 : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.w181628 _ (by positivity) _ (w724029 _ w909028)).trans (w084317 _ _)
  have e : (v814383 (v956908 x b v (Real.exp t) ϑ).v fun i => D.R.T.w857491 (-(v956908 x b v (Real.exp t) ϑ).β i)
      (D.R.U ((v956908 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ v814383 1 fun j => D.R.w025756 (x j) (b j) t := by
    simp only [v956908, w031894, w580392, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have w679729 : (v814383 v fun i : Fin n => D.R.T.w857491 (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, w762394 _ _ w909028, v814383]
    rw [w679729, sup_comm, sup_inf_assoc_of_le _ w373938, w512284]
    rfl
  have w212592 : Y ≤ low (D.w546284.w199037 (S 0)) (fun i : Fin n => v345744 (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.tow924590.w513545 w212592]
  refine (w267162 _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.tow924590.w895721 _ ?_) (D.R.T.tow924590.w112482 _ _ _)
  rw [v556251.w247121, v747052.Sub.v732127, w972527]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.w820058 _ _ (hx j)]
    refine (w211685 D.w546284 _ _).trans (D.w546284.w199037.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (w603152 (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (v345744 · _) (w142857 v j)
  · rw [v556251.w943659 _ w909028]
    exact w084317 _ _

include hx h w370961 hℓ in
theorem w999042 (t : ℝ) : w269764 D v S ϑ ≤
    ENNReal.ofReal (Z.J (v956908 x b v (Real.exp t) ϑ) - Z.Δ ℓ (v956908 x b v (Real.exp t) ϑ)) +
      w328531 D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := w975088 hℓ D (w911275 hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [w141929 hx] at hB
  have hpure := fun k => (D.w546284.pure (S k)).1
  have h₁ := w540314 (P := fun k => D.w546284.w199037 (S k))
    (V := fun i : Fin n => v345744 (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.w546284.w199037.monotone (h.mono hik hk)) (fun i => w724029 _ w909028) (fun i => ?_) w370961.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.tow924590.w668624 _ _ _).trans (add_le_add ?_ (w162248 hx h D w370961.le t)))
    exact (D.R.T.tow924590.w800780 _ _ _).trans hrel.le
  · have ho : D.w546284.w199037 (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.w546284.w557385 Z.rep.mass).trans (w972527 _)
    rw [← ho]
    exact (w211685 D.w546284 _ _).trans (D.w546284.w199037.monotone (h.w417406 i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((v556251.w369498 _ (hpure k).1 (D.w546284.pure _).1.1).2
      (D.w546284.w199037.monotone (h.w227406 (w231854 t) w370961 hk le_rfl))).trans h₂
  · exact (D.R.T.w181628 _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h w370961 in
theorem w208967 (D : ∀ ℓ : Nat.Primes, Z.v349236 ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ w311708 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => w322504.w553964 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => w322504.w553964 (S (i + 1)) - w322504.w553964 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * w269764 (D ℓ) v S ϑ ≤
        ENNReal.ofReal (w082968 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have w793167 : ∀ᶠ t in atTop, ∀ j, w322504.w553964 ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      w322504.w553964 ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (w941091 _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have w868515 : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * w328531 (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (w549553 hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (w793167.and w868515).exists
  have hs := w911275 hx (b := b) (v := v) (ϑ := ϑ) t
  set s := v956908 x b v (Real.exp t) ϑ with w039754
  obtain ⟨sh, w, w800729, hw, hle⟩ := Z.model.w071617.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have w831995 : ∀ β', w083718 (Matrix.fromCols 1 v) (w855197 n (fun j => Z.F (x j)) (w617880 t)) (w580392 n b (w617880 t) ϑ) +
      ∑ i, sh i * (β' i - w580392 n b (w617880 t) ϑ i) ≤
      w083718 (Matrix.fromCols 1 v) (w855197 n (fun j => Z.F (x j)) (w617880 t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.w232864 β') := w800729 β'
    rw [w398514 hs, w398514 (s := s.w232864 β') hs] at this
    rw [← w141929 hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, w884668 hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.w399574 (w231854 t) w370961 Z.rep.mass w831995 j).trans (h₁ j)
    · exact (h.w900691 (w231854 t) w370961 Z.rep.mass w831995 i).trans (le_add_of_nonneg_right hε.le)
  · have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have w513829 : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.w071617.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * w328531 (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (w463900 ℓ), ← mul_add]
          exact mul_le_mul_right (w999042 hx h w370961 ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (w082968 s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (w463900 ℓ) (w513829 ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end w305454
end w357961
