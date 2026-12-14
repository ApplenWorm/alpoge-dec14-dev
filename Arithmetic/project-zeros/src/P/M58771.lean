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

def v956908 (x : ρ → w142571 v642603) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    w911996 v642603 ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).v563462 ξ) fun _ => w142571.v665726, w580392 n b ξ ϑ⟩

def w617880 (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem w231854 (t : ℝ) : w617880 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

private theorem w742507 {T : v556251} {ι : Type} [Fintype ι] (A B C : T.Sub ι) :
    T.rel (A ⊓ C) (B ⊓ C) ≤ T.rel A B := by
  refine le_of_eq_of_le (T.tow924590.v518576 ?_) (T.tow924590.w473026 inf_le_left B)
  rw [inf_comm B C, ← inf_assoc, inf_right_idem]

private theorem w873552 {T : v556251} {ι : Type} [Fintype ι] (φ : ℝ) (A B : T.Sub ι) :
    T.rel (T.w247121 φ A) (T.w247121 φ B) = T.rel A (T.w247121 φ B) := by
  rw [v556251.w247121, sup_comm]
  exact T.tow924590.w513545 (le_sup_right : _ ≤ B ⊔ _) A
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
  unfold w328531
  have hj := tendsto_finset_sum Finset.univ fun j _ =>
    (v556251.w281191 (fun t => (D.R.T.C Unit).inf_mem w909028
      (D.R.T.w647272 _ _ (D.R.mem _ (w982588.scale (hx j) (Real.exp_pos t)))))
      (D.R.w094537 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R)
        (hx j) (b j))).2 φ
  rw [Finset.sum_const_zero] at hj
  exact hj
omit [DecidableEq ρ] in
theorem w346951 : Tendsto (w269764 D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.w546284.w199037 (S (i + 1)))
    (D.w546284.w199037 (S i) ⊔ v345744 (fun j => v j i) D.R.T.o))) := by
  unfold w269764
  refine tendsto_finset_sum _ fun i _ => ?_
  refine (v556251.w886828 (D.w546284.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.w546284.pure _).1.1
    (w724029 _ w909028))).congr fun φ => w873552 φ _ _
include hx h in
theorem w162248 (w370961 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((v814383 (v956908 x b v (Real.exp t) ϑ).v fun i =>
        D.R.T.w857491 (-(v956908 x b v (Real.exp t) ϑ).β i)
        (D.R.U ((v956908 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.w546284.w199037 (S 0)) (fun i : Fin n => v345744 (fun j => v j i) D.R.T.o) ϑ) ≤
        w328531 D x b (ϑ * (n + 1)) t := by
  have ho : D.R.T.o ∈ D.R.T.C Unit := w909028
  set A₁ := v814383 (1 : Matrix ρ ρ ℤ) fun j =>
    D.R.T.w857491 (Real.exp t * b j) (D.R.U ((x j).v563462 (Real.exp t))) with hA₁
  set A₂ := v814383 v fun i : Fin n => D.R.T.w857491 (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
  set L := low (D.w546284.w199037 (S 0)) (fun i : Fin n => v345744 (fun j => v j i) D.R.T.o) ϑ
  have w010006 : A₂ ≤ D.R.T.o.pow ρ := v011502 fun i => (w084317 _ _).trans
    ((v556251.w943659 _ ho).symm.le.trans (D.R.T.w181628 _ (by positivity) _ v556251.w909028))
  have w235125 : A₂ ≤ L := v011502 fun i => by
    rw [← w762394 _ _ ho]
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))
  calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
        congr 2
        refine (w031894 _ _ _).trans ?_
        simp only [hA₁, hA₂, v956908, w580392, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    _ ≤ D.R.T.rel (A₁ ⊓ D.R.T.o.pow ρ) L + D.R.T.rel A₂ L :=
        (D.R.T.tow924590.w473026 (le_of_eq (by
          rw [sup_comm A₁ A₂, sup_inf_assoc_of_le A₁ w010006, sup_comm])) _).trans
          (w662142 _ _ _ _)
    _ = D.R.T.rel (v814383 1 fun j => D.R.w025756 (x j) (b j) t) L := by
        rw [D.R.T.w644840 w235125, add_zero, hA₁, w512284]
        rfl
    _ ≤ _ := (w267162 _ _ _ _).trans (Finset.sum_le_sum fun j _ => by
        refine (D.R.T.tow924590.w895721 _ ?_).trans
          ((D.R.T.tow924590.w399684 _ _ _).trans_le
            (D.R.T.tow924590.w895721 _ le_sup_left))
        rw [v556251.w247121, v747052.Sub.v732127]
        refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
        · rw [← D.w820058 _ _ (hx j)]
          refine (w211685 D.w546284 (fun j' => (1 : Matrix ρ ρ ℤ) j' j) _).trans
            (D.w546284.w199037.monotone ?_)
          rw [h.zero]
          simpa [Matrix.one_apply] using
            w603152 (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j
        · rw [v556251.w972527, v556251.w943659 _ ho]
          exact w084317 _ _)
include hx h w370961 hℓ in
theorem w999042 (t : ℝ) : w269764 D v S ϑ ≤
    ENNReal.ofReal (Z.J (v956908 x b v (Real.exp t) ϑ) - Z.Δ ℓ (v956908 x b v (Real.exp t) ϑ)) +
      w328531 D x b (ϑ * (n + 1)) t := by
  have hs : (v956908 x b v (Real.exp t) ϑ).v225906 w142571.v818032 := w911275 hx t
  obtain ⟨B, w974735, hB⟩ := w975088 hℓ D hs
  rw [w141929 hx t] at w974735
  have w640775 : ∀ k, D.R.T.v229830 (D.w546284.w199037 (S k)) := fun k => (D.w546284.pure _).1
  have w685455 : ∀ i : Fin n, v345744 (fun j => v j i) D.R.T.o ≤ D.w546284.w199037 (S (i + 1)) := fun i => by
    rw [← w972527 D.R.T.o, ← D.w546284.w557385 Z.rep.mass]
    exact (w211685 D.w546284 _ _).trans (D.w546284.w199037.monotone (h.w417406 i))
  have hB' : ∀ k ≤ n, D.R.T.w857491 (ϑ * k) (D.w546284.w199037 (S k)) ≤ B ⊓ D.R.T.o.pow ρ := fun k hk => by
    have hk₀ : (0 : ℝ) ≤ ϑ * k := by positivity
    refine le_inf ?_ ((D.R.T.w181628 _ hk₀ _ (w640775 k).1).trans (w640775 k).2.1)
    have hk₁ := w974735 (-(ϑ * k))
    rw [neg_neg] at hk₁
    refine le_trans ((v556251.w369498 _ (w640775 k).1 (D.w546284.pure _).1.1).2
      (D.w546284.w199037.monotone (h.w227406 (w231854 t) w370961 hk le_rfl))) hk₁
  have hle := w540314 w640775 (fun i k hik hk => D.w546284.w199037.monotone (h.mono hik hk))
    (fun _ => w724029 _ w909028) w685455 w370961.le hB'
  exact hle.trans ((D.R.T.tow924590.w668624 _ _ _).trans
    (add_le_add ((w742507 _ _ _).trans hB.le) (w162248 (D := D) hx h w370961.le t)))
end Local

include hx h w370961 in
theorem w208967 (D : ∀ ℓ : Nat.Primes, Z.v349236 ℓ) (P : Finset Nat.Primes) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w ∈ w311708 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => w322504.w553964 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => w322504.w553964 (S (i + 1)) - w322504.w553964 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * w269764 (D ℓ) v S ϑ ≤
        ENNReal.ofReal (w082968 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  have w793167 := (tendsto_order.1 (tendsto_finset_sum P fun ℓ _ => ENNReal.Tendsto.const_mul
    (a := .ofReal (Real.log ℓ)) (w549553 (D := D ℓ) (b := b) hx ℓ.2 (ϑ * (n + 1)))
      (Or.inr ENNReal.ofReal_ne_top))).2
      (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)
  obtain ⟨t, ht₁, ht₂⟩ := (w793167.and (Filter.eventually_all.2 fun j => (tendsto_order.1
    (w941091 (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
      (lt_add_of_pos_right _ hε))).exists
  set s := v956908 x b v (Real.exp t) ϑ
  have hs : s.v225906 w142571.v818032 := w911275 hx t
  obtain ⟨sh, w, w800729, hw, w128125⟩ := Z.model.w071617.star s hs (P.map (.subtype _))
    (fun _ hℓ => (Finset.mem_map.1 hℓ).elim fun p hp => hp.2 ▸ p.2) (ε / 2) hε₂
  have w831995 : ∀ β', w083718 (Matrix.fromCols 1 v) (w855197 n (fun j => Z.F (x j)) (w617880 t))
      (w580392 n b (w617880 t) ϑ) + ∑ i, sh i * (β' i - w580392 n b (w617880 t) ϑ i) ≤
        w083718 (Matrix.fromCols 1 v) (w855197 n (fun j => Z.F (x j)) (w617880 t)) β' := fun β' => by
    have e := w800729 β'
    dsimp only at e
    rw [w398514 hs, w398514 (s := s.w232864 β') hs] at e
    rw [← w141929 hx t]
    exact e
  refine ⟨w, w884668 hw fun k => ?_, ?_⟩
  · rcases k with j | i
    · exact (h.w399574 (w231854 t) w370961 Z.rep.mass w831995 j).trans (ht₂ j).le
    · exact (h.w900691 (w231854 t) w370961 Z.rep.mass w831995 i).trans (le_add_of_nonneg_right hε.le)
  calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
        ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * w328531 (D ℓ) x b (ϑ * (n + 1)) t := by
        rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ => mul_nonneg
          (Real.log_natCast_nonneg _) (sub_nonneg.2 (Z.model.w071617.le ℓ ℓ.2 _ hs)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ← mul_add]
        gcongr
        exact w999042 (D := D ℓ) hx h w370961 ℓ.2 t
    _ ≤ ENNReal.ofReal (w082968 _ w + ε / 2) +
        ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
          ((Finset.sum_map P (.subtype _) fun ℓ : ℕ => Real.log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
            w128125)) ht₁.le
    _ ≤ _ := by
        refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
        rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
        rfl
end w305454
end w357961
