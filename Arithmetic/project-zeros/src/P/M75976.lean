module

public import P.M13618
public import P.M56627
public import P.M95202
public import P.M23702
public import P.M86967

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w519231

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983 w920300.Pair

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem w269942 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 8 := by
  have w574061 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [w574061]
  have w747348 := w480019 (c := 16) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

private theorem w055059 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 3)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w694113 : -((1 / 3 : ℝ) ^ 3) = -(1 / 27) := by norm_num
  rw [w694113]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add w404670, Real.rpow_sub w404670, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le, mul_assoc, ← Real.rpow_add w404670]
    norm_num
  have w747348 := w480019 (c := 3) hT (u := -(1 / 2)) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have w583709 := w480019 (c := 9) hT (u := 2 / 1000 - 1) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have w462446 := w480019 (c := 48) hT (u := 3 / 1000 - 21) (v := -(1 / 27)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

theorem w352704 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (g α))
    (hst : ∀ α, w849085 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (w463900 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α)) (w493827 : w369767 (v908891 X A)) :
    sc.ω.w953472 (w648824.v670591 sc 5 / 8) fun P =>
      ∀ E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
        (∀ α, v780494 (fun o => E o α ≠ w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (w.A.w420401 P (w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A)))
          ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A)) ≤ w648824.v670591 sc 3 := by
  classical
  obtain ⟨w798747, w981415, w904120⟩ := w890153
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w798747
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with w902749
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with w692773
  have w350689 : 1 ≤ a := Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) w798747) (by norm_num)
  have w984532 : (N : ℝ) ≤ a := hnm
  have hwt : ∀ α : Φ × Fin (r + 1), (w920300.Pair.wt ρ₀ α : ℝ) ≤ a := fun α => by
    refine le_trans ?_ hρ
    simp only [w920300.Pair.wt, NNReal.coe_add, NNReal.coe_natCast]
    gcongr
    exact_mod_cast Nat.sub_le r α.2
  have hr1 : (r : ℝ) + 1 ≤ 2 * a := by
    have : (r : ℝ) ≤ a := le_trans (by simp) hρ
    linarith
  have w551961 := sc.w282656
  have w768970 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ a := fun P hP => by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 (sc.w694196 P hP).2
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ a := w981415
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω
    (w951057 ⟨w798747, w981415, w904120⟩ v ρ₀ hρ J w463900 hnm X A w493827)
    (w140006 ⟨w798747, w981415, w904120⟩ v J hnm X A w493827)) (by simpa [w648824.v670591] using w269942 w798747) ?_
  rintro P w572634 ⟨w821773, w221389⟩ E hE w669738
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P w572634
  obtain ⟨E₁, w563222, w607813, w951639⟩ := w763269 X A w493827 E hE w669738
  obtain ⟨w371426, hA, -⟩ := w250976.1 w563222
  have w786050 := w536483 v w563222
  obtain ⟨hI, hU⟩ := w529049 w786050
  let κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ sc.n) := fun α z => (((z.val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  let E' : Φ × Fin (r + 1) → w131897 → ZMod ((P : ℕ) ^ sc.n) := fun α o => w211206 v (E₁ o) α + κ α (A o α)
  have w783851 : ∀ α, w369767 (E' α) := fun α => by
    obtain ⟨hF, -, hi⟩ := w250976.1 (hU α)
    exact (Indep.w381272 hF hi fun c => Equiv.addRight (κ α c)).1
  have w821947 : ∀ α, v780494 (fun o => E' α o ≠ w398963 _ (w136914 fun o' => w177996 (A o') (w927692 v (lift (X o'))) α) o) ≤
      3 * (sc.T ^ 4)⁻¹ := fun α => by
    have h := w958324 v w573381 X A w493827 E₁ (q₀ := ∑ β, (Q' β : ℝ))
      (fun β => Finset.single_le_sum (fun β _ => Nat.cast_nonneg (Q' β)) (Finset.mem_univ β)) w951639 α
    refine le_trans h (w759504 w798747 w692773 w904120 sc.w126749 sc.w840497 ?_ ?_)
    · have w951511 : 0 ≤ sc.τ / sc.T := by positivity
      exact mul_le_mul hr1 (mul_le_mul_of_nonneg_right w984532 w951511) (by positivity) (by positivity)
    · have w312784 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hsum : ((r : ℝ) + 1) * 3 ^     r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by
        rw [Finset.mul_sum]
        calc ∑ β, ((r : ℝ) + 1) * 3 ^ r * (Q' β : ℝ) ≤ ∑ _β : Φ × Fin (r + 1), Q α * (sc.T ^ (10 : ℕ))⁻¹ := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [le_mul_inv_iff₀ (by positivity)]
              nlinarith [hQ α β]
          _ = N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by simp [w902749]
      have w754179 : (sc.T ^ (10 : ℕ))⁻¹ = sc.T ^ (-(10 : ℝ)) := by
        rw [Real.rpow_neg w404670.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ w312784]
      calc ((r : ℝ) + 1) * 3 ^ r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := hsum
        _ ≤ a * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by gcongr
        _ = a * sc.T ^ (-(10 : ℝ)) * Q α := by rw [w754179]; ring
  have w360284 : ∀ α, dist (w.A.w420401 P ((J α).Y fun o => w177996 (A o) (w927692 v (lift (X o))) α))
      (w.v439092 P sc.n (g α) (E' α)) ≤ 3 / sc.T := fun α => w221389 α (E' α) (w783851 α) (w821947 α)
  have w539986 := (w834876 (E := fun α o => A o α)).1 hA
  have hA' : ∀ α, Loc fun o => A o α := fun α => (w539986.1 α).1
  have w352252 : w381257 Finset.univ (fun α => w920300.Pair.wt ρ₀ α • w.v439092 P sc.n (g α) (E' α)) ⊞₂
        w392675 (w.A.res P) (fun α o => A o α) (w920300.Pair.wt ρ₀) =
      (w.core P).v133105 (w381257 Finset.univ (fun α => w255659 (w.sys P h7) sc.n (w920300.Pair.wt ρ₀ α • g α) (E' α)) ⊞₂
        w392675 (w.core P).W' (fun α o => A o α) (w920300.Pair.wt ρ₀)) := by
    rw [Core.w046540, w883580.w544622 (w.core P), w883580.w124370 _ (w.core P) hA']
    congr 1
    congr 1
    funext α
    simp only [w178017.v439092, h7, ↓reduceDIte]
    rw [Cone.w524991 (w.sys P h7) (hst α) _ (w783851 α), Core.w460046]
  have w593114 := w814566 (w := w) P h7 sc.n ρ₀ hst hg (fun o => w211206 v (E₁ o)) A hI hU κ
  have w875556 := w250763 (w := w) P h7 sc.n v ρ₀ hst E₁ w371426 A hA
  have ht' : ((r : ℝ) + 1) * (2 * N * (sc.τ / sc.T)) ≤ sc.T ^ (-(84 : ℝ)) := by
    have w951511 : 0 ≤ sc.τ / sc.T := by positivity
    refine le_trans ?_ (w331029 w798747 w692773 w904120 sc.w126749 sc.w840497 w551961)
    have : 2 * (N : ℝ) * (sc.τ / sc.T) ≤ 2 * a * (sc.τ / sc.T) := by gcongr
    exact mul_le_mul hr1 this (by positivity) (by positivity)
  have w350467 : sc.T ^ (-(84 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_trans (one_le_pow₀ (by norm_num)) w798747) (by norm_num)
  have hD := w779132 (w := w) P sc.n v (w210353 ρ₀ g) (fun φ i => w491507 (hst (φ, i)) _)
    (ϱ := a) (fun φ i m μ => by
      simp only [w210353, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      have h1 : ((g (φ, i) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hg (φ, i) m μ
      have h2 := hwt (φ, i)
      simp only [w920300.Pair.wt] at h2
      have h3 : (0 : ℝ) ≤ ((g (φ, i) m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith [NNReal.coe_nonneg ((((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀))])
    E₁ E w371426 hE (t := 2 * N * (sc.τ / sc.T)) (by positivity) (le_trans ht' w350467) w607813
  have h12 : dist (w381257 Finset.univ (fun α => w920300.Pair.wt ρ₀ α •
        w.A.w420401 P ((J α).Y fun o => w177996 (A o) (w927692 v (lift (X o))) α)) ⊞₂
          w392675 (w.A.res P) (fun α o => A o α) (w920300.Pair.wt ρ₀))
      (w381257 Finset.univ (fun α => w920300.Pair.wt ρ₀ α • w.v439092 P sc.n (g α) (E' α)) ⊞₂
        w392675 (w.A.res P) (fun α o => A o α) (w920300.Pair.wt ρ₀)) ≤ a * a * 3 / sc.T := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w121177 _ _ _).trans ?_
    calc ∑ α ∈ Finset.univ, dist (w920300.Pair.wt ρ₀ α •
            w.A.w420401 P ((J α).Y fun o => w177996 (A o) (w927692 v (lift (X o))) α))
            (w920300.Pair.wt ρ₀ α • w.v439092 P sc.n (g α) (E' α))
        ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), a * (3 / sc.T) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [w903466.v039638]
          exact mul_le_mul (hwt α) (w360284 α) dist_nonneg (by linarith)
      _ = N * (a * (3 / sc.T)) := by simp [w902749]
      _ ≤ a * (a * (3 / sc.T)) := by gcongr
      _ = a * a * 3 / sc.T := by ring
  have w492433 : dist ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E₁ v ⊞₂ w922794 P ρ₀ A))
      ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A)) ≤
      dist ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E₁ v))
        ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v)) := by
    rw [Core.w046540, Core.w046540]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have w629812 : w381257 Finset.univ (fun α => w920300.Pair.wt ρ₀ α • w.v439092 P sc.n (g α) (E' α)) ⊞₂
        w392675 (w.A.res P) (fun α o => A o α) (w920300.Pair.wt ρ₀) =
      (w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E₁ v ⊞₂ w922794 P ρ₀ A) :=
    w352252.trans ((congrArg (w.core P).v133105 w593114).trans (congrArg (w.core P).v133105 w875556.symm))
  have w011886 : 0 ≤ (sc.n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have hk := w334682 w798747 w692773 (by positivity) ht' w011886 (w768970 P w572634)
  have w594813 : (Fintype.card Φ : ℝ) ≤ a := by
    refine le_trans ?_ w984532
    rw [w902749, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [show (0 : ℝ) ≤ Fintype.card Φ from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]
  have hz : (Fintype.card Φ : ℝ) * (4 * a * (r + 1) *
      w001460 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P)) ≤ 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by
    have w336326 : 0 ≤ w001460 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P) := Real.sqrt_nonneg _
    calc (Fintype.card Φ : ℝ) * (4 * a * (r + 1) * w001460 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P))
        ≤ a * (4 * a * (2 * a) * (2 * sc.T ^ (-(21 : ℝ)))) := by gcongr
      _ = 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by ring
  rw [w629812] at h12
  have hfin := w055059 w798747 w692773 w821773 h12 (le_trans (le_trans w492433 hD) hz)
  have w631905 := dist_triangle4 (w.A.w420401 P (w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A)))
    (w381257 Finset.univ (fun α => w920300.Pair.wt ρ₀ α •
        w.A.w420401 P ((J α).Y fun o => w177996 (A o) (w927692 v (lift (X o))) α)) ⊞₂
          w392675 (w.A.res P) (fun α o => A o α) (w920300.Pair.wt ρ₀))
    (w381257 Finset.univ (fun α => w920300.Pair.wt ρ₀ α • w.v439092 P sc.n (g α) (E' α)) ⊞₂
        w392675 (w.A.res P) (fun α o => A o α) (w920300.Pair.wt ρ₀))
    ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A))
  rw [w629812] at w631905
  have w694113 : w648824.v670591 sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [w694113]
  exact w631905.trans hfin


end w920300.v173046.w519231
