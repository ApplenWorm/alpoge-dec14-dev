module

public import P.M13618
public import P.M00099

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w863757

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983
open w357961.w560388 v767560 w920300.w138643

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem w179134 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w909958 x y
  have hi := (abs_le.1 (w248048 x y)).2
  have h2 : w225675 (x ⊞₂ y) ^ 2 ≤ (w225675 x + w225675 y) ^ 2 := by
    rw [h]; nlinarith [w603083 x, w603083 y]
  exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity [w603083 x, w603083 y]) two_ne_zero).1 h2

private theorem w375955 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w179134 _ _).trans (add_le_add le_rfl ih)

private theorem w184771 {A : w131897 → ∀ α, ZMod (Q α)} (hA : w369767 A) {z : ℝ} (hz : ∀ α, Real.log (Q α) ≤ z) :
    H A ≤ Fintype.card (Φ × Fin (r + 1)) * z := by
  rw [w369767.H hA, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
  calc ∑ α, Real.log (Q α) ≤ ∑ _α : Φ × Fin (r + 1), z := Finset.sum_le_sum fun α _ => hz α
    _ = Fintype.card (Φ × Fin (r + 1)) * z := by simp

theorem w370448 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, w849085 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (w463900 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α)) (w493827 : w369767 (v908891 X A))
    (P : Nat.Primes) (w572634 : P ∈ sc.ω.S)
    (E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : w369767 E)
    (w669738 : ∀ α, v780494 (fun o => E o α ≠ w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    w225675 (w334957 (w := w) P sc.n (w210353 ρ₀ g) E v) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      w225675 (w922794 (w := w) P ρ₀ A) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      -(w648824.v670591 sc 3 * w225675 (w922794 (w := w) P ρ₀ A)) ≤
        w530770 (w334957 (w := w) P sc.n (w210353 ρ₀ g) E v) (w922794 (w := w) P ρ₀ A) := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P w572634
  set t := w334957 (w := w) P sc.n (w210353 ρ₀ g) E v with ht
  set p := w922794 (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with w633793
  set u := sc.T ^ (1 / 1000 : ℝ) with w428303
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) ≤ sc.T := zero_le_one.trans w857782
  have hu1 : 1 ≤ u := Real.one_le_rpow w857782 (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hu3 : u ^ 3 ≤ sc.T ^ (1 / 200 : ℝ) := by
    rw [w428303, ← Real.rpow_natCast, ← Real.rpow_mul w404670]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hu2 : u ^ 2 ≤ sc.T ^ (1 / 200 : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hu3
  have w391890 : u * u ≤ sc.T := by
    rw [w428303, ← Real.rpow_add (zero_lt_one.trans_le w857782)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w680897 : (ϱ : ℝ) ≤ u := by rw [w633793]; push_cast; exact hρ
  have hcard : (Fintype.card (Φ × Fin (r + 1)) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    rw [hcard]
    have h0 : (0 : ℝ) ≤ Fintype.card Φ := by positivity
    nlinarith
  have hA : w369767 A := w063112.w949131 w493827
  have hX : Loc X := w493827.1.comp Prod.fst
  have w611673 : Indep A X := (w369767.v255836 w493827).symm
  have ha : ∀ φ, w192414 sc.n (w210353 ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have w041845 : ∀ φ i, ∀ μ ∈ v383305 (P : ℕ), w210353 ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  have w279836 : H A ≤ u * u :=
    (w184771 hA w463900).trans (mul_le_mul_of_nonneg_right hnm hu0)
  have w707145 : ∀ {Γ : Type} (Z : w131897 → Γ), Loc Z → w704569 Z A → w225675 (w851296 (w.core P).W' Z) ≤ u := by
    intro Γ Z w512847 w155338
    rw [← Real.sqrt_sq (w603083 _), w761826 w512847]
    calc √(H Z) ≤ √(u * u) := Real.sqrt_le_sqrt ((w899499 hA.1 w155338).trans w279836)
      _ = u := Real.sqrt_mul_self hu0
  have hpn : w225675 p ≤ u ^ 2 := by
    rw [hp]
    unfold w922794
    refine (w179134 _ _).trans ?_
    rw [w889675]
    have h1 : w225675 (w381257 (Finset.range r) fun i => w851296 (w.core P).W' fun o => w242337 i (A o)) ≤ r * u := by
      refine (w375955 _ _).trans ?_
      calc ∑ i ∈ Finset.range r, w225675 (w851296 (w.core P).W' fun o => w242337 i (A o))
          ≤ ∑ _i ∈ Finset.range r, u :=
            Finset.sum_le_sum fun i _ => w707145 _ (hA.1.comp (w242337 i)) (fun o o' h => congrArg (w242337 i) h)
        _ = r * u := by simp
    have h2 := w707145 A hA.1 (fun o o' h => h)
    calc w225675 (w381257 (Finset.range r) fun i => w851296 (w.core P).W' fun o => w242337 i (A o)) +
          ρ₀ * w225675 (w851296 (w.core P).W' A) ≤ r * u + ρ₀ * u := by gcongr
      _ = ((r : ℝ) + ρ₀) * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
  have w011886 : (sc.n : ℝ) * Real.log P ≤ u := by
    have w768970 := (sc.w694196 P w572634).2
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.prop.pos
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := by gcongr
      _ ≤ u := w890153.2.1
  have hsq : √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by
    have hx1 : 1 ≤ ((r : ℝ) + 1) * u := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    calc √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P)
        ≤ √((((r : ℝ) + 1) * u) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Fintype.card_fin, mul_assoc]
          push_cast
          calc ((r : ℝ) + 1) * (sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by gcongr
            _ ≤ (((r : ℝ) + 1) * u) ^ 2 := by nlinarith
      _ = ((r : ℝ) + 1) * u := Real.sqrt_sq (by positivity)
  have w313712 : ∀ φ, w225675 (w497057 (w.sys P h7) sc.n (w210353 ρ₀ g φ) (fun o l => E o (φ, l)) v) ≤
      ϱ * (((r : ℝ) + 1) * u) := by
    intro φ
    have w512847 := w101682 P sc.n hE φ
    cases v with
    | none =>
      refine (w883580.Cone.w555798 (w.sys P h7) (fun i => ha φ (Fin.rev i))
        (fun i μ hμ => w041845 φ (Fin.rev i) μ hμ) w512847).trans ?_
      gcongr
    | some z =>
      refine (w883580.Cone.w555798 (w.sys P h7) (ha φ) (w041845 φ) (w954222 P sc.n w512847 z)).trans ?_
      gcongr
  have w147913 : w225675 t ≤ u ^ 3 := by
    rw [ht]
    unfold w334957
    simp only [h7, ↓reduceDIte]
    refine (w375955 _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ => w313712 φ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card Φ : ℝ) * (ϱ * (((r : ℝ) + 1) * u)) = (Fintype.card Φ * ((r : ℝ) + 1)) * ϱ * u := by ring
      _ ≤ u * u * u := by
          gcongr
          rw [← hcard]; exact hnm
      _ = u ^ 3 := by ring
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have w399197 : ∀ g' : w328301, w205776 g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, w864002 P sc.n h7 _ ha v hE g', dist_comm]
    refine (w487622 P sc.n h7 _ ha w041845 v hE (hE.w205776 g')).trans ?_
    have hs := w201666 w890153 P w572634 hnm X hX E hE w669738 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := w865409 X w399197
  have hqp : 0 ≤ w530770 q p := by
    rw [hp]
    unfold w922794
    refine le_trans ?_ (w828581 q _ _)
    have h1 : ∀ i, w530770 q (w851296 (w.core P).W' fun o => w242337 i (A o)) = 0 := fun i =>
      (w075432 (w611673.symm.mono (fun o o' h => h) (fun o o' h => congrArg (w242337 i) h)) hqX).2
    have h2 : w530770 q (w851296 (w.core P).W' A) = 0 := (w075432 w611673.symm hqX).2
    have h3 := w667358 q (Finset.range r) fun i => w851296 (w.core P).W' fun o => w242337 i (A o)
    simp only [h1, Finset.sum_const_zero] at h3
    rw [w659468, h2, mul_zero]
    linarith
  have w341945 : η ≤ w648824.v670591 sc 3 := by
    have he := sc.w126749
    have w728137 : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
      (mul_le_mul hΦ w680897 (by positivity) hu0).trans w391890
    have h1 := w920300.w648824.w261272.w852755 w890153
    have h13 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 3 := by
      unfold w648824.v670591
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w376869 : η = 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
    rw [w376869]
    have w820765 : 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 8 * (sc.T * sc.e) := by
      rw [mul_assoc]; gcongr
    have w706548 : 0 ≤ sc.T * sc.e := by positivity
    have w860464 : 1000 * (sc.T * sc.e) ≤ w648824.v670591 sc 1 := by rw [← mul_assoc]; exact h1
    linarith
  have hdist : dist t q ≤ w648824.v670591 sc 3 := by rw [dist_comm]; exact hqt.trans w341945
  refine ⟨w147913.trans hu3, hpn.trans hu2, ?_⟩
  have hd := (abs_le.1 (w366186 p t q)).1
  rw [w044525 p q] at hd
  rw [w044525 t p]
  have hpn0 := w603083 p
  nlinarith

end w920300.v173046.w863757
