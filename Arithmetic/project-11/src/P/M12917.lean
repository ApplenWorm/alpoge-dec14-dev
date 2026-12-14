import P.M46214
import P.M44118
import P.M01690
import P.M81211

noncomputable section
namespace w403962.w233010.w854193
open w439130
open MvPolynomial w357961.w560388.w846893

namespace w980101

variable {K : Type} [Field K] {m : ℕ}

def w520191 {m : ℕ} (v : Fin 3) (w : v973332 (w158898 2 (m + 1))) : v973332 fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

def w730377 (m : ℕ) (j : Fin 2) (v : Fin 3) : v129527 K (w158898 2 (m + 1)) →ₐ[K] v129527 K fun _ :
    Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (w520191 v w) else 0

theorem w567384 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2)
    (v : Fin 3) (y : w300491 p (Fin 3) S)
    (Q : v129527 K (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) (Pi.single j (y v) : w300491 p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (w730377 m j v Q) := by
  have h : (ev K (w158898 2 (m + 1)) (Pi.single j (y v) : w300491 p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (w730377 m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, w695311, w730377, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, w695311]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

theorem w022579 (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3)
    (I : v174850 (w158898 2 (m + 1))) :
    w730377 (K := K) m j v (monomial I 1) ∈ w548977 p (fun _ : Fin 3 => m + 1) K 1 (v957260 p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show v957260 p 1 (0 : v174850 (w158898 2 (m + 1))) = 0 from map_zero _]
    simpa using w595802 (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0)
        (Q := (0 : v129527 K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, w763942, w270500.w221478]
    refine w256183 ?_ ih
    rw [w730377, aeval_X]
    split_ifs with hw
    · have h := w270500.w236240 (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (w520191 v w) n
      have w672845 : w269440 p (w520191 v w) = w269440 p w := rfl
      simpa [w672845] using h
    · rw [zero_pow hn]
      exact zero_mem _

end w980101
open w980101

theorem w591879 : w650546 := by
  classical
  intro w484628 w795580 p _ K _ r m N G k v e g P hk hP w573381 hg
  obtain ⟨ψ, w727592, w117169, w747953⟩ := w484628 p K r m v e
  obtain ⟨w717103, w413458⟩ := w795580 p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have w942730 : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have w624311 : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) +
      ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) *
        ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : v129527 K fun _ : w937576 r => m + 1} {γ γ' : ℝ}, Q ∈ w271546 p _ K 1 γ → γ ≤ γ' →
      Q ∈ w271546 p _ K 1 γ' := fun h hγ => w606670.2 fun a ha => (w606670.1 h a ha).trans hγ
  have hI0 : ∀ I : v174850 (w158898 2 (m + 1)), 0 ≤ v957260 p 1 I := fun I => w073840
      (fun _ => zero_le_one) I
  rw [w747953 P, v393700 _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← w968919 ψ, w567384 (![0, 1, 0] v) v (w601466 p K r m)]
  have w758293 : D p K I P ∈ w271546 p _ K 1 N :=
    w606670.2 fun a ha => (w606670.1 (w780248 I hP) a ha).trans (by linarith [hI0 I])
  have w526915 := w717103 v ((e : ℕ) + 1) N (D p K I P) hN w758293
  have w969555 := w022579 (K := K) p (![0, 1, 0] v) v I
  by_cases h1 : 1 ≤ v957260 p 1 I
  · by_cases hIN : v957260 p 1 I ≤ N
    · have w532567 : ev K _ (w601466 p K r m) (w730377 m (![0, 1, 0] v) v (monomial I 1)) ∈
          w783971 p K (m + 1) k (w601466 p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (w601466 p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact w910113.2 fun a ha => (w423200.1 w969555 a ha).symm ▸ h1
        · refine w606670.2 fun a ha => ?_
          rw [w423200.1 w969555 a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right w532567)
        (mono (w117169 _ _ (by positivity) w526915) (by nlinarith))
    · have hz : D p K I P = 0 := by
        by_contra w713276
        obtain ⟨a, ha⟩ := support_nonempty.2 w713276
        have h2 := w606670.1 (w780248 I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM : ∀ a ∈ (ev K _ (w296434 p K m v ((e : ℕ) + 1)) (D p K I P)).support,
        p ^ m * G ≤ a (v514491 m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * v957260 p 1 I ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m :=
        w201001.1 w573381 I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * v957260 p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (v514491 m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := w270500.w524617 hM
    have w914978 : R ∈ w271546 p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine w606670.2 fun b hb => ?_
      have hs : Finsupp.single (v514491 m) (p ^ m * G) + b ∈
          (ev K _ (w296434 p K m v ((e : ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := w606670.1 w526915 _ hs
      rw [w763942] at h5
      linarith [w073840 (p := p) (dep := w158898 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (v514491 m) (p ^ m * G))]
    have w896707 : ev K _ (w601466 p K r m) (w730377 m (![0, 1, 0] v) v (monomial I 1)) ∈
        w271546 p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      w413458 1 _ zero_le_one (w606670.2 fun a ha => (w423200.1 w969555 a ha).le.trans h1.le)
    have hU : w199037 p (fun _ : w937576 r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, w199037, aeval_X]
      simp [w317477, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, w727592, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (w294710 (w117169 _ R (by positivity) w914978) w896707) hbound)

end w403962.w233010.w854193
