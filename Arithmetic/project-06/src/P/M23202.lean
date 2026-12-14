import P.M29530
import P.M64811

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119.w851393 (w293803)
open w439130.w000119.w851393.w453764 (w646525 w479713 w695577 w291047 w498630 w088814 w511500 w292141
  w743196 w316583 w579604 w584432 w435199)

namespace w453764

section w156835
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)}
  {w : WittVector p (v129527 K (w049505 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def w156835 (r : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (w : WittVector p (v129527 K (w049505 r m))) :
    MvPolynomial (w646525 m) K →ₐ[K] v129527 K (w049505 r m) :=
  aeval (Sum.elim (fun v => (w479220 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem w119584 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (w300491.map (w156835 p K m r ρ w : MvPolynomial (w646525 m) K →+* v129527 K (w049505 r m)) (w088814 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] : w300491 p (Fin 2) (v129527 K (w049505 r m))) l) := by
  fin_cases l
  · simp [w300491.map, w088814]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * w291047 p K m j₀ * w498630 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * w479220 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine w548559.w763967.2 fun j hj => ?_
    · simp [w156835]
    · simp only [w291047, w156835, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [w498630, w156835, hj]

theorem w486519 (I : v174850 (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) (![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] : w300491 p (Fin 2) (v129527 K (w049505 r m)))
        (monomial I 1) =
      w156835 p K m r ρ w (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)) := by
  rw [w968919, w480998 (fun l => (w119584 l).symm)]

theorem w909377 (d : w646525 m →₀ ℕ) :
    w156835 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [w156835, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [w511500]

theorem w703510 {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : w646525 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      w271546 p (w049505 r m) K 1 (Γ * ((Finsupp.weight (w695577 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine w579604 (le_of_eq ?_)
    (w584432 Finset.univ _ _ fun j _ => w539713 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [w695577, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end w156835

section w119037
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)} {w : WittVector p (v129527 K (w049505 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem w937907 {d : w646525 m →₀ ℕ} (h1 : 1 ≤ v957260 p 1 (w511500 d)) (hk : v957260 p 1 (w511500 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) ∈ w635708 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem w172619 {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m)) (I : v174850 (w158898 2 (m + 1)))
    (h1 : 1 ≤ v957260 p 1 I) (hID : v957260 p 1 I ≤ D') (hD' : D' ≤ k) {Q : v129527 K (w049505 r m)}
    (hQ : Q ∈ w271546 p (w049505 r m) K 1 (Λ * (D' - v957260 p 1 I))) :
    Q * ev K (w158898 2 (m + 1))
        (![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] : w300491 p (Fin 2) (v129527 K (w049505 r m))) (monomial I 1) ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := w292141 (K := K) (w := w479713 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have w473490 := w292141 (K := K) (w := w695577 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [w486519, (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have w795580 : v957260 p 1 (w511500 d) = v957260 p 1 I := by rw [w316583, w743196 hrel I hd]
  have w666838 := w703510 hw d
  rw [w743196 w473490 I hd] at w666838
  rw [hm, map_smul, w909377, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (w937907 (w795580 ▸ h1) (w795580 ▸ hID.trans hD'))
    (w579604 ?_ (w294710 w666838 hQ)))
  nlinarith [w073840 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end w119037

end w453764

open w453764 in
theorem w089507 : w453764 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [v393700 x _ P (subset_refl _), w293803,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => v957260 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ v957260 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : v957260 p 1 I ≤ D'
  · exact w172619 hΛ hΓ hw I h1 hID hD'
      (w435199 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (w780248 I hP))
  · have w579418 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : v957260 p 1 a ≤ D' - v957260 p 1 I := w780248 I hP ha
      rw [not_le] at hID
      linarith [w073840 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [w579418, map_zero, zero_mul]
    exact zero_mem _

end w439130.w906888.w042895.w851393
