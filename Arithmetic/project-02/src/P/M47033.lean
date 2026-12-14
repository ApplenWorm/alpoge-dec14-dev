import P.M21775
import P.M64811

noncomputable section
namespace w439130.Flat.One
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888
open w439130.w000119
open w439130.w000119.w851393 (w293803)
open w439130.w000119.w851393.w453764 (w646525 w479713 w695577 w291047 w498630 w088814 w511500 w292141
  w743196 w316583 w579604 w584432 w435199)
open w357961.w080701 (w702044)

namespace w154991

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {m k : ℕ} {y w : WittVector p (v129527 K (w651650 ι m))}

private def w156835 (y w : WittVector p (v129527 K (w651650 ι m))) : MvPolynomial (w646525 m) K →ₐ[K] v129527 K (w651650 ι m) :=
  aeval (Sum.elim (fun v => y.coeff v.1.2) fun j => w.coeff j)

private theorem w486519 (I : v174850 (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) (![0, y * w] : w300491 p (Fin 2) (v129527 K (w651650 ι m))) (monomial I 1) =
      w156835 y w (ev K (w158898 2 (m + 1)) (w088814 p K m 1 0) (monomial I 1)) := by
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => ?_) _
  fin_cases l
  · simp [w300491.map, w088814]
  · show WittVector.truncate (m + 1) (y * w) =
      WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C 1 * w291047 p K m 0 * w498630 p K m))
    rw [map_one, one_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;> refine (w548559.w763967.2 fun j hj => ?_).symm
    · simp only [w291047, w156835, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [w498630, w156835, hj]

private theorem w909377 (d : w646525 m →₀ ℕ) :
    w156835 y w (monomial d 1) = ev K (fun _ : Fin 5 => m + 1) (fun _ => y) (monomial (w511500 d) 1) *
      ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [w156835, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [w511500]

private theorem w703510 {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w651650 ι m) K 1 (Γ * p ^ j / p ^ m))
    (d : w646525 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      w271546 p (w651650 ι m) K 1 (Γ * ((Finsupp.weight (w695577 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine w579604 (le_of_eq ?_)
    (w584432 Finset.univ _ _ fun j _ => w539713 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [w695577, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem w942560 (ρ : w300491 p κ (v129527 K (w651650 ι m))) (i₀ : κ) {a : v174850 fun _ : Fin 5 => m + 1}
    (h1 : 1 ≤ v957260 p 1 a) (hk : v957260 p 1 a ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (fun _ => ρ i₀) (monomial a 1) ∈ w783971 p K (m + 1) k ρ := by
  let f : v973332 (fun _ : Fin 5 => m + 1) → v973332 fun _ : κ => m + 1 := fun v => ⟨(i₀, v.1.2), v.2⟩
  have w795580 : v957260 p 1 (a.mapDomain f) = v957260 p 1 a := by
    rw [v957260, v957260, Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (h := fun v c => c • ((1 : κ → ℝ) v.1.1 * w269440 p v)) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  refine ⟨monomial (a.mapDomain f) 1, Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h1.trans w795580.ge
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact w795580.le.trans hk
  · rw [AlgHom.toLinearMap_apply, ← rename_monomial, ev, ev, aeval_rename]
    rfl

private theorem w172619 (ρ : w300491 p κ (v129527 K (w651650 ι m))) (i₀ : κ) {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w651650 ι m) K 1 (Γ * p ^ j / p ^ m)) (I : v174850 (w158898 2 (m + 1)))
    (h1 : 1 ≤ v957260 p 1 I) (hID : v957260 p 1 I ≤ D') (hD' : D' ≤ k) {Q : v129527 K (w651650 ι m)}
    (hQ : Q ∈ w271546 p (w651650 ι m) K 1 (Λ * (D' - v957260 p 1 I))) :
    Q * ev K (w158898 2 (m + 1)) (![0, ρ i₀ * w] : w300491 p (Fin 2) (v129527 K (w651650 ι m))) (monomial I 1) ∈
      w783971 p K (m + 1) k ρ * w271546 p (w651650 ι m) K 1 ((Λ + Γ) * D') := by
  have hrel := w292141 (K := K) (w := w479713 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero)
    (1 : WittVector p K) 0
  have w473490 := w292141 (K := K) (w := w695577 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j)
    (1 : WittVector p K) 0
  rw [w486519, (ev K (w158898 2 (m + 1)) (w088814 p K m 1 0) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (w158898 2 (m + 1)) (w088814 p K m 1 0) (monomial I 1)).coeff d) =
      (ev K (w158898 2 (m + 1)) (w088814 p K m 1 0) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have w795580 : v957260 p 1 (w511500 d) = v957260 p 1 I := by rw [w316583, w743196 hrel I hd]
  have w666838 := w703510 hw d
  rw [w743196 w473490 I hd] at w666838
  rw [hm, map_smul, w909377, mul_smul_comm, mul_comm Q, mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
    (w942560 ρ i₀ (w795580 ▸ h1) (w795580 ▸ hID.trans hD')) (w579604 ?_ (w294710 w666838 hQ)))
  nlinarith [w073840 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end

theorem w386171 {p : ℕ} [Fact p.Prime] {ι κ : Type} {m k : ℕ} (ρ : κ → MvPolynomial ι ℤ) (i₀ : κ)
    (P : v129527 (w702044 p) (w158898 2 (m + 1))) (x : w300491 p (Fin 2) (w090445 p (m + 1) ι)) (w : WittVector p (w090445 p (m + 1) ι))
    (D' Λ Γ : ℝ) (hP : P ∈ w271546 p _ (w702044 p) 1 D') (hD' : D' ≤ k) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p (w651650 ι m) (w702044 p) 1 (Λ * p ^ j / p ^ m))
    (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w651650 ι m) (w702044 p) 1 (Γ * p ^ j / p ^ m)) :
    ev (w702044 p) _ (x + ![0, Flat.symbol p (m + 1) (ρ i₀) * w]) P -
        w293803 p (w702044 p) m P x ![0, Flat.symbol p (m + 1) (ρ i₀) * w] ∈
      w783971 p (w702044 p) (m + 1) k (fun i => Flat.symbol p (m + 1) (ρ i)) * w271546 p (w651650 ι m) (w702044 p) 1 ((Λ + Γ) * D') := by
  rw [v393700 x _ P (subset_refl _), w293803,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => v957260 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ v957260 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : v957260 p 1 I ≤ D'
  · exact w172619 (fun i => Flat.symbol p (m + 1) (ρ i)) i₀ hΛ hΓ hw I h1 hID hD'
      (w435199 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (w780248 I hP))
  · have w579418 : D p (w702044 p) I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : v957260 p 1 a ≤ D' - v957260 p 1 I := w780248 I hP ha
      rw [not_le] at hID
      linarith [w073840 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [w579418, map_zero, zero_mul]
    exact zero_mem _

end w154991
end w439130.Flat.One
