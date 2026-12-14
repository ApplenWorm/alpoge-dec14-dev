import P.M29530
import P.M85380

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w439130.w000119.w851393 (w039448)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w549669 (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) : (w207692 p K r m g₀ θ v).coeff 0 ∈ w271546 p (w049505 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (w317477 p (w049505 r m) K l).coeff 0 ∈ w271546 p (w049505 r m) K 1 (1 / p ^ m) := fun l => by
    simpa using w439130.w000119.w851393.w685179.w605954 (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (w317477 p (w049505 r m) K w667447.v198511).coeff 0 -
      C ((θ u).coeff 0) * (w317477 p (w049505 r m) K w667447.w136368).coeff 0 ∈ w271546 p (w049505 r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using w294710 (w439130.w000119.w851393.w685179.w879107 ((θ u).coeff 0)) (hu _))
  have w728137 := w439130.w000119.w851393.w538738.w285005 (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at w728137
  rw [← WittVector.constantCoeff_apply]
  simp only [w207692, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine w439130.w000119.w851393.w685179.w579604 ?_
    (w294710 (w439130.w000119.w851393.w685179.w879107 (g₀.coeff 0)) w728137)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard w527694.le

theorem w590686 (hP : w787366) (hH : w453764) : w068351 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG w106157 hN w732115 hΛ hΓ hx0 hx1 w642418
  set y := w207692 p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
    ![WittVector.teichmuller p c * w317477 p (w049505 r m) K w667447.w136368,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * w317477 p (w049505 r m) K w667447.w136368) + Y * w] with hx
  set e : w300491 p (Fin 2) (v129527 K (w049505 r m)) := ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] with he
  have w269974 : c ^ N₀ * ev K _ (w454515 p K r m) P = ev K _ (x + e) P := by
    rw [← w039448 p K (w158898 2 (m + 1)) _ (w454515 p K r m) c N₀ P w106157]
    refine congrArg (fun f => f P) (w480998 (K := K) (dep := w158898 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * w454515 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, w454515, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, w454515, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show w158898 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have w462571 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have w539582 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (w439130.w000119.w851393.w068351.w265441 w106157 hN) w732115 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) w642418
  have w744135 : c ^ (p ^ m * D - N₀) ∈ w271546 p (w049505 r m) K 1 ((m + 1) * q * D) := by
    have h1 := w539713 (w539713 (w549669 r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine w439130.w000119.w851393.w685179.w579604 ?_ h1
    have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have w745764 : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ w527694]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left w745764 (by positivity)
  have hmul := w439130.w000119.w851393.w068351.w413573 w744135 w539582
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, w462571, mul_assoc (c ^ (p ^ m * D - N₀)), w269974, ← mul_sub]
  exact hmul

end w439130.w906888.w042895.w851393
