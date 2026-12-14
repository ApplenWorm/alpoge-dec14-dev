import P.M69025
import P.M74487

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w430338 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (ρ : R →+* S) {p : R[X]}
    (hp : p.Monic) : (p.map ρ).discr = ρ p.discr := by
  have := ρ.domain_nontrivial
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · rw [eq_one_of_monic_natDegree_zero hp h, Polynomial.map_one, ← C_1, ← C_1, discr_C, discr_C, map_one]
  · have h₁ := resultant_deriv (natDegree_pos_iff_degree_pos.1 h)
    have h₂ := resultant_deriv (f := p.map ρ) (natDegree_pos_iff_degree_pos.1 (by rwa [hp.natDegree_map]))
    rw [hp.natDegree_map, derivative_map, resultant_map_map, h₁, (hp.map ρ).leadingCoeff, hp.leadingCoeff] at h₂
    simp only [map_mul, map_pow, map_neg, map_one, mul_one] at h₂
    exact ((isUnit_one.neg.pow _).mul_left_cancel h₂).symm

theorem w486150.v633342 (hF : w443776) (hD : w042939) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    {u v : w209440 k d} (hA : w060579 A γ) (hk : 0 < k) (hu : w486150 φ f u) (w573381 : w486150 φ f v) : u = v := by
  refine Prod.ext ((hF A γ k φ f hA hk hu.1 hu.2.1).2.1.unique hu.2.2.1 w573381.2.2.1) (w268233 ?_)
  exact (hD A γ k φ f hA hk hu.1 hu.2.1).1.unique ⟨w714236 _, hu.2.2.2⟩ ⟨w714236 _, w573381.2.2.2⟩

theorem w093213 : w566644 := by
  intro cl w733344 fl dl w460362 w357546 g k d P S G C a a' hk hg hd hC hc ha ha'
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, fun _ => hS _, fun _ => hS _, hS _, fun p => isEmptyElim p⟩
  obtain ⟨C₀, hC₀, w428092⟩ := w357546 g P S G C hC hc
  obtain ⟨c, hc₀, H⟩ := w460362 g k d hk hd
  let a₀ : Fin k → S := fun j => ⟨_, ha j⟩
  let w519931 : Fin (k + 1) → S := fun j => ⟨_, ha' j⟩
  obtain ⟨h₁, h₂⟩ := ((cl g S C₀ hC₀).2.2.2.1 k hg (shift C₀ k a₀)).2 ⟨_, rfl⟩
  obtain ⟨h₃, h₄⟩ := ((cl g S C₀ hC₀).2.2.2.1 (k + 1) (hg.trans k.le_succ) (shift C₀ (k + 1) w519931)).2 ⟨_, rfl⟩
  obtain ⟨e, D, hD⟩ := H S C₀ _ _ hC₀ h₁ h₃ h₂ h₄
  let b : Fin d → S := fun i => (c : ℂ)⁻¹ • D.coeff i
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  refine ⟨fun p => (fun i => ev p (e i), fun i => ev p (b i)), fun i => (e i).2, fun i => (b i).2, ?_, fun p => ?_⟩
  · let q : S[X] := X ^ d + ∑ i : Fin d, Polynomial.C (b i) * X ^ (i : ℕ)
    have hq : ∀ p, (v730958 fun i => ev p (b i)).discr = ev p q.discr := fun p => by
      rw [← w430338 (ev p) (monic_X_pow_add (degree_sum_fin_lt b))]
      simp only [v730958, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    simp only [hq]
    exact q.discr.2
  · rw [← w428092 p]
    intro φ f hφ hf v
    obtain ⟨u, hu, he, hb⟩ := hD (ev p) φ f (hφ.trans (w939556 C₀ (ev p) a₀)) (hf.trans (w939556 C₀ (ev p) w519931))
    have h : u = (fun i => ev p (e i), fun i => ev p (b i)) := Prod.ext he (funext fun i => by
      have h := congrArg (coeff · i) hb
      simp only [coeff_map, coeff_C_mul, w572725] at h
      change _ = (c : ℂ)⁻¹ * ev p (D.coeff i)
      rw [h, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hc₀)])
    exact ⟨fun w573381 => (w573381.v633342 fl dl (w733344.1 g _ ((cl g S C₀ hC₀).2.2.2.2 ℂ (ev p)).1) hk hu).trans h,
      fun w573381 => w573381.trans h.symm ▸ hu⟩

end w439130.w705092.w742786
