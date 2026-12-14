import P.M36808
import P.M96017
import P.M55147
import P.M98036

noncomputable section
namespace w403962.w897473
open Polynomial

section Level
variable {K : Type} [Field K]

private theorem w278586 {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra w713276
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact w713276 (by rw [← hu, w509001]; exact h hu0)

private theorem w728117 {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (w814969 a j : ℤ)) e) :
    (v545052 K h).IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ)) e := by
  have hw : (fun v => (w804696 a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (w814969 a j : ℤ) := by
    funext j
    simp [w804696]
  exact w278586 (hw ▸ hh)

private theorem w853543 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (v545052 K h) =
      v545052 K (MvPolynomial.pderiv i h) := by
  unfold v545052
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

private theorem w621584 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (v545052 K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [v545052]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [v545052, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

private theorem w789493 (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    w388448 p K (v545052 K h) = v545052 K (MvPolynomial.pderiv 1 h) := by
  rw [w147091, w853543, w621584, mul_zero, sub_zero]

private theorem w069792 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (w385885 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1)
      - f ^ (p - 1) * MvPolynomial.pderiv j f) :
    w388448 p K (∑ j, v545052 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
      v545052 K C0) = -(v545052 K f ^ (p - 1) * w388448 p K (v545052 K f)) := by
  have w462571 (u : w292256 K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [w789493, w147091]
  simp only [map_add, Derivation.leibniz, w853543, w621584, w385885,
    map_pow, MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, w462571]
  simp [v545052]
  ring

end Level

section Point
variable {K : Type} [Field K]

theorem w527456 {a N : ℕ} {G : (w439130.D.w387038 K)[X]}
    (hG : w439130.D.w042895 a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 :=
  w916418 hG hi

private theorem w041970 {φ : w439130.D.w387038 K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (w754740 d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

private theorem w903071 {H : (w439130.D.w387038 K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K}
    (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [w041970 hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

private theorem w597088 (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

theorem w937672 (Δ : w439130.D.w387038 K) (t0 : K) : (w206176 Δ).eval t0
    = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (w597088 t0) Δ

private theorem w407081 (H : (w439130.D.w387038 K)[X]) (t0 s0 : K) :
    w640416 (w295700 H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [w640416, w295700, eval_map, ← coe_evalRingHom, hom_eval₂, w597088,
    coe_evalRingHom, eval_C]

private theorem w361204 (ξ : Fin 3 × Fin 2 → K) (H : (w439130.D.w387038 K)[X]) :
    MvPolynomial.eval ξ (v545052 K (w324745 H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [v545052, MvPolynomial.eval_rename, w324745, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

private theorem w107225 (c : w439130.D.w387038 K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

private theorem w859592 (H : (w439130.D.w387038 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (w324745 H) = w324745 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [w324745, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [w324745, w324745, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w107225, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

theorem w623083 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N : ℕ}
    {w486039 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : w789119 p K a N w486039 C0)
    (hw : (w324745 w486039).IsWeightedHomogeneous (w814969 a) (a * N))
    (hA : w193718 p a N (w295700 (w486039.map (MvPolynomial.map w186276))) b
      (w087833 C0)
      (w206176 (w439130.D.v163401 (w486039.map (MvPolynomial.map w186276)) (derivative
        (w486039.map (MvPolynomial.map w186276))))))
    (hΔ : (w439130.D.v163401 (w486039.map (MvPolynomial.map w186276)) (derivative (w486039.map
      (MvPolynomial.map w186276)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    w388448 p K (w922048 p K w486039 1) = -(v545052 K (w324745 (w486039.map
      (MvPolynomial.map w186276))) ^ (p - 1) *
      w388448 p K (v545052 K (w324745 (w486039.map (MvPolynomial.map w186276))))) ∧
    (w388448 p K (v545052 K (w324745 (w486039.map
      (MvPolynomial.map w186276))))).IsWeightedHomogeneous
      (w804696 a p) (a * (N - 1)) ∧
    (v545052 K (w324745 (w486039.map
      (MvPolynomial.map w186276)))).IsWeightedHomogeneous (w804696 a p) (a * N) ∧
    (w922048 p K w486039 1).IsWeightedHomogeneous (w804696 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (v545052 K (w324745 (w486039.map
      (MvPolynomial.map w186276)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (w439130.D.v163401 (w486039.map
        (MvPolynomial.map w186276)) (derivative (w486039.map (MvPolynomial.map w186276))))
          ≠ 0 →
      w640416 (w295700 (w486039.map (MvPolynomial.map w186276))) (ξ (2, 0) / ξ (0, 0)) (ξ
        (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (w206176 (w439130.D.v163401 (w486039.map (MvPolynomial.map w186276)) (derivative
        (w486039.map (MvPolynomial.map w186276))))).eval (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (w388448 p K (v545052 K (w324745 (w486039.map
        (MvPolynomial.map w186276))))) ≠ 0) := by
  set G := w486039.map (MvPolynomial.map w186276)
  obtain ⟨_, _, _, hD⟩ := hL.w622568
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.w981559
  have w083233 := w160218 (w186276 (p := p) (K := K)) w486039
  have hf : (MvPolynomial.map w186276 (w324745 w486039)).IsWeightedHomogeneous
      (fun j => (w814969 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (w877881 _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have w537358 : w922048 p K w486039 1 = ∑ j, v545052 K (MvPolynomial.pderiv j
      (MvPolynomial.map w186276 (w324745 w486039)) ^ p) * MvPolynomial.X (j, 1) +
      v545052 K C0 := hL.w147215
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← w083233, w537358]
    exact w069792 p _ C0 hL.w589898
  · rw [← w083233, w789493, ← w877881]
    convert w728117 (p := p) (w814287 hf 1) using 1
    simp [w814969, Nat.cast_sub hN]
    ring
  · rw [← w083233, ← w877881]
    exact w728117 hf
  · rw [w537358, ← w877881]
    refine (w706588 _ _ fun j _ => ?_).add
      (w728117 ((w877881 _ _ _).2
        hL.w986610))
    convert (w728117 (p := p)
      ((w814287 hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (w804696 a p v : ℤ)) (j, 1))
      using 1
    simp [w804696]
    ring
  · intro h0 hx w247915
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have w344235 : ∀ i, G.coeff i ≠ 0 → (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have w999028 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i w999028, Nat.mul_le_mul_left a w999028⟩
    have w643909 : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨w736480 hG i,
        not_lt.1 fun h => hi (w916418 hG h)⟩
    have hat : w640416 (w295700 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [w361204, hy, w903071 w344235 hx] at h0
      rw [w407081]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (w206176 (w439130.D.v163401 G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [w937672]
      rw [w041970 hΔ hx] at w247915
      exact right_ne_zero_of_mul w247915
    refine ⟨hat, hd, ?_⟩
    rw [w789493, w859592, w361204, hy,
      w903071 w643909 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← w407081, w295700, ← derivative_map, ← w295700]
    obtain ⟨q, hq⟩ := hA.w577594
    have hE := congrArg (fun u : K[X][X] => w640416 u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [w640416, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end w403962.w897473
