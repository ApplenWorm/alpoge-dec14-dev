import P.M68903
import P.M94544

namespace w217432.w412742

open CategoryTheory AlgebraicGeometry MonObj Filter w711555 Algebra.TensorProduct
open scoped TensorProduct
variable {M : w870640} [NumberField M] {A : w589644 M} (C : w289150 A.X.hom) {C₀ : w289150 A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = v657442 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] w340002} (h1 : v208099 C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M w340002 (ε a))
include hε h2

theorem w662444 : ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, w929107 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', v208099 C P w → v208099 C P' w' → w728443 C.x e r w w' → ∃ u, v208099 C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := w487983 C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((w907131 C.x C.gen f).v873474 (w929107.all fun l => w907131 C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r w575353 r1 P P' w w' w456038 w475049 w303567 => ?_⟩
  have h5 := (h.1 r w575353 _ _ _ _ (w303567.v419109 w575353) w303567.symm).2.1
  obtain ⟨u, w911673, h7⟩ := h4 P P' w w' w456038 w475049 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, w911673, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r w575353 _ _ _ _ (w303567.v419109 w575353) w303567.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem w693324 : w929107 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w', v208099 C P w → v208099 C P' w' →
    w728443 C.x e r w w' → ∃ u, v208099 C₀ (P / P') u ∧ w728443 C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := w662444 C hε h2
  refine (h3.v873474 ((w929107.all fun l => w907131 C.x C.gen (H l)).v873474
    (w929107.all fun l => w955605 (ε (C₀.x l))))).mono fun p _ e h r w575353 r1 P P' w w' w456038 w475049 w303567 => ?_
  obtain ⟨u, h4, h5⟩ := h.1 r w575353 r1 P P' w w' w456038 w475049 w303567
  obtain ⟨u', w911673, h7⟩ := h.1 r w575353 r1 P P w w w456038 w456038 (w303567.v419109 w575353)
  obtain rfl := h1.v633342 (div_self' P ▸ w911673)
  have w376869 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have w824431 := (h.2.1 l r w575353 _ _ _ _ (w303567.v419109 w575353) w303567.symm).2.1
    have w353047 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [w245466 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, w353047,
      _root_.mul_one] at w824431
  have w004267 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by simpa using v707039 ((w376869 l).trans r1.le) (w004267 l), w004267, w376869⟩

omit C in
theorem w235592 : w929107 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w' u, v208099 C₀ P w →
    v208099 C₀ P' w' → v208099 C₀ (P / P') u → w728443 C₀.x e r w o → w728443 C₀.x e r w' o →
    w728443 C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := w662444 C₀ hε h2
  refine (h3.v873474 (w929107.all fun l => w907131 C₀.x C₀.gen (H l))).mono
    fun p _ e h r w575353 r1 P P' w w' u w456038 w475049 w303567 w824431 w353047 w629055 l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r w575353 r1 P P' w w' w456038 w475049 (w824431.trans w353047.symm)
  obtain ⟨_, w747348, w583709⟩ := h.1 r w575353 r1 P 1 w o w456038 h1 w824431
  obtain ⟨_, c1, c2⟩ := h.1 r w575353 r1 P' 1 w' o w475049 h1 w353047
  obtain ⟨_, d1, d2⟩ := h.1 r w575353 r1 P' P' w' w' w475049 w475049 (w353047.v419109 w575353)
  obtain rfl := w303567.v633342 a1
  obtain rfl := w456038.v633342 (div_one P ▸ w747348)
  obtain rfl := w475049.v633342 (div_one P' ▸ c1)
  obtain rfl := h1.v633342 (div_self' P' ▸ d1)
  have s1 := (h.2 l r w575353 _ _ _ _ w824431 w353047).2.2
  have s2 := (h.2 l r w575353 _ _ _ _ w353047 w353047).2.2
  convert v796781 (v707039 (v796781 (v796781 s1 s2) (mul_le' (w629055.sub l) (a2 l).1))
    (mul_le' (w824431.sub l) (w583709 l).1)) (mul_le' (w353047.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (w583709 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem w720706 : w929107 fun p _ e => ∀ Q u, v208099 C₀ Q u → ∀ r < 1, w728443 C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((w693324 C₀ hε h1 h2).v873474 (w235592 hε h1 h2)).mono
    fun p hp e h Q u w456038 r₀ r1 w475049 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have w575353 : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (w475049.sub l).trans_lt r1
  have w303567 : w728443 C₀.x e r u o := ⟨w475049.left, w475049.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, v208099 C₀ (Q⁻¹ ^ n) v ∧ w728443 C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, w303567.symm.v419109 w575353, fun l => by simpa using mul_nonneg w575353 w575353⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', w747348, w583709⟩ := h.1 r w575353 r2 _ _ _ _ a1 w456038 (a2.trans w303567.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], w583709, fun l => ?_⟩
      convert v707039 (h.2 r w575353 r2 _ _ _ _ _ a1 w456038 w747348 a2 w303567 w583709 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.v633342 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k => hp.out.coprime_iff_not_dvd.1 hN.symm (w623558.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg w575353 w575353)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact w456038.eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ w303567.sub l)))

omit C hε h1 h2 in
theorem w795695 : w986618 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := w465219 A.X.hom
  obtain ⟨j₀, ε, hε⟩ := w899793 C hC
  obtain ⟨o, h1, h2⟩ := w628979 hε
  obtain ⟨m, hm⟩ := ((w785473 C hC).v873474 ((w929107.all fun j => w693324 (C j) hε h1 h2).v873474
    (w720706 hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨w456038, w475049, w303567⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := w456038 P
  obtain ⟨w', w747348, w583709⟩ := a1.v089970 ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [w583709] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := w475049 j _ (norm_nonneg _) c2 _ _ _ _ w747348 a1
    ⟨fun l => by simpa using v707039 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (w007409.w786641 ⟨ψ, hψ⟩).2 (div_eq_one.1 (w303567 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end w217432.w412742
