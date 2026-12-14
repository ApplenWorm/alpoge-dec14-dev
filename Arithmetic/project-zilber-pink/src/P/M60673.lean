import P.M33731
import P.M44305
import P.M92134
import P.M83926
import P.M86979
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w175273.T
open Matrix w581521 w581521.L w581521.w234091 w581521.w234091.w544874 w581521.w234091.w236753 w228282.LT.w605654 w892357
open w810138 (v460876 w613553)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] w399838.A

open Polynomial in
theorem w511838 {R : ℕ} {c : ℤ} (h : w399838.w123946 R (c : ℚ)) : |c| ≤ R := by
  obtain ⟨P, p0, -, b, e⟩ := h
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨Q, q, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P p0 0
  generalize rootMultiplicity 0 P = k at q
  rw [map_zero, sub_zero] at q n
  replace e : P.eval c = 0 := Int.cast_injective (α := ℚ) ((aeval_algebraMap_apply_eq_algebraMap_eval c P).symm.trans (e.trans Int.cast_zero.symm))
  rw [q, eval_mul, eval_pow, eval_X, mul_eq_zero_iff_left (pow_ne_zero k c0)] at e
  have := b (0 + k)
  rw [q, coeff_X_pow_mul] at this
  exact (Int.le_of_dvd (abs_pos.2 (mt X_dvd_iff.2 n)) ((abs_dvd _ _).2 ((dvd_abs _ _).2 (IsRoot.dvd_coeff_zero e)))).trans this
theorem w606759 {μ : Type} [Fintype μ] {n X : ℕ} {M : Matrix μ (Fin n) ℤ} (inj : ∀ s, M *ᵥ s = 0 → s = 0) {s : Fin n → ℤ}
    (hM : ∀ i j, |M i j| ≤ X) (ht : ∀ i, |(M *ᵥ s) i| ≤ X) (j) : |s j| ≤ (n.factorial * (Fintype.card μ * (X * X)) ^ n : ℕ) := by
  have d : (Mᵀ * M).det ≠ 0 := fun z => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine v0 (inj v (dotProduct_self_eq_zero.1 ?_))
    have := congrArg (v ⬝ᵥ ·) e
    simp only [dotProduct_zero] at this
    rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  have b (f t : μ → ℤ) (p : ∀ i, |f i| ≤ X) (q : ∀ i, |t i| ≤ X) : |∑ i, f i * t i| ≤ (Fintype.card μ * (X * X) : ℕ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * X) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
  have a := det_le (A := (Mᵀ * M).updateCol j ((Mᵀ * M) *ᵥ s)) (abv := AbsoluteValue.abs)
    (x := ((Fintype.card μ * (X * X) : ℕ) : ℤ)) fun i k => by
      rw [updateCol_apply, ← mulVec_mulVec]
      split_ifs
      exacts [b _ _ (hM · i) ht, b _ _ (hM · i) (hM · k)]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Fintype.card_fin,
    AbsoluteValue.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul] at a
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (a.trans_eq (by push_cast; rfl))
theorem w527758 {α : Type} {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {x : Fin n → α} {x' : Fin n' → α} (P : α → Prop) :
    (∀ i, P (w426023 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  ⟨fun h => ⟨fun i => by simpa [w426023] using h (e (.inl i)), fun i => by simpa [w426023] using h (e (.inr i))⟩, fun h i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    exacts [by simpa [w426023] using h.1 i, by simpa [w426023] using h.2 i]⟩
theorem w107190 {g n : ℕ} (b : Fin n → v460876 g ℤ) (a : w295602 n ℤ) (p q) : v153280 ℤ b a p q = ∑ i, a i * b i p q := by
  rw [w845736, Matrix.sum_apply]; rfl
theorem w333269 {g R : ℕ} {B : w892357 g} {b : Fin B.w878712.n → v460876 g ℤ} (s : w837530.w753068 B R) (ρ : B.ρ = v153280 ℚ b) (i p q) : |b i p q| ≤ R := by
  have := s.2.2.2 i p q
  rw [ρ, w875959] at this
  exact w511838 this

variable {g : ℕ} {B B' : w892357 g} {B₂ : w892357 (g + g)} {E₂ : w063846} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.w878712.n → v460876 g ℤ} {b' : Fin B'.w878712.n → v460876 g ℤ} {b₂ : Fin B₂.w878712.n → v460876 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : w779333 e e₂ b b' b₂ Λ)
include h
theorem w779333.v115716 {R : ℕ} (w774495 : w399838.w524132 R) (hg : g ≤ R) (n1 : B.w878712.n ≤ R) (w570428 : B'.w878712.n ≤ R) (w074350 : B₂.w878712.n ≤ R) (s1 : ∀ i p q, |b i p q| ≤ R)
    (s2 : ∀ i p q, |b' i p q| ≤ R) (w624511 : ∀ i p q, |b₂ i p q| ≤ R) (i k) : |Λ i k| ≤ w399838.A 9 R := by
  obtain ⟨a, d, a', d', w⟩ := w069986 (e₂ := e₂) (Pi.single k (1 : ℤ))
  have o : ∀ j, |(Pi.single k 1 : w295602 E₂.n ℤ) j| ≤ (1 : ℕ) := fun j => by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨s, u, v⟩ := h.ex ℤ a d a' d'
  rw [← w] at u
  rw [w, w527758 (|·| ≤ ((1 : ℕ) : ℤ)), w527758 (|·| ≤ ((1 : ℕ) : ℤ)), w527758 (|·| ≤ ((1 : ℕ) : ℤ))] at o
  have : R ≤ R := le_rfl
  have r1 : ((1 : ℕ) : ℤ) ≤ w399838.A 9 R := Int.ofNat_le.2 (w399838.w693945.w220534 w774495 (by decide))
  have m (t : w295602 B₂.w878712.n ℤ) (p : w613553 (g + g) × w613553 (g + g)) : (of (fun (p : w613553 (g + g) × w613553 (g + g)) j => b₂ j p.1 p.2) *ᵥ t) p =
      v153280 ℤ b₂ t p.1 p.2 := (Finset.sum_congr rfl fun j _ => mul_comm (b₂ j p.1 p.2) (t j)).trans (w107190 b₂ t p.1 p.2).symm
  rw [show Λ i k = w426023 B₂.e s (w426023 e d d') i by rw [← u]; simp]
  refine (w527758 (|·| ≤ (w399838.A 9 R : ℤ))).2 ⟨fun j => (w606759 (X := R * (1 * R))
    (M := of fun (p : w613553 (g + g) × w613553 (g + g)) j => b₂ j p.1 p.2) (fun t z => h.m₂.inj ((Matrix.ext fun p q =>
      (m t (p, q)).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => (w624511 ..).trans (Int.ofNat_le.2 ?_))
      (fun p => ?_) j).trans (Int.ofNat_le.2 ?_),
    (w527758 (|·| ≤ (w399838.A 9 R : ℤ))).2 ⟨fun j => (o.1.2 j).trans r1, fun j => (o.2.2 j).trans r1⟩⟩ i
  · rw [one_mul]; exact Nat.le_mul_self R
  · rw [m, v, w371625, reindex_apply, submatrix_apply]
    rcases (w228282.w694113 g g).symm p.1 with x | x <;> rcases (w228282.w694113 g g).symm p.2 with y | y
    · exact (congrArg abs (w107190 b a x y)).trans_le ((w475849.w236842 o.1.1 (s1 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ n1)))
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · exact (congrArg abs (w107190 b' a' x y)).trans_le ((w475849.w236842 o.2.1 (s2 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ w570428)))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem w779333.w275838 (l : w228282.w326116) (G : w228282.w486896) (x : w037870) (w942729 : w399838.w651187.w349564) {R₀ R : ℕ} (w774495 : w399838.w524132 R) (sz : w399838.w693945.w117227 B₂.E R) (n₂ : E₂.n ≤ R)
    (hA : ∀ i k, |Λ i k| ≤ R) (re : w399838.w889363 E₂ R₀) (w222901 : w399838.w509102 E₂ R₀ R) : ∃ c ≤ w399838.A 36 R, ∀ U N y, E₂.w496948 U y → E₂.v699124 U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.v699124 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, _, ha⟩ := w942729 B₂.E R w774495 sz
  obtain ⟨k, w091031, hk⟩ := w399838.w693945.w817717 ((C E₂.n * (C R * (C R * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk w091031
  have : R ≤ R := le_rfl
  refine ⟨k, w091031.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, q⟩ := re y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (v286093.v159054 x.lv x.w599009 t o).1
  obtain ⟨v, w165243⟩ := ((x.w924829 E₂ _ _ o').2.1 N).1 (v286093.w497516 t d)
  have s : w591806 (U.map (w430843 γ).mulVecLin) (R * N ^ 2) := w006108.w487574 w165243 o' fun i => Submodule.subset_span ⟨(w165243.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast w222901 _ _ N v q o' w165243 j i⟩
  obtain ⟨N', nb, w807418⟩ := (ha _ (E₂.n * (R * (R * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (w475849.v777704 s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (v286093.w680328 _ _).symm, fun i => w475849.w236842 (hA i) v⟩))).1 _
    (h.w779527.w831843 (fun w => by rw [w439373, h.w059037]) (h.w861585 l o'.1) o')
  obtain ⟨η, i, j⟩ := h.v905798 G.f.w079153 G.f.w586532 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert v286093.w497516 i w807418 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (w430843 γ⁻¹), show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 γ).2, one_mulVec]
omit h

theorem w479842 (a : w481439) (x : w037870) (w942729 : w399838.w651187.w349564) {F : ℕ → ℕ} (w779923 : w399838.w265480 F) (re : w399838.w883958 F) : w837530.w300439 F^[6] := by
  intro g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd
  obtain ⟨b, ρ, m⟩ := w326895 B.w979631
  obtain ⟨b', ρ', m'⟩ := w326895 B'.w979631
  obtain ⟨b₂, ρ₂, m₂⟩ := w326895 B₂.w979631
  obtain ⟨Λ, h⟩ := w688832 p p₂ m m' m₂
  have u (R) := (w837530.w576097 w779923 R).le
  have w780697 := (u R).trans (u _)
  have w020741 : w399838.w224615 E₂ (F R) := ⟨sd.1.trans (u R), ⟨sd.2.1.1.trans (u R), fun i j k => (sd.2.1.2 i j k).trans (Int.ofNat_le.2 (u R))⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := sd.2.2 j; ⟨P, a, b.trans (u R), fun i => (c i).trans (Int.ofNat_le.2 (u R)), d⟩⟩
  obtain ⟨c, w246440, hc⟩ := h.w275838 a.l a.G x w942729 (R := F (F R)) (sd.1.trans w780697) ⟨s₂.2.2.1.2.1.1.trans w780697, fun i k m =>
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s₂.2.2.1.2.1.2 i k m))).trans w780697⟩ (sd.2.1.1.trans w780697)
    (fun i k => (h.v115716 sd.1 hg s.2.1.2.1.1 s'.2.1.2.1.1 s₂.2.1.2.1.1 (w333269 s ρ) (w333269 s' ρ') (w333269 s₂ ρ₂) i k).trans
      (Int.ofNat_le.2 ((w779923.le R).trans (u _)))) (re E₂ R sd).1 (re E₂ _ w020741).2.1
  refine fun G => ⟨_, fun N y o d => (hc G N y o d).imp fun _ q => ⟨q.1.trans (Nat.pow_le_pow_right (by omega)
    (w246440.trans (w837530.w283641 w779923 4 _))), q.2⟩, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, w066881⟩ := (w505129 _ _).1 u.1
  refine and_congr ((w105584 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (w105584 B m1) (w105584 B' w066881))).symm))
    (and_congr h.w779527.v121055 ?_)
  rw [h.v687841 a.l m1 w066881, ← w439373]
  exact h.w779527.v509008
theorem w155923 {F G : ℕ → ℕ} (h : w837530.w300439 F) (l : ∀ R, F R ≤ G R) : w837530.w300439 G := fun g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U =>
  (h g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U).imp fun _ q => ⟨fun N y o d => (q.1 N y o d).imp fun _ q =>
    ⟨q.1.trans (Nat.pow_le_pow_right (by omega) (l R)), q.2⟩, q.2⟩
theorem w293136 (a : w481439) (x : w037870) (w942729 : w399838.w651187.w349564) : w837530.w161625 := fun _ _ p =>
  w155923 (w479842 a x w942729 p.w779923.tow265480 p.red) (w837530.w805401 p.w779923.tow265480 (by norm_num))
end w175273.T
