import P.M85094
import P.M52390
import P.M34645
import P.M66790
import P.M84186

set_option autoImplicit false
noncomputable section
namespace w399838.K.w536022
open MvPolynomial w581521.W w581521.W.w438850 w581521.w632733.A w581521.w926680.w386578
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {e Δ : ℕ} [IsDomain (w682062 Y 1 z)]

theorem w267802 (hd : w943908 Y 1 z e Δ) : ∃ a : Option (Fin (e + 1)) × κ → ℂ, w768082 Y z a := by
  classical
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => w284578 Y 1 z (X i)) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, w085608, f1, -, f2⟩ := v655071 hd 1 (fun o => o.elim (X i) (w384715 M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (w499282 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from w612158] at f1
    have := w353225 (w284578 Y 1 z) (w297871.2 f2)
    simp only [w880139] at this
    exact ⟨F, w085608, f1, this⟩) Finset.univ
  refine ⟨fun p => p.1.elim 0 fun j => M j p.2, fun T t s => gen T fun i => m T t (fun j => ?_) i (Finset.mem_univ i)⟩
  simpa [w384715, w743629, L] using s j

theorem w083519 (hd : w943908 Y 1 z e Δ) {γ : Fin (e + 1) → w682062 Y 1 z} (hγ : AlgebraicIndependent ℂ γ) {R : ℕ} (r1 : 16 ≤ R) (r2 : e + 1 ≤ R)
    (w080042 : Δ * (e + 1) ^ e ≤ R) : ∃ δ ≤ Δ * (e + 1) ^ e, ∃ D : MvPolynomial κ ℂ, D.IsHomogeneous δ ∧ w284578 Y 1 z D ≠ 0 ∧
      ∀ x, (v099498 (w284578 Y 1 z)).IsIntegralElem x → ∃ (m : ℕ) (c T : Fin m → _), (∀ a, (T a).totalDegree ≤ (ack 5)^[7] R + R ∧
        w164460 (w284578 Y 1 z) (T a) D) ∧ x = v099498 (w284578 Y 1 z) (∑ a, T a * c a) / v099498 (w284578 Y 1 z) D := by
  obtain ⟨a, nn⟩ := w267802 hd
  let _ := (aeval (w743629 Y z a) : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) (w682062 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) (w682062 Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 (w251442 _ _ hγ nn 0).1
  have : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) (w682062 Y 1 z) := ⟨nn.int⟩
  have : Algebra.FiniteType ℂ (w682062 Y 1 z) := .of_surjective (w284578 Y 1 z) w549769
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin (e + 1)) ℂ) (w682062 Y 1 z)
  have : Module.Finite (MvPolynomial (Fin (e + 1)) ℂ) (w682062 Y 1 z) := Algebra.IsIntegral.finite
  obtain ⟨b, hb⟩ := w397363 (P := MvPolynomial (Fin (e + 1)) ℂ) (fun i => w284578 Y 1 z (X i)) fun T hT => gen (T.restrictScalars ℂ) hT
  obtain ⟨-, n, n1, H, w097175, w269440⟩ := v182749 hd _ hγ 1 (L (w120991 a b)) (fun o => by rw [w612158]; exact w999481 _ o) nn
  have tr : ∀ H, (optionEquivLeft ℂ _ H).aeval (w284578 Y 1 z (L (w120991 a b) none)) = w284578 Y 1 z (aeval (L (w120991 a b)) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have hb := hb (w284578 Y 1 z (L (w120991 a b) none)) (by
    simp only [L, map_sum, algebraMap_smul, ← smul_eq_C_mul, map_smul]
    rfl) (v099498 (w284578 Y 1 z) (L (w120991 a b) none)) rfl
  have w542239 := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (e + 1)) ℂ) (w284578 Y 1 z (L (w120991 a b) none))
  have ir := minpoly.irreducible w542239
  have z0 := (tr H).trans ((w269440 H).2 dvd_rfl)
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic w542239) w097175.mon (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd w542239 z0) (by
    obtain ⟨F, hF⟩ := (optionEquivLeft ℂ _).surjective (minpoly (MvPolynomial (Fin (e + 1)) ℂ) (w284578 Y 1 z (L (w120991 a b) none)))
    rw [← hF]
    exact map_dvd _ ((w269440 F).1 (by rw [← tr, hF, minpoly.aeval]))))] at hb ir
  have t2 : ∀ H, (optionEquivLeft ℂ _ H).aeval (v099498 (w284578 Y 1 z) (L (w120991 a b) none)) = v099498 (w284578 Y 1 z) (aeval (L (w120991 a b)) H) := fun H =>
    (Polynomial.aeval_algebraMap_apply _ _ _).trans (congrArg _ (tr H))
  have fa : ∀ g, v099498 (w284578 Y 1 z) (aeval (fun j => L a (some j)) g) = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ g := fun g =>
    (congrArg (algebraMap (w682062 Y 1 z) _) (comp_aeval_apply _ (w284578 Y 1 z) g)).trans (IsScalarTower.algebraMap_apply _ (w682062 Y 1 z) _ g).symm
  have no := w026523 (b := (ack 5)^[7] R) (v099498 (w284578 Y 1 z) (L (w120991 a b) none)) _ r1 (by simpa using r2) (FaithfulSMul.algebraMap_injective _ _)
    w097175.mon ir (by rw [w097175.deg]; omega) (fun i => (w097175.co i).totalDegree_le.trans (by omega)) ((t2 H).trans (w322674.2 ((w269440 H).2 dvd_rfl))) le_rfl
  rw [← w940483, t2] at hb no
  refine ⟨n - 1, by omega, _, w516044 (w120991 a b) (IsHomogeneous.pderiv (i := none) (φ := H) (by
    simpa only [w612158, mul_one, IsHomogeneous] using w097175.hom)), fun e0 => ?_, fun x ⟨p, p1, p2⟩ => ?_⟩
  · have h1 := map_dvd (optionEquivLeft ℂ _) ((w269440 _).1 e0)
    have h2 := (w097175.deg ▸ w097175.pos).ne'
    rw [w940483] at h1
    exact h2 (Polynomial.derivative_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  have hx : IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) x := isIntegral_trans (A := w682062 Y 1 z) x
    ⟨p.map (w284578 Y 1 z).toRingHom, p1.map _, (Polynomial.eval₂_map _ _ _).trans p2⟩
  obtain ⟨g, rfl⟩ := hb x hx
  obtain ⟨m, c, w, rfl⟩ := Submodule.mem_span_set'.1 (no g hx)
  refine ⟨m, fun t => aeval (fun j => L a (some j)) (c t), fun t => ∑ i, aeval (fun j => L a (some j)) ((w t).1 i) *
    L (w120991 a b) none ^ (i : ℕ), fun t => ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add
      ((w673750 (fun j => w999481 a _) _).trans ((w t).2.2 i)) (((w999481 _ _).pow _).totalDegree_le.trans ?_)), ?_⟩, congrArg (· / _) ?_⟩
  · have := i.2.trans_eq w097175.deg
    omega
  · obtain ⟨q, w087246, w105579⟩ := (w t).2.1
    refine ⟨q.map (aeval fun j => L a (some j)).toRingHom, w087246.map _, ?_⟩
    rw [Polynomial.eval₂_map, show RingHom.comp _ _ = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ from RingHom.ext fa]
    simpa only [map_sum, map_mul, map_pow, fa, Algebra.smul_def] using w105579
  · simp only [map_sum, map_mul, map_pow, fa, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_mul]; ring

theorem w948172 : w902830 fun e Δ => (ack 5)^[8] (Δ * (e + 1) ^ e + e + 16) := by
  intro e Δ A κ _ Y z w403806 hd ⟨M, ind⟩
  have : IsDomain (w682062 Y 1 z) := w515554 w403806 (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨δ, w930011, D, d, d0, h⟩ := w083519 (Y := Y) (z := z) (R := Δ * (e + 1) ^ e + e + 16) hd ((w390991 (g := L fun p => M p.1 p.2) (w999481 _)).2 (by
    simp only [w547439]; exact ind)) (by omega) (by omega) (by omega)
  have zc : ∀ y ∈ Y, ∀ l : ℂ, l • z y ∈ w065886 Y 1 z := fun y m l P hP => hP _ ⟨y, m, l, by simp [funext_iff]⟩
  refine ⟨δ, D, w930011, d, by simpa using mt (w400578 d).2 d0, fun k f i P Q ⟨H, h1, h2, h3⟩ hP hQ ⟨y₀, m₀, q₀⟩ hf => ?_⟩
  have q0 : w284578 Y 1 z Q ≠ 0 := fun c => q₀ ((w400578 hQ).1 c y₀ m₀)
  obtain ⟨m, j, c, T, t1, t2⟩ := w053376 (fun P => w401284) w669053 d d0 h hP hQ q0 ((w960392 q0).2 ⟨H, h1, w392670.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * z y o) = l • z y by simp [funext_iff], ← Polynomial.eval₂_at_apply,
      show eval (l • z y) P = eval (l • z y) Q * (l ^ k * f y) by rw [w615984 hP, w615984 hQ, ← hf y hy]; ring]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ ((w933133.w269974 (RingHom.id ℂ) (fun m => (h2 m).1) l (f y) (z y)).trans
      (mul_eq_zero_of_right _ (h3 y hy))))⟩)
  refine ⟨m, j, c, T, fun a => ?_, fun y hy q => mul_right_cancel₀ q ?_⟩
  · obtain ⟨a1, a2, a3, w560602, w531508⟩ := t1 a
    obtain ⟨G, g1, g2⟩ := (w960392 d0).1 w531508
    refine ⟨a1.trans ?_, a2, a3, w560602, w581521.w569026.w725121.hint g1 fun y hy l w702372 => ?_⟩
    · have : _ ≤ _ := Function.id_le_iterate_of_id_le (f := ack 5) (fun n => (lt_ack_right 5 n).le) 7 (Δ * (e + 1) ^ e + e + 16)
      exact ((Nat.add_le_add_left this _).trans ((two_mul _).ge.trans (Nat.le_add_right _ 3))).trans
        ((w075445 2 _).2.trans (Function.iterate_succ_apply' _ 7 _).ge)
    · have := (v648556 (eval (l • z y)) G (T a) D (by rw [w615984 d]; exact mul_ne_zero (pow_ne_zero _ w702372) hy.2)).1
        (w401284.1 g2 _ (zc y hy.1 l))
      rwa [w615984 d, w615984 w560602, pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ w702372), mul_div_assoc] at this
  · have := w401284.1 t2 _ (zc y hy 1)
    simp only [one_smul, map_sub, map_mul, map_sum, ← hf y hy] at this
    linear_combination this

end w399838.K.w536022
