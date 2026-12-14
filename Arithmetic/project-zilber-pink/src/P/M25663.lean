import P.M53170
import P.M68345

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w323815
open Matrix Polynomial w581521.w380013 w581521.w380013.K w581521.w380013.H Complex
open w933418 (w940399 v159054 v083616 v921748)
variable {D : w063846} {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {δ : w427199 D.n ℚ}
theorem w841818 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) (w109143 : w851932.w851079) (sp : w399838.w424436.w864606 ℱ) (w145165 : w399838.w424436.w121271 ℱ) (sep : w399838.w424436.w973852 ℱ) : w399838.M.w836032 (w399838.w733626 ℱ) := fun D c 𝔱 R w007793 => by
  classical
  have b := w007793.2.1
  have := w983202.v157470 w007793.1.1
  have := w007793.1.2.1.1
  obtain ⟨δ₀, ⟨⟨h1, h2, h3⟩, -, s, -⟩, sq, t, P, hP⟩ := sep D 𝔱 c R ⟨w007793.1.1, w007793.1.2.1⟩ (w007793.w105799 sp).2.2.1 ⟨b.1, fun a =>
    (b.2.1 a).trans (forall₂_congr fun a' _ => by rw [L.w605519, neg_eq_zero])⟩
  have f₀ := w828527 b.1.2.2 h3
  have w766565 := b.1.1
  have i := mul_nonsing_inv _ h2.isUnit
  have h4 := (w109143 D c b.1.1 δ₀⁻¹ (L.w954675.v308409 h1.1 i) (isUnit_nonsing_inv_det _ h2.isUnit).ne_zero (w828527 b.1.2.2 fun a m => by
    rw [← h3 a m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec, h3 a m])).1.2.2
  have al : ∀ b ∈ w025910 δ₀, w399838.w123946 (ℱ (ℱ R)) b := fun b m => by
    have e : Polynomial.aeval b δ₀.charpoly = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero δ₀.minpoly_dvd_charpoly (w509458.1 m)
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, eval_charpoly] at e
    obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine (w145165 _ (Fin D.n) (show 65536 ≤ ℱ R by omega) ((Fintype.card_fin _).trans_le (by omega))).2 (δ₀.map (algebraMap ℚ ℂ)) b x
      (fun i j => w399838.M.w718058 (sq i j)) x0 ?_
    rw [sub_mulVec, sub_eq_zero] at e
    rw [← e]; ext; simp [mulVec_diagonal]
  have hN : ∀ p (v : v921748 p), p.Prime → ¬ p ∣ Nat.factorial (ℱ (ℱ (ℱ R))) → ∀ t ∈ w025910 δ₀ ∪ Finset.image₂ (fun x y => (x - y)⁻¹) (w025910 δ₀) (w025910 δ₀), t ∈ v.V :=
    fun p v hp n => have l := not_le.1 (mt hp.dvd_factorial.2 n)
      Finset.forall_mem_union.2 ⟨fun t m => w399838.M.w815837 (w399838.M.w288929 (al t m)) hp v, Finset.forall_mem_image₂.2 fun x m y m' =>
        w399838.M.w815837 (w399838.M.w288929 (w399838.w060607.w128281 (w983202.w392811 (al x m) (al y m')))) hp v⟩
  have := w983202.v236714 (ℱ (ℱ (ℱ R))) le_rfl
  refine ⟨Nat.factorial (ℱ (ℱ (ℱ R))), δ₀, by omega, ⟨Nat.factorial_pos _, h1, δ₀⁻¹, h4, mul_eq_one_comm.1 i, i, fun k l => ⟨w399838.M.w262743 (sq k l).up,
    w399838.M.w262743 (w983202.w543616 sq (mul_eq_one_comm.1 i) ((Fintype.card_fin _).trans_le (by omega)) (by omega) l k).up⟩⟩, f₀,
    fun p v m δ hp n ⟨⟨j, u⟩, w780697, _, w991243⟩ => ⟨w828527 b.1.2.2 w780697, fun σ E k f q => ?_⟩⟩
  obtain ⟨hS, hD⟩ := Finset.forall_mem_union.1 (hN p v hp n)
  obtain ⟨Q, rfl⟩ := t δ ⟨u.2.1, (isUnit_det_of_right_inverse (w518282 u)).ne_zero, w780697⟩
  have cm : ∀ t ∈ v.V, C t ∈ (mapRingHom v.V.subtype).range := fun t m => ⟨C ⟨t, m⟩, map_C _⟩
  have : ∀ r : ℂ → ℂ, ∃ R : v.V[X], R.map v.V.subtype = Lagrange.interpolate (w025910 δ₀) id fun b => if r b ∈ v.V then r b else 0 :=
    fun r => show _ ∈ (mapRingHom v.V.subtype).range from Lagrange.interpolate_apply (w025910 δ₀) id _ ▸ sum_mem fun x m =>
      mul_mem (cm _ (by split_ifs <;> simp [*])) (prod_mem fun y m' => have := Finset.mem_of_mem_erase m'
        mul_mem (cm _ (Finset.forall_mem_image₂.1 hD x m y this)) (sub_mem ⟨X, map_X _⟩ (cm _ (hS y this))))
  choose R hR using fun w : Fin 3 => this fun b => p * aeval b Q / p ^ (2 - w : ℕ)
  have it : ∀ R : v.V[X], v.V.subtype.mapMatrix (aeval k R) * E = E * aeval (v083616 δ₀) (R.map v.V.subtype) := fun R => by
    induction R using Polynomial.induction_on with
    | C a => ext; simp [algebraMap_eq_diagonal, diagonal_map, mul_comm]
    | add _ _ a a' => simp only [map_add, Polynomial.map_add, Matrix.add_mul, Matrix.mul_add, a, a']
    | monomial j a h =>
      rw [pow_succ', mul_left_comm, map_mul, map_mul, Polynomial.map_mul, map_mul (aeval (v083616 δ₀)), Matrix.mul_assoc, h, map_X, aeval_X, aeval_X,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, q]
      rfl
  refine ⟨of fun a a' => aeval k (R (σ.w a)) a a', show (p : ℂ) • (E * v083616 _) = v.V.subtype.mapMatrix (_ * _) * E from mulVec_injective
    (funext ((w084669 s).ext (f := mulVecLin _) (f' := mulVecLin _) fun b m z e => funext fun a => ?_))⟩
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e1 : v083616 (aeval δ₀ Q) *ᵥ z = _ := w087108 e Q
  have e2 := congrFun (congrArg (· *ᵥ z) (it (R (σ.w a)))) a
  simp only [← mulVec_mulVec, w047870 (A := v083616 δ₀) e, hR, coe_aeval_eq_eval, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    show eval b _ = _ from Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) m] at e2
  rw [mulVecLin_apply, mulVecLin_apply, smul_mulVec, ← mulVec_mulVec, e1, mulVec_smul, map_mul,
    RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  erw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  refine Eq.trans ?_ (congrArg (_ * ·) e2).symm
  by_cases n : (E *ᵥ z) a = 0
  · simp [n]
  obtain ⟨κ, w456038, w475049⟩ := w021575 w766565 f (hP ▸ w047870 (A := v083616 δ₀) e P) n
  have := w991243 z κ _ (fun q => n (by rw [q, mulVec_zero]; rfl)) (by
    rw [L.w758509, smul_mulVec, ← w456038, mul_smul, ← w047870 (A := v083616 δ₀) e P, ← hP]; rfl) e1
  have v0 := (Valuation.pos_iff v.V.valuation).2 p0
  have w := (σ.w a).2
  rw [if_pos ((v.V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_mul, map_pow, this, ← zpow_one_add₀ v0.ne', ← zpow_natCast, ← zpow_sub₀ v0.ne']
    exact zpow_le_one₀ v0 v.lt.le (by omega)))]
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]
  field_simp
end w581521.w323815
