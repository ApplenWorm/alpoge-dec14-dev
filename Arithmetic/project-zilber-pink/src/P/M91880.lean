import P.M73849
import P.M15518

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w441269.S
open Matrix Complex w581521.L w581521.LT.M
open W (w039537 w093127 w137743 w997872)
open w926680 (w871141 w373212 w697109)
open LT.A (w509195 v921748)
open Top.U (w972854 w246276)
variable {D : w063846} {J : w295602 D.n ℝ} {E : w559729} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ}
  {z : w427199 m ℝ} {n : w509195 → ℤ} {K : w032377 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : w509195 → w892880 ι} {c : w427199 m ℂ}

open NormedSpace in
theorem w182430 {k : ℕ} {L : w148367 k} {J y : w295602 k ℝ} {t : w427199 k ℝ} (w513829 : J ∈ w715738 L) (hy : y ∈ v202846 L J) (b : w954675 L t) (s : t * t = 1)
    (u : t *ᵥ J = J) (v : t *ᵥ y = y) : ∃ Y, t *ᵥ Y = Y ∧ y = exp (ad L ℝ Y) *ᵥ J := by
  obtain ⟨Y, p, -, rfl⟩ := (w764984 _ L J w513829).2.2.2.2.2.1 y hy
  replace p : w581521.L.w728383 L J Y := by
    replace p : (1 + ad L ℝ J ^ 2) *ᵥ Y = 0 := p
    rw [w581521.L.w728383, w178655, add_mulVec, smul_mulVec, eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans p), one_mulVec]
    module
  obtain ⟨c⟩ := w240553 (w396750 w513829) (p.sym w513829)
  have k : ∀ x, t *ᵥ x = x → Commute t (w178655 L x) := fun x e => by
    have := b.w178655 s (y := x)
    rw [e] at this
    exact ((congrArg (· * t) this).trans (by rw [mul_assoc, s, mul_one])).symm
  have q := (k _ u).mul_right (k _ v)
  rw [p.v728589 w513829 rfl, (w623490 c).2, ← map_mul] at q
  have i : Set.InjOn (Real.exp ∘ Neg.neg * Real.exp ∘ Neg.neg) c.s := fun x _ y _ e =>
    neg_injective (Real.exp_injective ((mul_self_inj (Real.exp_pos _).le (Real.exp_pos _).le).1 e))
  have w : Commute t (ad L ℝ Y) := by
    rw [← c.id, c.ext id (Polynomial.aeval _ (Lagrange.interpolate c.s _ id)) fun x m => by
      rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval, Lagrange.eval_interpolate_at_node _ i m],
      ← Polynomial.aeval_algHom_apply]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℝ _) q
  exact ⟨Y, w304938 w513829 (by rw [b.w819044 s, w.eq, mul_assoc, s, mul_one]), rfl⟩
theorem w387770 (R : w254209 D J E h ν 𝔪 ρ) {U t} (A : w691908 ρ (w514042 U) t) : t * t = 1 := ext_iff_mulVec.2 fun x => w963875 R (by
  rw [← mulVec_mulVec, ← w232996, ← w232996, one_mulVec, ← mul_one (ρ _), ← w960172 U, ← mul_assoc, A, mul_assoc, A, ← mul_assoc, w960172,
    one_mul])
theorem w177021 {U t x} (A : w691908 ρ (w514042 U) t) (e : w871141 t *ᵥ x = x) (σ : w509195) : ρ (σ ∘ x) * v424999 U = v424999 U * ρ (σ ∘ x) :=
  w879955.1 (by rw [← A, ← w374940, e])
open NormedSpace in
theorem w045892 : w395064 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M w123794 U t e N N' lv A iso w737277 r cp w731930 tr => by
  obtain ⟨K, γ, α, δ, k⟩ := v457408 M
  have R := M.w744206.1
  have q := w461786 r
  have s := w387770 R A
  obtain ⟨e1, e2, w694113⟩ := k.w865818 r
  have fx : ∀ x, w871141 t *ᵥ x = x → w373212 ϱ x * w871141 e = w871141 e * w373212 ϱ x := fun x u => k.f.ext ((k.w343542 x).mul q) (q.mul (k.w343542 x)) fun σ => by
    simpa only [map_mul, w831643] using! congrArg (v388347 σ) (w177021 A u σ.symm)
  refine ⟨⟨e1, e2, w694113, fun x => ⟨fun u => w484738 ?_, fun u => w963875 R ?_⟩⟩, fun c u v => w484738 ?_, fun y hy ty => ?_⟩
  · rw [w709852, w709852, w149111, fx _ (by rw [w232996, u])]
  · have : ρ (w972854 ℂ x) * v424999 U = v424999 U * ρ (w972854 ℂ x) :=
      k.f.inj ((k.w343542 (w972854 ℂ x)).mul q) (q.mul (k.w343542 (w972854 ℂ x))) (by rw [← w149111, ← w709852, u, w709852]) (.refl ℂ)
    rw [← w232996, ← mul_one (ρ _), ← w960172 U, ← mul_assoc, A, ← w879955.2 this, mul_assoc, w960172, mul_one]
  · obtain ⟨X, w⟩ := k.w729349 (c := w871141 c) (by rw [← w709852, u, w709852])
    have w' := Q.v343061 (w (.refl ℂ))
    rw [w709852, w709852]
    refine k.f.ext (w'.mul q) (q.mul w') fun σ => ?_
    rw [← w831643 σ U, w123134, ← map_mul, ← map_mul]
    refine congrArg _ (cp _ fun Y y b => smul_right_injective _ (two_ne_zero' ℂ) ?_)
    obtain ⟨x, rfl, -⟩ := R.lift Y y
    have g : (2 : ℂ) • ρ x = ∑ l, x l • ρ (w972854 ℂ ((1 + t) *ᵥ Pi.single l 1)) := by
      simp only [← w232996, w174784]
      refine Eq.trans ?_ (w208015 (ρ ∘ₗ (w871141 (1 + t)).mulVecLin) x)
      rw [LinearMap.comp_apply, mulVecLin_apply, w549315, show w871141 (1 : w427199 D.n ℚ) = 1 from Top.U.w568596, add_mulVec, one_mulVec,
        map_add, ← mul_one (ρ (_ *ᵥ x)), ← w960172 U, ← mul_assoc, A, ← w879955.2 b, mul_assoc, w960172, mul_one, two_smul]
    simp only [← mul_smul_comm _ (X _), ← smul_mul_assoc _ (ρ x), g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    have y := k.w343542 (w972854 ℂ ((1 + t) *ᵥ Pi.single l 1))
    exact congrArg _ (k.f.inj (w.mul y) (y.mul w) (by
      rw [← w149111, ← w709852, v _ (by rw [mulVec_mulVec, mul_add, s, mul_one, add_comm]), w709852]) (.refl ℂ) :)
  have w513829 : J ∈ w715738 D.L := connectedComponentIn_subset _ _ R.mem.1
  have ht : w954675 D.L (w093127 t) := Top.U.w949582.v508012 ℝ iso.2.2.1
  obtain ⟨Y, w393421, rfl⟩ := w182430 w513829 ((connectedComponentIn_eq R.mem.1).le hy) ht
    ((Top.U.w675402 t t).symm.trans (s ▸ Top.U.w568596)) w737277 ty
  obtain ⟨φ, hφ⟩ : ∃ φ : w295602 D.n ℝ →ₗ[ℝ] w427199 m ℝ, ∀ x, ∑ l, x l • w093127 (ϱ l) = φ x :=
    ⟨Fintype.linearCombination ℝ fun l => w093127 (ϱ l), fun _ => rfl⟩
  have p : ∀ x, v708981 (φ x) = w373212 ϱ (v337716 x) := fun x => by rw [← hφ, w256543]
  have w621253 : ∀ x, w039537 t x = x → φ x * w093127 e = w093127 e * φ x := fun x u => w211988 (by
    rw [map_mul, map_mul, p, w779682, fx _ (by rw [← w452238, u])])
  have g1 := w882671 φ (A := ad D.L ℝ Y) (δ := φ Y) fun x => w211988 (by
    rw [map_sub, map_mul, map_mul, p, p, p, w801708, ← w108612, k.v056009])
  have g2 := w812465 (w621253 Y w393421).symm
  obtain ⟨w, w555943⟩ := k.w555943
  have w731638 := w812465 (w211988 (by rw [map_mul, map_mul, p, k.v081207 w555943 (k.w343542 _)]) : z * φ Y = φ Y * z)
  have w969539 := w812465 (w211988 (by rw [map_mul, map_mul, w253933, map_neg, p, w779682, transpose_neg, neg_mul,
    eq_neg_of_add_eq_zero_right (k.w313531 _)]) : w093127 ψ * φ Y = (-φ Y)ᵀ * w093127 ψ)
  have w120277 := w755093 (φ Y)
  have w393090 := w812465 ((ht Y).trans (by rw [w393421]))
  have w002667 := w755093 (ad D.L ℝ Y)
  have w817409 := w206903 (L := D.L) Y
  rw [exp_transpose] at w969539
  generalize exp (φ Y) = g, exp (-φ Y) = g', exp (ad D.L ℝ Y) = G, exp (-ad D.L ℝ Y) = G' at g1 g2 w731638 w969539 w120277 w393090 w002667 w817409
  have w029795 := mul_eq_one_comm.1 w120277
  replace g1 : ∀ x, φ (G *ᵥ x) = g * φ x * g' := fun x => by
    linear_combination (norm := noncomm_ring) g * g1 x * g' - w120277 * φ (G *ᵥ x) * g * g' - φ (G *ᵥ x) * w120277
  have ge : w093127 e * g' = g' * w093127 e := by linear_combination (norm := noncomm_ring) g' * w093127 e * w120277 - w029795 * w093127 e * g' - g' * g2 * g'
  have j : w399938 ϱ z (G *ᵥ J) = g * w399938 ϱ z J * g' := by
    rw [w399938, w399938, hφ, hφ, g1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← w731638, mul_assoc z, w120277, mul_one]
  have sq : ∀ Z, (g * Z * g') ^ 2 * w093127 e = g * (Z ^ 2 * w093127 e) * g' := fun Z => by
    linear_combination (norm := noncomm_ring) g * Z * w029795 * Z * g' * w093127 e - g * Z * Z * ge
  refine ⟨⟨?_, fun v u v0 => ?_⟩, fun v ⟨x, hx⟩ u => ?_⟩
  · rw [j, sq, show w399938 ϱ z J ^ 2 * w093127 e = -w093127 e from w211988 (by
      rw [map_mul, map_neg, pow_two, map_mul, w779682]
      refine k.f.ext ((k.w868977.mul k.w868977).mul q) q.v480196 fun σ => ?_
      simp only [v201174, v424999, ← diagonal_smul, diagonal_mul_diagonal, diagonal_neg]
      congr; funext l
      split_ifs with d
      · rcases w731930 σ l d with b | b <;> simp [b] <;> linear_combination I_mul_I
      · simp), mul_neg, neg_mul, ← g2, mul_assoc, w120277, mul_one]
  · rw [j, ← mul_assoc, ← mul_assoc, w969539, mul_assoc, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mul_assoc,
      ← mulVec_mulVec]
    have b := w405450 (K := K) (Y := fun σ => diagonal fun p => σ (δ * h p)) k.w868977 .v122109
    simp only [transpose_one, one_mul, v201174, ← diagonal_smul, diagonal_mul_diagonal, ← k.w603763, ← w779682, ← map_mul v708981] at b
    refine k.f.w901610 b (fun d => v0 (by rw [← one_mulVec v, ← w120277, ← mulVec_mulVec, d, mulVec_zero])) fun σ l d => ?_
    rw [← u, mulVec_mulVec, ← ge, ← mulVec_mulVec, show ofReal ∘ (w093127 e *ᵥ g' *ᵥ v) = _ from w801708 _ _, mulVec_mulVec,
      show (w093127 e).map ofReal = _ from w779682 e, q, ← mulVec_mulVec, v424999, mulVec_diagonal] at d
    have := k.sg σ l
    generalize σ (δ * h l) = x at this ⊢
    rcases w731930 σ l (by_contra fun o => d (by simp [o])) with b | b
    · rw [b, Even.neg_one_zpow ⟨_, rfl⟩] at this
      simpa [b] using this
    · rw [b, Odd.neg_one_zpow ⟨n σ, by ring⟩] at this
      simpa [b, mul_add, show (1 - 2 : ℝ) = -1 by norm_num] using this
  obtain ⟨v, rfl, v1, v2⟩ : ∃ v₀, G *ᵥ v₀ = v ∧ w039537 t v₀ = v₀ ∧ ad D.L ℝ J *ᵥ ad D.L ℝ J *ᵥ v₀ = -v₀ := by
    have i := mul_eq_one_comm.1 w002667
    have b : G *ᵥ ad D.L ℝ J *ᵥ G' *ᵥ x = v := by rw [w817409.w059037, mulVec_mulVec x G, w002667, one_mulVec]; exact hx
    refine ⟨_, b, ?_, by rw [mulVec_mulVec (G' *ᵥ x), mulVec_mulVec (G' *ᵥ x), ← pow_three, w513829.1, neg_mulVec]⟩
    generalize ad D.L ℝ J *ᵥ G' *ᵥ x = v₀ at b
    have := congrArg (G' *ᵥ ·) (show w093127 t *ᵥ v = v from u)
    rwa [← b, mulVec_mulVec v₀ (w093127 t), w393090, ← mulVec_mulVec, mulVec_mulVec _ G', mulVec_mulVec _ G', i, one_mulVec,
      one_mulVec] at this
  rw [hφ, g1, sq, trace_mul_cycle, w029795, one_mul, show (g * φ v * g') ^ 2 = g * φ v ^ 2 * g' by
    linear_combination (norm := noncomm_ring) g * φ v * w029795 * φ v * g', trace_mul_cycle, w029795, one_mul]
  refine ofReal_injective ?_
  rw [ofReal_mul, ofReal_mul, ← w454485, ← w454485, pow_two, map_mul, map_mul, p, w779682, k.f.trace (((k.w343542 _).mul (k.w343542 _)).mul q),
    k.f.trace ((k.w343542 _).mul (k.w343542 _)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  generalize K.s l = σ
  have := congrArg σ (tr _ (lv.w499190 σ _ (R.ran (σ.symm ∘ v337716 v)) (fun p q d => ?_) (w177021 A (by rw [← w452238, v1]) _).symm))
  · simpa only [map_mul, map_natCast, ← w947523, w831643] using! this
  have b := congrArg (fun x => ρ (σ.symm ∘ v337716 x) p q) v2
  rw [show σ.symm ∘ v337716 (-v) = -(σ.symm ∘ v337716 v) from funext fun _ => by simp [v337716]] at b
  simp only [w801708, ← w108612, w059512, R.w375690, v201174, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul, map_neg,
    Matrix.neg_apply] at b
  have i : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ d (by
    push_cast; linear_combination ρ (σ.symm ∘ v337716 v) p q * (ν σ q - ν σ p) ^ 2 * i - b))
end w581521.w441269.S
