import P.M86749
import P.M55511
import P.M99417

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w760293
open Matrix
open L (w605519 w084195 w307637 w444814)
open LT (w512442 w487923 w953561 w894268 w988095 w421590)
open E.w344946 (v325187 w327887 w413334 w650234 v179057)
open w209888 (v657442 v033979 w107230 w914793)
open w209888.R (w609625 w496833 w059037 v027078 w887058 w569572 w486892 w225901 w510716 w302763 w121806 w210872 w190160 w451526 w342161 w768982 w420481 w400170 w560509)
open w926680 (w871141)
section
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {S : Submodule ℂ (w295602 n ℂ)} {e : w427199 n ℂ} {e' : w427199 n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
theorem w145191 (h : w609625 L S e) (s : w496833 L S) : w943200 L e := by
  refine ⟨h.id, w486892.2 h.w537118, fun a u => ext_iff_mulVec.2 fun x => ?_, by_contra fun z => ?_,
    fun V l i => or_iff_not_imp_left.2 fun d => le_antisymm l ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (h.v473848 s (s.sub a (u ▸ h.le a)) x).symm
  · obtain ⟨x, x1, w838305⟩ := h.ex
    refine w838305 (h.w382957 s x1 fun b u => ?_)
    rw [w059037, ← u, ← x1, mulVec_mulVec x, not_not.1 (not_exists.1 z b), zero_mulVec]
  · obtain ⟨x, m, x0⟩ := (Submodule.ne_bot_iff _).1 d
    obtain ⟨y, rfl⟩ := l m
    rintro _ ⟨b, rfl⟩
    exact h.min V (fun a u b v w => by rw [h.v089970 s (s.sub a u) w]; exact i a b v) _ m (h.w221971 y) x0 b
theorem w855738 (p : ψ * e = ψ) {a b : w295602 n ℂ} (h : e *ᵥ a = e *ᵥ b) : ψ *ᵥ a = ψ *ᵥ b := by
  rw [← p, ← mulVec_mulVec, ← mulVec_mulVec, h]
theorem inj (p : v071449 L L' e e' ψ) (a : w295602 n ℂ) (h : ψ *ᵥ a = 0) : e *ᵥ a = 0 := by
  obtain ⟨⟨i, -, c, -, m⟩, ⟨-, -, -, ⟨x, d⟩, -⟩, p, r, k⟩ := p
  refine (m (_ ⊓ LinearMap.ker ψ.mulVecLin) inf_le_left ?_).elim (fun z => z.le ⟨⟨a, rfl⟩, show ψ *ᵥ e *ᵥ a = 0 by
    rw [mulVec_mulVec, p, h]⟩) fun z => (d (ext_iff_mulVec.2 fun y => ?_)).elim
  · rintro b _ ⟨⟨y, rfl⟩, u⟩
    refine ⟨⟨ad L ℂ (e *ᵥ b) *ᵥ y, show e *ᵥ ad L ℂ (e *ᵥ b) *ᵥ y = ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y from ?_⟩,
      show ψ *ᵥ ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y = 0 from ?_⟩
    · rw [mulVec_mulVec, mulVec_mulVec, c _ (by rw [mulVec_mulVec, i])]
    · rw [mulVec_mulVec, k, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ y = 0 from u, mulVec_zero]
  · obtain ⟨b, q⟩ := r.ge ⟨y, rfl⟩
    rw [← mulVec_mulVec, ← show ψ *ᵥ b = e' *ᵥ y from q, ← p, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ b = 0 from (z.ge ⟨b, rfl⟩).2,
      mulVec_zero, zero_mulVec]
theorem w122128 (h : w943200 L e) : v071449 L L e e e := ⟨h, h, h.1, rfl, fun a => (h.2.2.1 _ (by rw [mulVec_mulVec, h.1])).symm⟩
theorem w230536 (a b : w295602 n ℚ) : v027078 L (w512442 n a) (w512442 n b) = ((a ⬝ᵥ w825663 L ℚ *ᵥ b : ℚ) : ℂ) := by
  simp [w825663, mulVec, dotProduct, w512442]
theorem w077938 (j : Fin n) : w512442 n (w684624 (Pi.single j 1)) = Pi.single j 1 := funext fun k => by
  show ((((Pi.single j 1 : w295602 n ℤ) k : ℤ) : ℚ) : ℂ) = _
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp
end
theorem w217628 {n : ℕ} {L : w148367 n} {D : w063846} {W : w508236 D.n} {e : w427199 n ℂ} {e' : w427199 D.n ℂ} {ψ : Matrix (Fin D.n) (Fin n) ℂ} {N q q' c : ℕ}
    (p : v071449 L D.L e e' ψ) (f : w609625 D.L (v015092 W) e') (s : w496833 D.L (v015092 W)) (d : D.v699124 W N) (k : ∀ a b, (q : ℂ) * (ψ *ᵥ a) ⬝ᵥ w825663 D.L ℂ *ᵥ ψ *ᵥ b =
      q' * (ad L ℂ (e *ᵥ a) * ad L ℂ (e *ᵥ b) * e).trace) (v : q * (w825663 D.L ℤ).det.natAbs ∣ c) : w789840 (c * N ^ 2) e' := by
  choose π w553975 w358770 using d.2
  have h1 : ∀ a, e' *ᵥ w512442 D.n (w684624 (π a)) = (N : ℂ) • e' *ᵥ w512442 D.n (w684624 a) := fun a => by
    rw [eq_comm, ← mulVec_smul, ← sub_eq_zero, ← mulVec_sub, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub,
      ← Nat.cast_smul_eq_nsmul ℚ]
    refine s.v253188 fun b => (f.w537118 _ _).trans ((toBilin'_apply' _ _ _).symm.trans ((w121806 (S := LinearMap.ker (toBilin' (w825663 D.L ℂ) _))).2
      (fun x m => (toBilin'_apply' _ _ _).trans ((w230536 _ _).trans ?_)) (f.le b)))
    rw [w358770 a x m, Rat.cast_zero]
  have h2 : ∀ a, w684624 a ∈ W → ∃ a₀, ψ *ᵥ a₀ = e' *ᵥ w512442 D.n (w684624 a) ∧
      ψ * ad L ℂ (e *ᵥ a₀) = (ad D.L ℤ a).map (algebraMap ℤ ℂ) * ψ := fun a m => by
    obtain ⟨a₀, w⟩ := p.2.2.2.1.ge ⟨w512442 D.n (w684624 a), rfl⟩
    refine ⟨a₀, w, (p.2.2.2.2 a₀).trans (ext_iff_mulVec.2 fun x => ?_)⟩
    obtain ⟨y, u⟩ := p.2.2.2.1.le ⟨x, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ψ *ᵥ a₀ = e' *ᵥ w512442 D.n (w684624 a) from w, ← show e' *ᵥ y = ψ *ᵥ x from u]
    refine (f.v089970 s (s.sub _ (w451526 m)) (f.w221971 y)).symm.trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ?_))
    simp [ad, Matrix.sum_apply, w512442, w684624, -zsmul_eq_mul]
  have h3 : ∀ a b, IsIntegral ℤ (((q * N ^ 2 : ℕ) : ℂ) * v027078 D.L (w512442 D.n (w684624 a)) (e' *ᵥ w512442 D.n (w684624 b))) := fun a b => by
    obtain ⟨a₀, a1, a2⟩ := h2 _ (w553975 a)
    obtain ⟨b₀, w747348, w583709⟩ := h2 _ (w553975 b)
    have := (w662402 q').mul (w216860 (w110703 (X := ad L ℂ (e *ᵥ a₀) * ad L ℂ (e *ᵥ b₀) * e)
      (w329513 (ad D.L ℤ (π a) * ad D.L ℤ (π b))) (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.mul_assoc _ ψ, w583709, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, p.2.2.1]) fun x z => by rw [← mulVec_mulVec, inj p x z, mulVec_zero]))
    rw [Int.cast_natCast, ← k, a1, w747348, h1, h1, mulVec_smul, smul_dotProduct, dotProduct_smul,
      show _ ⬝ᵥ _ = _ from f.w537118 _ (e' *ᵥ w512442 D.n (w684624 b)), f.w221971] at this
    convert this using 1
    simp only [smul_eq_mul]
    push_cast
    ring
  intro i j
  obtain ⟨m, hm⟩ : (q : ℤ) * (w825663 D.L ℤ).det ∣ c := Int.natAbs_dvd_natAbs.1 (by rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast])
  have w219224 : (w825663 D.L ℤ).map (Int.cast : ℤ → ℂ) = w825663 D.L ℂ := Matrix.ext fun i j => by simp [w825663]
  have := w893366 (w825663 D.L ℤ).adjugate (x := (w825663 D.L ℤ).map (Int.cast : ℤ → ℂ) *ᵥ (((q * N ^ 2 : ℕ) : ℂ) • e' *ᵥ Pi.single j 1))
    (fun t => by
      have := h3 (Pi.single t 1) (Pi.single j 1)
      rwa [w077938, w077938, v027078, single_one_dotProduct, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← w219224] at this) i
  rw [← v179057] at this
  convert (w662402 m).mul this using 1
  have hc : (c : ℂ) = q * ((w825663 D.L ℤ).det : ℤ) * m := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm
  show ((c * N ^ 2 : ℕ) : ℂ) * e' i j = (m : ℂ) * (((w825663 D.L ℤ).det : ℤ) * (((q * N ^ 2 : ℕ) : ℂ) * (e' *ᵥ Pi.single j 1) i))
  rw [mulVec_single_one, col_apply, Nat.cast_mul, Nat.cast_mul, hc]
  ring
variable {D D' : w063846} {U : w508236 D.n} {U' : w508236 D'.n} {β : w209888.w271790 D D'} {e : w427199 D.n ℂ} {e' : w427199 D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
theorem w069986 {g : w427199 D.n ℂ} (h : ∀ ω ∈ v325187 D.L ℚ, ∃ z : ℂ, g * w871141 ω = z • g) : ∀ b ∈ v015092 (v657442 D U), ∃ a ∈ v015092 U, g *ᵥ a = g *ᵥ b :=
  w210872 (V := (v015092 U).map g.mulVecLin) ((w225901 (V := ((((v015092 U).map g.mulVecLin).comap g.mulVecLin).restrictScalars
    ℚ).comap (w512442 D.n))).2 fun ω u a v => (h ω u).elim fun z w => ⟨z • w512442 D.n a, Submodule.smul_mem _ _ (w451526 v),
      show g *ᵥ _ = g *ᵥ _ by rw [← w342161, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩)
theorem v029958 {ω : w427199 D.n ℚ} (u : ω ∈ v325187 D.L ℚ) {z : ℂ} (m : z ∈ spectrum ℂ (w871141 ω)) : star z = z := by
  have c : ω.map (Rat.cast : ℚ → ℝ) ∈ v325187 D.L ℝ := w413334 u
  refine w901007 (w444814 D.mem.2) ?_ m
  generalize ω.map (Rat.cast : ℚ → ℝ) = r at c
  have k : rᵀ * w825663 D.L ℝ = w825663 D.L ℝ * r := w307637 fun a b => by
    rw [← mulVec_mulVec, dotProduct_mulVec a rᵀ, vecMul_transpose, w650234 c, mulVec_mulVec]
  rw [mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, ((Commute.one_right r).add_right
    (((show Commute r (ad D.L ℝ D.y₀) from w327887.1 c _).pow_right 2).smul_right (2 : ℝ))).eq, mul_assoc]
variable (t : v033979 ψ U U' β e e')
include t
theorem w751669 : ∀ a ∈ v015092 U, w871141 β *ᵥ a ∈ v015092 U' := w210872 fun a u => w342161 β a ▸ w451526 (t.iso.1.le ⟨a, u, rfl⟩)
theorem w974385 : ∀ b ∈ v015092 U', ∃ a ∈ v015092 U, w871141 β *ᵥ a = b := (w121806 (S := (v015092 U).map (w871141 β).mulVecLin)).2 fun b v => by
  obtain ⟨a, u, rfl⟩ := t.iso.1.ge v
  exact ⟨w512442 D.n a, w451526 u, w342161 β a⟩
theorem w852474 : ∀ b ∈ v015092 U, ∀ a ∈ v015092 U, w871141 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (w871141 β *ᵥ b) *ᵥ w871141 β *ᵥ a := by
  have k : ∀ b, (∀ a ∈ U, w871141 β *ᵥ ad D.L ℂ b *ᵥ w512442 D.n a = ad D'.L ℂ (w871141 β *ᵥ b) *ᵥ w871141 β *ᵥ w512442 D.n a) →
      ∀ a ∈ v015092 U, w871141 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (w871141 β *ᵥ b) *ᵥ w871141 β *ᵥ a := fun b =>
    (w121806 (S := ((w871141 β).mulVecLin ∘ₗ (ad D.L ℂ b).mulVecLin).eqLocus ((ad D'.L ℂ (w871141 β *ᵥ b)).mulVecLin ∘ₗ (w871141 β).mulVecLin))).2
  refine fun b v => k b fun a u => ?_
  rw [w605519 b, mulVec_neg, k _ (fun b v => by rw [← w894268, w342161, w342161, w342161, ← w894268, (t.iso.2 a u).2 b v]) b v, ← w605519]
theorem w681340 (hU : D.Sub U) (s : w496833 D.L (v015092 (v657442 D U))) (s' : w496833 D'.L (v015092 (v657442 D' U'))) : v071449 D.L D'.L e e' ψ := by
  have f := w887058.1 t.fac.1
  have f' := w887058.1 t.fac.2
  have l : ∀ {D : w063846} {U : w508236 D.n} {a}, a ∈ v015092 U → a ∈ v015092 (v657442 D U) := fun m => w121806.2 (fun a u => w451526 (w510716 u)) m
  refine ⟨w145191 f s, w145191 f' s', t.psi.1, le_antisymm ?_ ?_, fun a => ext_iff_mulVec.2 fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, m, k⟩ := f.w069986 s x
    exact ⟨w871141 β *ᵥ a, (t.psi.2 a m).symm.trans (w855738 t.psi.1 k)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, m, k⟩ := f'.w069986 s' x
    obtain ⟨a, u, rfl⟩ := w974385 t b m
    exact ⟨a, (t.psi.2 a u).trans k⟩
  · obtain ⟨a₀, m, k⟩ := f.w069986 s a
    obtain ⟨x₀, m', k'⟩ := f.w069986 s x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← w855738 t.psi.1 k, ← w855738 t.psi.1 k', t.psi.2 _ m, t.psi.2 _ m',
      w855738 t.psi.1 (b := w059037 D.L a₀ x₀) ((f.hom s (s.sub _ (f.le a)) x).trans (by rw [f.hom s (s.sub _ (l m)), f.w221971, k, k'])),
      t.psi.2 _ (w190160 hU _ m _ m'), w059037, w852474 t _ m _ m']
    exact f'.hom s' (s'.sub _ (l (w751669 t _ m))) _
theorem w670872 (hU : D.Sub U) (s : w496833 D.L (v015092 (v657442 D U))) (s' : w496833 D'.L (v015092 (v657442 D' U'))) (σ : ℂ ≃+* ℂ) (a : e.map σ = e) {T : Set (w427199 D'.n ℚ)}
    (hT : Submodule.span ℚ T = Subalgebra.toSubmodule (v325187 D'.L ℚ)) (o : ∀ ω ∈ T, ∀ z ∈ spectrum ℂ (w871141 ω), σ z = z) : ψ.map σ = ψ := by
  have f := w887058.1 t.fac.1
  have f' := w887058.1 t.fac.2
  have g' := f'.map σ fun τ _ => w400170 τ
  have t' : v033979 (ψ.map σ) U U' β e (e'.map σ) := ⟨⟨t.fac.1, w887058.2 g'⟩, t.iso, by rw [← a, ← Matrix.map_mul, t.psi.1],
    w560509 σ fun a m => by rw [← w420481 σ, ← w768982, ← w768982, ← w768982, t.psi.2 a (w487923 σ.symm a ▸ w400170 σ.symm m)]⟩
  have q : e'.map σ = e' := by_contra fun d => by
    obtain ⟨x, x1, w838305⟩ := f'.ex
    have w802905 := g'.w775305 s' f' d
    have w862646 : e'.map σ *ᵥ x = 0 := by rw [← x1, mulVec_mulVec, w802905, zero_mulVec]
    refine (w069986 (U := U') (g := e' + e'.map σ) (fun ω u => ?_) x (x1 ▸ f'.le x)).elim fun b ⟨m, k⟩ => ?_
    swap
    · obtain ⟨b, u, rfl⟩ := w974385 t b m
      have k' := congrArg (e'.map σ *ᵥ ·) k
      simp only [add_mulVec, mulVec_add, x1, w862646, g'.w221971, mulVec_mulVec _ (e'.map σ) e', w802905, zero_mulVec, mulVec_zero, zero_add] at k'
      have z := w855738 t.psi.1 ((inj (w681340 t' hU s s') b ((t'.psi.2 b u).trans k')).trans (mulVec_zero e).symm)
      rw [add_mulVec, add_mulVec, k', w862646, x1, ← t.psi.2 b u, z, mulVec_zero, add_zero, add_zero] at k
      exact w838305 k.symm
    · replace u : ω ∈ Submodule.span ℚ T := hT.ge u
      induction u using Submodule.span_induction with
      | mem ω u =>
        have c : ω ∈ v325187 D'.L ℚ := hT.le (Submodule.subset_span u)
        obtain ⟨z, w617143, w020316⟩ := f'.w481399 s' (ω := w871141 ω) (w413334 c) (w302763 c)
        have w209388 := o ω u z (w889202.2 ⟨x, w838305, by rw [← x1, mulVec_mulVec, w617143, smul_mulVec]⟩)
        refine ⟨z, ?_⟩
        rw [add_mul, smul_add, w020316, ← w420481 σ, ← Matrix.map_mul, w020316]
        exact congrArg _ (Matrix.ext fun i j => (map_mul σ _ _).trans (congrArg (· * _) w209388))
      | zero => exact ⟨0, by rw [zero_smul, show w871141 (0 : w427199 D'.n ℚ) = 0 from Matrix.ext fun _ _ => Rat.cast_zero, mul_zero]⟩
      | add a b _ _ p q =>
        obtain ⟨z, p⟩ := p
        obtain ⟨w, q⟩ := q
        exact ⟨z + w, by rw [show w871141 (a + b) = w871141 a + w871141 b from Matrix.ext fun _ _ => Rat.cast_add _ _, mul_add, p, q, add_smul]⟩
      | smul c a _ p =>
        obtain ⟨z, p⟩ := p
        exact ⟨c * z, by rw [show w871141 (c • a) = (c : ℂ) • w871141 a from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, p, smul_smul]⟩
  refine ext_iff_mulVec.2 fun b => ?_
  obtain ⟨a, m, k⟩ := f.w069986 s b
  rw [← w855738 t.psi.1 k, ← w855738 t'.psi.1 k, t.psi.2 a m, t'.psi.2 a m, q]
omit t
theorem v034202 (w770129 : w374916) (w485162 : F.w814132) : w600981 := fun D D' => by
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule (v325187 D'.L ℚ))
  obtain ⟨F₀, f1, f2, w207706⟩ := w397363 (⋃ ω ∈ T, spectrum ℂ (w871141 ω)) (T.finite_toSet.biUnion fun ω _ => finite_spectrum _) fun z m => by
    obtain ⟨ω, u, m⟩ := Set.mem_iUnion₂.1 m
    refine ⟨w182879 (w329513 ω) m, v029958 (hT.le (Submodule.subset_span u)) m, fun σ => Set.mem_iUnion₂.2 ⟨ω, u, ?_⟩⟩
    obtain ⟨x, d, e⟩ := w889202.1 m
    exact w889202.2 ⟨σ ∘ x, w421590 σ d, by rw [← w420481 σ, ← w768982, e, w988095]⟩
  have w833574 : ∀ D : w063846, 0 < (w825663 D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => w084195 (R := ℚ) D.mem (by
    rw [show w825663 D.L ℚ = (w825663 D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [w825663], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((w825663 D.L ℤ).det.natAbs * (w825663 D'.L ℤ).det.natAbs), F₀, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := w569572 w485162 h
  have s' := w569572 w485162 h'
  have p := w681340 t h.1.2.1 s s'
  refine ⟨p, fun σ a b => w670872 t h.1.2.1 s s' σ b hT fun ω u z m => a z (w207706 (Set.mem_iUnion₂.2 ⟨ω, u, m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (w833574 D) (w833574 D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, w087246, -, -, k⟩, -⟩ := w770129 _ _ _ _ ℂ T R e e e (w084195 D.mem) (w084195 D.mem) (w122128 p.1) sl
    exact w217628 (w122128 p.1) (w887058.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 w087246) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, w087246, -, -, k⟩, -⟩ := w770129 _ _ _ _ ℂ T R e e' ψ (w084195 D.mem) (w084195 D'.mem) p sl
    exact w217628 p (w887058.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 w087246) (dvd_mul_left _ _))
end w581521.w608183.w760293
