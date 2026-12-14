import P.M56581
import P.M77392
import P.M27638
import P.M68850

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.C.w703395
open Matrix MvPolynomial w581521 w581521.w704916 w581521.w704916.P w399838.K w399838.w060607 w399838.K.P
open w397618 (w534253 w057085 w340002)
open w933418 (v088177 v083616)
open M (w594299 v132643 w758404 w467740 v893965 w273120 w530540)
variable {T : w534253} {m : T.w558391} {R R' : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem w249396 (h : v132643 m R) (l : R ≤ R') : v132643 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, w377051 h.2.2.2.2.2 l⟩
theorem w336246 {f : T.R} (h : w467740 m R f) (l : R ≤ R') : w467740 m R' f := h.imp fun _ p => ⟨w172116 p.1 l, p.2⟩
theorem v424036 (h : v893965 ξ) : ∃ ε, w997872 ξ ε := by
  have v : ∀ f : T.F, f ∈ w140278 T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.w101846 (T.φ f)).1 ⟨f, rfl⟩
    by_cases z : q = 0
    · rw [z, map_zero, div_zero, _root_.map_eq_zero] at e
      exact e ▸ zero_mem _
    have z' : T.ev ξ q ≠ 0 := fun e => z (h (e.trans (map_zero _).symm))
    exact ⟨T.ev ξ p / T.ev ξ q, j, p, w639665 p, q, w639665 q, dp, dq, z', by
      rw [e]; exact div_mul_cancel₀ _ fun e => z (w644635 (e.trans (map_zero _).symm)), div_mul_cancel₀ _ z'⟩
  exact ⟨(w830891 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ v), h, fun f => w627368 ⟨f, v f⟩⟩
theorem w628036 (h : w997872 ξ ε) {f : T.F} {u Φ : T.R} {e : ℕ} (q : T.φ f * T.ι u ^ e = T.ι Φ) : ε f * T.ev ξ u ^ e = T.ev ξ Φ := by
  obtain ⟨j, p, -, r, -, -, -, z, e1, e2⟩ := h.2 f
  have : Φ * r = p * u ^ e := w644635 (by rw [map_mul, map_mul, map_pow, ← q, ← e1]; ring)
  have := congrArg (T.ev ξ) this
  rw [map_mul, map_mul, map_pow, ← e2] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem w176501 (h : v132643 m R) {f : T.R} (p : w467740 m R f) (x : T.X) : w816339 ℂ (A 1 R) (w594299 m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := p
  refine w621070 h.1 h.2.1 (P := MvPolynomial.map (algebraMap w340002 ℂ) P) (Q := C ((1 : ℤ) : ℂ))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans p.1, fun i => by
      rw [MvPolynomial.coeff_map]; exact w174985 _ (p.2 i)⟩ (w907492 (w511838 (by exact_mod_cast v224196 h.1 (k := 1)) (v224196 h.1))) (by simp) ?_
  rw [eval_C, Int.cast_one, mul_one, eval_map, ← aeval_def, ← AlgHom.comp_apply, comp_aeval]
  rfl
theorem w633628 (h : v132643 m R) (i : m.κ) : w467740 m R (m.z i) := ⟨X i, w913296 (v224196 h.1) i, (aeval_X _ _).symm⟩
variable {D : w063846} {K : w240050.w151962 D} {μ : w018474 K} {n N : ℕ} (c : w704916.v405338 μ n) {y : w295602 D.n ℝ}
theorem w156719 (w w' : Fin N → List (Fin n)) (b b' : Fin N → Fin n) (i j) : ((of fun i => c.row (w i) (b i)) * (w825663 D.L μ.M)⁻¹ *
    (of fun i => c.row (w' i) (b' i))ᵀ) i j = v376252 c (w i) (b i) (w' j) (b' j) := by
  rw [Matrix.mul_assoc]; rfl
theorem w909565 (hy : y ∈ D.X) {S : w427199 N μ.M} {S'} (h : w445168 μ y S S') (Q : MvPolynomial (Fin N) ℤ) (e) :
    μ.val y ((w582664 (Int.castRingHom μ.M) S Q).coeff e) = (w582664 (Int.castRingHom ℂ) S' Q).coeff e := by
  obtain ⟨η, q⟩ := (μ.hom y hy).1
  obtain ⟨W, rfl, rfl⟩ := lift hy h q
  rw [RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
    RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← w388901, ← w388901, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact (q _).symm
end w399838.C.w703395
