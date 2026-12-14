import P.M50720
import P.M20099

set_option autoImplicit false
noncomputable section
namespace w581521.H.w752667.w740639
open MvPolynomial w810138.w250134.w036596 w581521.H.w068517
open w810138.w250134 hiding w497977
open w299695 (E)
open w399838.w293061 (w943200 v357555 w530893 w807417)

theorem v952775 {B N M n : ℕ} (hB : w299695.w524132 B) (h1 : N ≤ B) (h2 : M ≤ B) (h3 : n ≤ B) : ∃ W w905775 w550517, w299695.w524132 W ∧ B + 9 ≤ W ∧
    E 1 B + N * M + 1 ≤ W ∧ n ^ n ≤ W ∧ W ≤ w905775 ∧ E 1 W = w905775 ∧ w905775 ≤ E 9 B ∧ E 5 (E 1 B) = w550517 ∧ w550517 ≤ E 9 B := by
  have l := w299695.w633640 1 B
  have a1 := h1.trans l
  have a2 := h2.trans l
  have a3 := h3.trans l
  refine ⟨E 1 (E 1 B), _, _, (hB.E 1).E 1, v357555 (hB.E 1), v357555 (hB.E 1), v357555 (hB.E 1), w299695.w633640 1 _, rfl, ?_, rfl, ?_⟩
  · rw [w299695.w579519, w299695.w579519]; exact w299695.w848451 (by decide) B
  · rw [w299695.w579519]; exact w299695.w848451 (by decide) B
theorem rel {σ L : Type} [Field L] {T : σ → L} {a : L} {N B : ℕ} (hB : w299695.w524132 B) (w314287 : 0 < N) (hN : N ≤ B) (h : w943200 T (N * a) B) :
    ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ v071449 P (E 1 B) ∧ aeval (fun o : Option σ => o.elim a T) P = 0 := by
  obtain ⟨p, u, z⟩ := h
  have ev : ∀ {F : Type} [Field F] (v : F) (w : σ → F), w059768 (fun o : Option σ => o.elim v w)
      (p.eval₂ (rename some : _ →ₐ[ℤ] _).toRingHom (C (N : ℤ) * X none)) = p.eval₂ (w059768 w) (N * v) := fun v w => by
    rw [Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun f => aeval_rename _ _ f
    · simp [w059768]
  refine ⟨_, fun e => (u.1.map (w059768 fun _ : σ => (0 : ℂ))).ne_zero (Polynomial.zero_of_eval_zero _ fun x => ?_), ?_, (ev a T).trans z⟩
  · rw [Polynomial.eval_map, ← mul_div_cancel₀ x (Nat.cast_ne_zero.2 w314287.ne' : (N : ℂ) ≠ 0), ← ev, e, map_zero]
  · rw [Polynomial.eval₂_eq_sum_range]
    refine w172116 (w530893 (X := B) (Y := B + B * (B + 1)) (fun i m => w172116 (w234773 (w807417 some (u.2.2 i))
      (w585800 (w234773 (w587355 (hN.trans Nat.lt_two_pow_self.le)) (w913296 none)) i)) ?_) ?_) (v357555 hB)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans u.2.1)) _
    · rw [Finset.card_range]
      exact u.2.1.trans_lt Nat.lt_two_pow_self
theorem v036057 {K σ : Type} [Field K] [CharZero K] {N B : ℕ} (hB : w299695.w524132 B) (j : K →+* ℂ) (Ψ : Finset K) {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) (m : ∀ r, t r ∈ Ψ) (c : Ψ.card ≤ B) (w314287 : 0 < N) (hN : N ≤ B) (h : ∀ ψ ∈ Ψ, w943200 t (N * ψ) B) :
    ∃ 𝓔 : Finset (MvPolynomial Ψ ℤ), (∀ f ∈ 𝓔, v071449 f (E 5 (E 1 B)) ∧ aeval Subtype.val f = 0) ∧
      ∀ (F : Type) [Field F] [CharZero F] (_ : F →+* ℂ) (x : Ψ → F), (∀ f ∈ 𝓔, aeval x f = 0) →
        ∀ f : MvPolynomial Ψ ℤ, aeval Subtype.val f = 0 → aeval x f = 0 := by
  obtain ⟨𝓔, a, b⟩ := w299695.Q.w750554 Ψ σ (fun ψ => j ψ) (fun r => ⟨t r, m r⟩) (E 1 B) (hB.E 1)
    ((Fintype.card_coe Ψ).trans_le (c.trans (w299695.w633640 1 B))) (ht.map' (f := j.toRatAlgHom) j.injective) fun ψ => by
      obtain ⟨P, p, q, r⟩ := rel hB w314287 hN (h ψ ψ.2)
      refine ⟨P, p, q, Eq.trans ?_ ((w214489 j _ P).symm.trans (by rw [r, map_zero]))⟩
      exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)
  refine ⟨𝓔, fun f m => ⟨(a f m).1, (map_eq_zero j).1 ((w214489 j _ f).trans (a f m).2)⟩, fun F _ _ J x u f v =>
    (map_eq_zero J).1 ((w214489 J _ f).trans (b _ (fun g m => ?_) f ?_))⟩
  · rw [← w214489, u g m, map_zero]
  · rw [← w214489 j Subtype.val, v, map_zero]

end w581521.H.w752667.w740639
