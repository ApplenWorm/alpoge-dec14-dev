import P.M92971
import P.M99259
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField w955610 E291425 w930540 w077334.w618655
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace w756626.K

theorem w583878 {k L σ : Type} [Field k] [Field L] [Algebra k L] (J : Ideal (MvPolynomial σ k))
    (P : MvPolynomial σ k) (h : map (algebraMap k L) P ∈ Ideal.span (map (algebraMap k L) '' (J : Set (MvPolynomial σ k)))) :
    P ∈ J := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap k L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k L).injective)
  have hl' : ∀ c : k, l (algebraMap k L c) = c := fun c => LinearMap.congr_fun hl c
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial σ L → MvPolynomial σ k, ∀ f m, (r f).coeff m = l (f.coeff m) := by
    refine ⟨fun f => ∑ m ∈ f.support, monomial m (l (f.coeff m)), fun f m => ?_⟩
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [notMem_support_iff.1 hm, map_zero]
  have w081924 : ∀ f f', r (f + f') = r f + r f' := fun f f' => MvPolynomial.ext _ _ fun m => by
    simp [hr]
  have hmul : ∀ a Q, r (a * map (algebraMap k L) Q) = r a * Q := fun a Q => MvPolynomial.ext _ _ fun m => by
    rw [hr, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_map, hr, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ f ∈ Ideal.span (map (algebraMap k L) '' (J : Set (MvPolynomial σ k))), ∀ a, r (a * f) ∈ J := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨Q, hQ, rfl⟩ := hf
      intro a
      rw [hmul]; exact J.mul_mem_left _ hQ
    | zero =>
      intro a
      have := hmul a 0
      rw [map_zero, mul_zero (r a)] at this
      rw [this]; exact J.zero_mem
    | add f f' _ _ h1 h2 => intro a; rw [mul_add, w081924]; exact J.add_mem (h1 a) (h2 a)
    | smul b f _ h1 => intro a; rw [smul_eq_mul, ← mul_assoc]; exact h1 _
  have e : r (1 * map (algebraMap k L) P) = P := MvPolynomial.ext _ _ fun m => by rw [hr, one_mul, coeff_map, hl']
  exact e ▸ key _ h 1

theorem w435437 (hI : w955294) (hB : w710439) : w720146 := by
  intro K σ κ _ _ _ _ g hg S z hS hz
  obtain ⟨L, _, _, hL, _, _, hU, -⟩ := hB w687479 K
  let f : K →ₐ[w687479] L := IsScalarTower.toAlgHom w687479 K L
  have hf : ∀ P : MvPolynomial σ w687479, aeval (f ∘ z) P = 0 → aeval z P = 0 := fun P h => by
    rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm] at h
    exact (map_eq_zero_iff f f.injective).1 h
  have hD : w673381 (g + 1) {x : Empty ⊕ σ → L | w943200 g (x ∘ Sum.inr) z} := by
    intro x x' s hx
    refine w943200.trans (fun P p => ?_) hx
    have := s (rename Sum.inr P) ((p.mono (Nat.le_succ g)).w876644 (by omega) Sum.inr_injective)
    rw [aeval_rename, aeval_rename] at this
    exact this.symm
  obtain ⟨-, h1⟩ := (hI L σ Empty (g + 1) (by simp; omega) hL).1 _ Empty.elim hU hD
  have hp : (RingHom.ker (aeval (R := L) (f ∘ z))).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hq, hqz⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (aeval (R := L) (f ∘ z)))
    (I := vanishingIdeal L {x : σ → L | Sum.elim Empty.elim x ∈ {x : Empty ⊕ σ → L | w943200 g (x ∘ Sum.inr) z}})
    fun P hP => (mem_vanishingIdeal_iff.1 hP) (f ∘ z) (w943200.map f z).symm
  have w477261 := (h1 q (Set.mem_insert_of_mem _ hq)).2 inferInstance
  have hqp : q.IsPrime := hq.1.1
  have hle : q.comap (map (algebraMap w687479 L)) ≤ w001567 w687479 z := fun P hP => by
    have h := RingHom.mem_ker.1 (hqz hP)
    rw [aeval_map_algebraMap] at h
    exact hf P h
  refine ⟨q.comap (map (algebraMap w687479 L)), Ideal.comap_isPrime _ _, ?_, hle, fun z' hz' => hS z z' (fun P p => ⟨fun h => ?_, fun h => ?_⟩) hz⟩
  · refine w020736.mono (g := U 15 (g + 1)) ?_ (w018871 (b := 1) (le_trans (by omega) (w648175 0 g)))
    refine le_antisymm (fun P hP => w583878 (L := L) _ P ?_) (Ideal.span_le.2 fun _ p => p.1)
    refine Ideal.span_mono ?_ (w477261.le hP)
    rintro _ ⟨hm, Q, hQ, rfl⟩
    exact ⟨Q, Ideal.subset_span ⟨hm, hQ⟩, rfl⟩
  · refine hz'.1 (hq.1.2 (mem_vanishingIdeal_iff.2 fun x hx => ?_))
    rw [aeval_map_algebraMap]
    exact (hx P p).2 h
  · exact hle (hz'.2 P p h)

end w756626.K
