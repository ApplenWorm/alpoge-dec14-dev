import P.M92971
import P.M99259
import P.M42371
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial hiding funext
open w955610 E291425 w930540
open Fintype (card)
open scoped Classical
noncomputable section
namespace w756626.K

namespace w645500
variable {K ι : Type} [Field K] [Algebra w687479 K] {g : ℕ}
theorem lift {f : MvPolynomial ι K} (d : f.totalDegree ≤ g) (h : ∀ m, ∃ c, w536022 g c ∧ algebraMap w687479 K c = f.coeff m) :
    ∃ P, v071449 g P ∧ map (algebraMap w687479 K) P = f := by
  choose c c1 c2 using h
  obtain ⟨P, rfl⟩ : ∃ P, map (algebraMap w687479 K) P = f := ⟨∑ m ∈ f.support, monomial m (c m), by
    simp only [map_sum, map_monomial, c2]
    exact f.as_sum.symm⟩
  refine ⟨P, ⟨le_of_eq_of_le ?_ d, fun m => ?_⟩, rfl⟩
  · rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap w687479 K).injective]
  · rw [← (algebraMap w687479 K).injective ((c2 m).trans (coeff_map _ _ _))]
    exact c1 m
theorem v485831 (w890725 : w864303) (w455305 : w316072) (hK : IsAlgClosed K) {x : K} (h : w399838.K.w415322.w645500.w254209 g x) : ∃ c, w536022 (U (1 + 1) g) c ∧ algebraMap w687479 K c = x := by
  obtain ⟨P, p, z, t, n⟩ := h
  have b := w648175 0 g
  obtain ⟨P, q, rfl⟩ := lift (ι := Empty ⊕ Unit) (g := U 1 g) (f := P) (p.1.trans (w187501 1 g)) fun m =>
    ((w890725 K Empty Empty g (Nat.zero_le g) hK).2.2.2.1 _ (p.2 m)).imp fun _ u => ⟨u.1.mono (le_trans (by omega) b), u.2⟩
  have e : ∀ y : K, w399838.ev ((), y) (map (algebraMap w687479 K) P) = aeval (fun _ : Unit => y) (rename (fun _ => ()) P) := fun y =>
    ((eval_map _ _ _).trans (congrArg (aeval · P) (funext (Sum.rec (fun e => e.elim) fun _ => rfl)))).trans (aeval_rename _ _ _).symm
  rw [e] at z n
  have o : rename (fun _ => ()) P ≠ 0 := fun u => n (by rw [u, map_zero])
  have a : IsAlgebraic w687479 x := by_contra fun u => o (algebraicIndependent_iff.1
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 u) _ z)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one w687479 x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  rw [← w647801 1 1 g]
  refine ⟨c, (w455305 w687479 Unit Empty (U 1 g) (le_trans (show 1 + 0 ≤ _ by omega) b)).2.2.2.2.2.1 (fun _ => c)
    ⟨_, o, q.w876644 (le_trans (by omega) b) ?_, ?_⟩, rfl⟩
  · rintro (e | _) (e' | _) -
    exacts [e.elim, e.elim, e'.elim, rfl]
  · exact (map_eq_zero (algebraMap w687479 K)).1 ((aeval_algebraMap_apply K (fun _ : Unit => c) _).symm.trans z)
end w645500
open w645500
theorem w012859 (w890725 : w864303) (w296653 : w126738) (w455305 : w316072) : w955294 := fun K σ κ _ _ _ _ g hc hK => by
  have b := w648175 0 g
  refine ⟨fun S a un w309973 => ?_, fun V w309973 => le_antisymm ((w399838.K.w415322.v779946 V).trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 fun _ => And.left)⟩
  swap
  · rintro c ⟨i, Z, e, u⟩
    obtain ⟨c', n, w942729⟩ := (w296653 w687479 σ Empty (U 1 g) (le_trans (show card σ + 0 ≤ _ by omega) b) inferInstance).2.1 c
    have m : c' ∈ V := w309973 c c' (w942729.v034485 (w187501 1 g)) e.1
    have z : ∀ j, c j = 0 ↔ c' j = 0 := fun j => by simpa only [aeval_X] using w942729 (X j) (w913296 (le_trans (by omega) b) j)
    rw [← u ((c' i)⁻¹ • c') ⟨V.smul_mem _ m, inv_mul_cancel₀ fun y => one_ne_zero (e.2.1.symm.trans ((z i).2 y)),
      fun j y => mul_eq_zero_of_right _ ((z j).1 (e.2.2 j y))⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, fun j => (n j).mono (w018871 le_rfl)⟩)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  have hc' : card (κ ⊕ σ) + card Empty ≤ g := show card (κ ⊕ σ) + 0 ≤ g by rw [Fintype.card_sum]; omega
  have n := (w455305 K (κ ⊕ σ) Empty g hc').2.2.2.1
  have w379032 := Set.finite_of_encard_le_coe n
  rw [w379032.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  obtain ⟨x1, -, w838305, -, -, w862646⟩ := w890725 K (κ ⊕ σ) Empty g hc' hK
  obtain ⟨φ, w087246, w105579⟩ : ∃ φ : MvPolynomial (κ ⊕ σ) w687479 → MvPolynomial σ K, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ (x : σ → K) P, aeval x (φ P) = aeval (Sum.elim a x) P :=
    ⟨fun P => aeval (Sum.elim (fun i => C (a i)) X) (map (algebraMap w687479 K) P), fun P => (w399838.K.w415322.w250676 (Sum.rec
      (fun _ => (totalDegree_C _).trans_le zero_le_one) fun _ => (totalDegree_X _).le) _).trans (Finset.sup_mono (support_map_subset _ _)),
      fun x P => (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap K _ P).trans
        (congrArg (aeval · P) (funext (Sum.rec (fun _ => aeval_C _ _) fun _ => aeval_X _ _))))⟩
  have l : g ≤ U 2 g := w187501 2 g
  have w583709 : 65536 ≤ U 2 g := le_add_self.trans (w648175 1 g)
  obtain ⟨c1, c2⟩ := w399838.K.w415322.w645500.v537254 (R := U 2 g) (S := {x | Sum.elim a x ∈ S}) (𝓕 := w379032.toFinset.image φ) w583709 ((le_self_add.trans hc).trans l)
    (fun x u x' v => w309973 _ _ (fun P p => by simpa only [w105579] using v _ (Finset.mem_image_of_mem _ (w379032.mem_toFinset.2 p))) u)
    (Finset.forall_mem_image.2 fun P p => (w087246 P).trans ((w379032.mem_toFinset.1 p).1.trans l)) (Finset.card_image_le.trans (n.trans w185369))
  have w748634 : w399838.A 4 (U 2 g) ≤ U 9 g := (w452356 (k := 4) (c := 2) le_rfl).trans w185369
  have t8 : w399838.A 8 (U 2 g) ≤ U 10 g := w452356 (k := 8) (c := 2) le_rfl
  refine ⟨c1.trans w748634, fun q u => ⟨w009786.mono (c2 q u).1 w748634, fun em => le_antisymm (((c2 q u).2 x1 (w838305 un) ?_).trans
    (Ideal.span_mono fun f m => ⟨m.1, lift (m.2.1.trans (t8.trans w185369)) fun i => (m.2.2 i).elim
      (fun z => ⟨0, w845910 (le_trans (by omega) (w648175 14 g)), (map_zero _).trans z.symm⟩) fun z =>
        (v485831 w890725 w455305 hK z).imp fun _ y => ⟨y.1.mono (w018871 t8), y.2⟩⟩)) (Ideal.span_le.2 fun _ => And.left)⟩⟩
  refine w399838.K.w415322.w645500.w684191 (S := fun z : κ ⊕ σ → K => z ∈ S) (by omega) ((w862646 S).1 w309973) (fun t : Unit × (σ → K) => Sum.elim a t.2)
    (j := fun p : (κ ⊕ σ) × Unit => (p.1.elim em.elim' fun i => .inr (i, ()) : Empty ⊕ σ × Unit)) ?_ fun _ => funext ?_
  · rintro ⟨i | i, _⟩ ⟨j | j, _⟩ e
    exacts [em.elim i, em.elim i, em.elim j, congrArg (fun y => (Sum.inr y, ())) (Prod.mk.inj (Sum.inr.inj e)).1]
  · rintro ⟨i | i, _⟩
    exacts [em.elim i, rfl]
end w756626.K
