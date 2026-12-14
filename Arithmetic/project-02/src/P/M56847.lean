import P.M92955
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w462592 {L : Type} [Infinite L] {p : L → Prop} (h : {c | ¬p c}.Finite) :
    ∃ c : ℕ → L, Function.Injective c ∧ ∀ n, p (c n) :=
  ⟨fun n => h.infinite_compl.natEmbedding _ n, fun _ _ e => (h.infinite_compl.natEmbedding _).injective (Subtype.ext e),
    fun n => not_not.mp (h.infinite_compl.natEmbedding _ n).2⟩

set_option maxHeartbeats 800000 in
theorem w308867 : w695735 := by
  intro ⟨hC, hA⟩ w667505 w960514 w399071 w422377 w252588 w178182 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy N u hP hm
  have := hx.closed
  have := ht.w861047
  obtain ⟨E, l, hL⟩ := w422377 L Ω K t x ht hx B hB F y hy
  have hfin := w252588 L Ω K t x ht hx B hB F y hy E l hL N u hP hm
  have hD := w178182 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨-, hmul, w248070⟩ := w399071 Ω F
  set A := v510590 K ({1, u} : Finset F) with hA'
  have dA : v282432 L Ω F A := w673287 (w556082 u)
  have w849025 : E A = w269440 Ω {1, u} := (hL.cl _ (w556082 u)).1
  obtain ⟨c, ci, hc⟩ := w462592 hfin
  choose Z h1 h2 h3 using hc
  have w573381 : ∀ n n', n ≠ n' → ∀ P ∈ Z n', P.v494659 1 (u - w220534 Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n))) :=
    fun n n' _ P hP => by
      have : u - w220534 Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n)) = u - w220534 Ω (c n') := by
        simp only [w220534, map_sub]; ring
      rw [this]; exact Or.inr (h2 n' P hP).1.ge
  have w713276 : ∀ n n', n ≠ n' → algebraMap L Ω (c n' - c n) ≠ 0 := fun n n' h =>
    (map_ne_zero _).mpr (sub_ne_zero.mpr fun e => h (ci e).symm)
  have hdis : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint Z := fun s n _ n' _ h => by
    refine Finset.disjoint_left.mpr fun P p1 p2 => w713276 n n' h (P.w493646 hC.w041664 ?_)
    have := P.w305260 hC.w633397 hC.w252861 (Or.inr (h2 n P p1).1.ge) (w573381 n n' h P p2)
    rwa [sub_sub_cancel] at this
  have hcard : ∀ s : Finset ℕ, ((s.biUnion Z).card : ℤ) = s.card * (w269440 Ω ({1, u} : Finset F)).v957260 := fun s => by
    rw [Finset.card_biUnion (hdis s)]
    push_cast
    rw [Finset.sum_congr rfl fun n _ => (h1 n).card hC]; simp
  have hδ := (w248070 u hm).2
  have w795580 := hL.deg N hP.1
  have hg : 2 * (w236986 Ω F : ℤ) ≤ (E N).v957260 := by have := hP.2; rw [w795580] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, k = (E N).v957260.toNat + 1 := ⟨_, rfl⟩
  obtain ⟨w521630, v1, v2, -, w490815⟩ := w960514 Ω F (E N) ((Finset.range k).biUnion Z)
  have w114542 := hL.size N hP.1
  refine ⟨w180682 (v930599 fun P : (Finset.range k).biUnion Z => l N P) ((w169090 Ω (E N)).map w521630), fun j ν U hI hr => ?_⟩
  obtain ⟨e1, e2⟩ := hL.v246168 hP.1 dA j
  rw [w849025] at e1
  have w225860 := hP.1.add (dA.v246168 j)
  have hd' : (E (N + (j : ℚ) • A)).v957260 = (E N).v957260 + j * (w269440 Ω ({1, u} : Finset F)).v957260 := by
    rw [e1, v211053.w763942, w990008]
  have hP' : v010796 L t y B (N + (j : ℚ) • A) := ⟨w225860, by
    rw [hL.deg _ w225860, hd']
    have : 0 ≤ j * (w269440 Ω ({1, u} : Finset F)).v957260 := by positivity
    exact_mod_cast by omega⟩
  obtain ⟨d1, d2⟩ := hD _ hP'
  obtain ⟨d3, w485701⟩ := d2 ν U hI
  have := hC.w581873 Ω F (E (N + (j : ℚ) • A))
  have w094317 : U = w169090 Ω (E (N + (j : ℚ) • A)) := Submodule.eq_of_le_of_finrank_eq d3 (by exact_mod_cast hr.trans d1.symm)
  have w531433 : ∀ n, ∀ P ∈ Z n, ∀ b, ∀ a ∈ U, b.1 (P.val (a * P.v901826 ^ E N P)) ≤ l N P b * ν b a := fun n P hP b a ha => by
    have := w485701 b a ha P
    rwa [e1, e2, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hP).2.1, smul_zero, add_zero, Pi.mul_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, (h2 n P hP).2.2 b, one_pow, mul_one] at this
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.Ico k (k + j) := ⟨_, rfl⟩
  have sc : s.card = j := by simp [hs]
  obtain ⟨ev, w247127, w187560, w850106, -⟩ := w960514 Ω F (E (N + (j : ℚ) • A)) (s.biUnion Z)
  have w392929 := w850106 (by rw [hcard, sc, hd']; omega)
  rw [← w094317] at w247127 w187560 w392929
  obtain ⟨g1, g2⟩ := w667505 L Ω t ht (s.biUnion Z) (fun P => l N P) fun P => w114542 P
  have w456038 := v871893 hA ht ev hI.1 (by rw [w392929]; exact g1) fun b v w573381 =>
      (w523857 fun P : s.biUnion Z => w114542 P.1).mpr fun P => by
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp P.2
    rw [w247127 v w573381, e1, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hn).2.1, smul_zero, add_zero]
    exact w531433 n P hn b v w573381
  rw [w392929, g2, Finset.sum_coe_sort (s.biUnion Z) (fun P => v463997 fun b => w553964 (l N P b)),
    Finset.sum_biUnion (hdis s), ← Finset.sum_neg_distrib] at w456038
  have w475049 := Finset.sum_le_sum (s := s) fun n _ => h3 n
  rw [Finset.sum_const, sc, nsmul_eq_mul] at w475049
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ n ∈ s, (u - w220534 Ω (c n)) := ⟨_, rfl⟩
  have p0 : p ≠ 0 := hp ▸ Finset.prod_ne_zero_iff.mpr fun n _ => (h1 n).1
  have w568829 : U ⊓ LinearMap.ker ev = w169090 Ω (E N - v964276 Ω p) := by
    rw [w187560, e1, hp, w231587 hC s fun n _ => (h1 n).1, Finset.sum_biUnion (hdis s),
      ← Finset.sum_congr rfl fun n _ => (h1 n).2.2, Finset.sum_add_distrib, Finset.sum_const, sc]
    congr 1; abel
  have hq : ∀ φ, φ ∈ w169090 Ω (E N - v964276 Ω p) ↔ p⁻¹ * φ ∈ w169090 Ω (E N) := fun φ => by
    rw [← hmul p (E N) p0, mul_inv_cancel_left₀ p0]
  have em : (U ⊓ LinearMap.ker ev).map (w521630 ∘ₗ LinearMap.mulLeft Ω p⁻¹) = (w169090 Ω (E N)).map w521630 := by
    rw [Submodule.map_comp, w568829]
    congr 1
    ext ψ
    exact ⟨fun ⟨φ, h, e⟩ => e ▸ (hq φ).mp h, fun h => ⟨p * ψ, (hmul p _ p0 ψ).mpr h, inv_mul_cancel_left₀ p0 ψ⟩⟩
  have w303567 := w296584 hA ht (ν' := v930599 fun P : (Finset.range k).biUnion Z => l N P)
    (w521630 ∘ₗ LinearMap.mulLeft Ω p⁻¹) (w034456 hA ht hI.1 (inf_le_left (b := LinearMap.ker ev)))
    (w034456 hA ht (w667505 L Ω t ht _ _ fun P : (Finset.range k).biUnion Z => w114542 P.1).1 le_top) (fun b v hv' => ?_) fun v hv' h0 => ?_
  · rw [em] at w303567; linarith
  · have m := (hq v).mp (w568829 ▸ hv')
    refine (w523857 fun P : (Finset.range k).biUnion Z => w114542 P.1).mpr fun P => ?_
    obtain ⟨n', hn', hn⟩ := Finset.mem_biUnion.mp P.2
    have hpP : P.1.v494659 0 p ∧ b.1 (P.1.val p) = 1 := by
      rw [hp]
      refine Finset.prod_induction _ (fun z => P.1.v494659 0 z ∧ b.1 (P.1.val z) = 1) (fun a a' q q' =>
        ⟨by simpa using P.1.w058150 hC.w633397 q.1 q'.1, by
          rw [P.1.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 q.1 q'.1, map_mul, q.2, q'.2, one_mul]⟩)
        ⟨Or.inr (P.1.v976526 hC.w633397).ge, ?_⟩ fun n hns => ?_
      · rw [← map_one (algebraMap Ω F), P.1.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526, map_one]
      · have nn : n ≠ n' := by
          have := Finset.mem_range.mp hn'
          have := (Finset.mem_Ico.mp (hs ▸ hns)).1
          omega
        have q := w573381 n n' nn P hn
        refine ⟨?_, ?_⟩
        · have := hC.w252861 Ω F P.1 0 _ _ (P.1.w826404 zero_le_one q)
            (P.1.w133803 hC.w041664 (algebraMap L Ω (c n' - c n)))
          rwa [sub_add_cancel] at this
        · rw [P.1.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 q]
          exact b.2.1 _ (sub_ne_zero.mpr fun e => nn (ci e).symm)
    have := w531433 n' P hn b v hv'.1
    rw [← mul_inv_cancel_left₀ p0 v, mul_assoc, P.1.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hpP.1
      (w194022 hC m P), map_mul, hpP.2, one_mul, mul_inv_cancel_left₀ p0] at this
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, v1 _ m]
  · have m : p⁻¹ * v ∈ w169090 Ω (E N) ⊓ LinearMap.ker w521630 := ⟨(hq v).mp (w568829 ▸ hv'), h0⟩
    rw [v2, hC.w171880 Ω F _ (by
      rw [w490815, hcard, Finset.card_range]
      have : (E N).v957260 < k := by omega
      nlinarith)] at m
    exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero p0)

end w439130.w893729.w657597
