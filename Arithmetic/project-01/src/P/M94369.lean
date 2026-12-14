import P.M02833

set_option autoImplicit false

noncomputable section
namespace w810138.w250134
open Polynomial

theorem w534125 {σ L : Type} [Field L] {T : σ → L} {D n : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, w357067 T (f x) D B) (hn : s.card ≤ n) : w357067 T (s.map f).prod (n * D) (B ^ n) := by
  refine w357067.mono (D := s.card * D) (B := B ^ s.card) ?_ (Nat.mul_le_mul_right _ hn) (pow_le_pow_right₀ hB hn)
  clear hn
  induction s using Multiset.induction_on with
  | empty => simpa using (w357067.v122109 : w357067 T 1 0 1)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm, pow_succ']
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem w308778 (h3 : w478572) (h4 : w836303) : w771909 := by
  intro σ L _ _ _ _ T hT u D B hB hu
  classical
  haveI := hT.isAlgebraic_field
  haveI : Normal (v436134 T) L := w732734
  have hi : IsIntegral (v436134 T) u := Algebra.IsIntegral.isIntegral u
  obtain ⟨p, -, pd, w855738, -⟩ := h3 σ L T hT u hu.1
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly (v436134 T) u).map (algebraMap (v436134 T) L) := ⟨_, rfl⟩
  have Pm : P.Monic := hP ▸ (minpoly.monic hi).map _
  have Ps : P.Splits := IsAlgClosed.splits P
  have w544874 : P.natDegree = v957260 T u := by rw [hP, natDegree_map]; rfl
  have w719490 : P.roots.card ≤ v957260 T u := w544874 ▸ card_roots' P
  have w706169 : P.Separable := hP ▸ (minpoly.irreducible hi).separable.map
  have w860678 : u ∈ P.roots := (mem_roots Pm.ne_zero).2 (by rw [hP, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _)
  have hr : ∀ x ∈ P.roots, w357067 T x D B := fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := v436134 T) (x := x) hi.isAlgebraic (by
      have := (mem_roots Pm.ne_zero).1 hx
      rwa [hP, IsRoot, eval_map_algebraMap] at this)
    exact hu.v905798 g
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hd : ∀ x ∈ P.roots, w357067 T (P.derivative.eval x) (v957260 T u * D) ((2 * B) ^ v957260 T u) := fun x hx => by
    rw [Ps.eval_root_derivative Pm hx]
    exact w534125 h2B _ _ (fun y hy => two_mul B ▸ (hr x hx).v121055 (hr y (Multiset.mem_of_mem_erase hy)))
      (Multiset.card_erase_le.trans w719490)
  have w267117 : w301269 T u = P.derivative.eval u := by rw [hP, derivative_map, eval_map_algebraMap]; rfl
  have hm : ∀ s ≤ P.roots, w357067 T (s.map P.derivative.eval).prod (v957260 T u ^ 2 * D) ((2 * B) ^ v957260 T u ^ 2) := by
    intro s hs
    have := w534125 (one_le_pow₀ h2B) s _ (fun x hx => hd x (Multiset.mem_of_le hs hx))
      ((Multiset.card_le_card hs).trans w719490)
    rwa [← mul_assoc, ← pow_mul, ← sq] at this
  have hΔ : w059768 T (resultant p p.derivative (v957260 T u) (v957260 T u)) = (P.roots.map P.derivative.eval).prod := by
    have := resultant_eq_prod_eval P P.derivative (v957260 T u) ((natDegree_derivative_le P).trans (by omega)) Ps
    rw [Pm.leadingCoeff, one_pow, one_mul, w544874] at this
    rw [← resultant_map_map, ← derivative_map, w855738, ← hP, this]
  refine ⟨w267117 ▸ hd u w860678, resultant p p.derivative (v957260 T u) (v957260 T u), fun h0 => ?_, ?_,
    ⟨_, hm _ (Multiset.erase_le u _), ?_⟩, fun q hq => ?_⟩
  · rw [h0, map_zero] at hΔ
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hΔ.symm)
    exact w706169.eval₂_derivative_ne_zero (RingHom.id L) ((mem_roots Pm.ne_zero).1 hx) e
  · obtain ⟨f, e, hf⟩ := (h4 σ L T hT _ _ _ (one_le_pow₀ h2B)).1 (hΔ ▸ w713358 (v436134 T) (w176578 T) _) (hm _ le_rfl)
    rwa [← w297603 hT.1 (e.trans hΔ.symm)]
  · rw [w267117]
    exact (Multiset.prod_map_erase (f := fun x => P.derivative.eval x) w860678).trans hΔ.symm
  · obtain rfl : q = p := map_injective _ (w297603 hT.1) (hq.trans w855738.symm)
    obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q q.derivative pd.le
      ((natDegree_derivative_le q).trans (by omega : q.natDegree - 1 ≤ v957260 T u)) (Or.inl (minpoly.natDegree_pos hi).ne')
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, e]⟩

end w810138.w250134
