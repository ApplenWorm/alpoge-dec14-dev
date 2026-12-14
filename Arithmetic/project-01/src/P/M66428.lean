import P.M45289
set_option autoImplicit false

namespace w675311.C.w399778
open MvPolynomial w341306 Set IntermediateField
variable {N n d a b : ℕ} {K R R' : Type} [Field K] [Field R] [Field R'] [Algebra K R] [Algebra K R'] {I : Ideal (v288669 N K)}

theorem w228561 (h : ∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) : ∃ (J : Type) (_ : Fintype J) (G : J → v288669 N K), (∀ j, (G j).IsHomogeneous d) ∧ v609327 (gen G) = I := by
  obtain ⟨s, p, q⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}))
  refine ⟨s, inferInstance, Subtype.val, fun j => (p j.2).2, Ideal.ext fun f => Iff.trans ?_ (h f).symm⟩
  rw [show gen (Subtype.val : s → v288669 N K) = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} from (congrArg Ideal.span Subtype.range_coe).trans q.symm]
  rfl
variable [CharZero K]
theorem v159054 (sub : w803620.w456900) (e : R ≃ₐ[K] R') (h : GT.w909576 K R) (f : w803620.v021549 K R') : GT.w909576 K R' :=
  sub K K R' R e h f ⟨fun y => isAlgebraic_algebraMap (⟨y, subset_adjoin K _ (e.surjective y)⟩ : adjoin K (range (e : R →ₐ[K] R')))⟩
theorem v749107 (o : v119115) (w855738 : w000907) (fr : w770112) (a0 : 0 < a) (w277002 : 0 < b) {J : Type} [Fintype J] {G : J → v288669 N K} (h : ∀ j, (G j).IsHomogeneous d) (M : w887255 n d a b (v609327 (gen G))) :
    (∃ l, X l ∉ v609327 (gen G)) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), (w597018 G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤) ∧ GT.w909576 K R := by
  obtain ⟨R, _, _, l, S, x, D, p⟩ := w855738 N n d a b K J G h M
  obtain ⟨e, γ, c⟩ := M.canonical
  exact ⟨⟨l, fun m => one_ne_zero (((aeval_X x l).trans p.one).symm.trans ((p.w630204.2 _ 1 (isHomogeneous_X K l)).1 m))⟩, R, inferInstance, inferInstance, x,
    ⟨p.w630204, top_le_iff.1 (p.top.ge.trans (adjoin.mono K _ _ (range_subset_iff.2 fun i => ⟨i, l, by rw [p.one, div_one]⟩)))⟩,
    (fr N n d K R J G l S x D h p a b e γ (((o.sat N K _).2.2.2.2.2.1 n a b e γ).1 c)).2 a0 w277002⟩
end w675311.C.w399778
