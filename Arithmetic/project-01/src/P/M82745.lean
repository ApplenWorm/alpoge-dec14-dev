import P.M32477
import P.M61036
set_option autoImplicit false

open MvPolynomial Set IntermediateField w675311.w785506

namespace w675311.D
open w675311.B w675311.B.w424436
theorem w811975.v500975 (o : w211197) (sl : w147531) {N n d : ℕ} {K Ω R : Type} [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra Ω R]
    [Algebra K R] [IsScalarTower K Ω R] (S : Finset K) (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ s : Finset (Ideal (v288669 N K)), ∀ I, (w967190.v407544 n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      w199692 (I.map (map (algebraMap K Ω))) x ∧ x l = 1) → ∃ J ∈ s, v405209 K I J := by
  refine by_contra fun c => c ⟨∅, fun I₀ ⟨g₀, x₀, l₀, h₀, e₀⟩ => (c ?_).elim⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Finite (R ≃ₐ[Ω] R) := o.w151085 Ω R (o.sub K Ω R _ (adjoin K (range x₀)).val ((w807418 h₀ e₀ rfl).elim (g₀.2.2.1 _)) ((congrArg FG (v754230 h₀.2)).mp (fg_adjoin_of_finite (finite_range x₀))) ⟨fun w =>
    isAlgebraic_algebraMap (⟨w, adjoin.mono Ω _ _ Subtype.range_coe.ge ((w504903 h₀).ge trivial)⟩ : adjoin Ω (range (adjoin K (range x₀)).val))⟩)
  refine w511153 (q := fun I W => ∃ (x : Fin N → R) (l : Fin N), w199692 (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x))
    (o.w214302 K Ω R (insert ((Nat.card (R ≃ₐ[Ω] R) : ℕ) : K)⁻¹ S) {W | ∃ I, w967190.v407544 n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      w199692 (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x)} (o.w237596 K fg) (S.finite_toSet.insert _) this ?_ ?_)
    (fun I ⟨g, x, l, h, e⟩ => ⟨_, ⟨I, g, x, l, h, e, rfl⟩, x, l, h, e, rfl⟩) fun W J _ ⟨x, l, h, e, w⟩ => ⟨{J}, fun I _ ⟨x', l', h', e', w'⟩ => ⟨J, Finset.mem_singleton_self J, ?_⟩⟩
  · rintro _ ⟨I, -, x, l, h, e, rfl⟩
    obtain ⟨y, v⟩ := w807418 h e rfl
    exact ⟨(congrArg FG (v754230 v.2)).mp (fg_adjoin_of_finite (finite_range y)), w281695 h e, w504903 h⟩
  · rintro _ ⟨I, g, x, l, h, e, rfl⟩ _ ⟨I', g', x', l', h', e', rfl⟩ O σ α β t i a u v
    exact sl N n d K Ω R S I I' x x' O σ α β g g' h h' (fun y m => t y (.inr m)) (v791575 O Nat.card_pos.ne' (t _ (.inl rfl))) i a
      fun i j => ⟨u _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩)), v _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩))⟩
  obtain ⟨y, v⟩ := w807418 h e w
  obtain ⟨y', v'⟩ := w807418 h' e' w'
  have k : ∀ I : Ideal (v288669 N K), I.map (map (algebraMap K K)) = I := fun I => (congrArg (Ideal.map · I) (RingHom.ext MvPolynomial.map_id)).trans I.map_id
  exact ⟨W, inferInstance, inferInstance, y', y, (k I).symm ▸ v', (k J).symm ▸ v⟩

theorem w013914 : w211197 → w287854 → w657308 → w147531 → w967190.w206673 := by
  intro o pb co sl N n d K _ _ S fg
  obtain ⟨c, hc⟩ := pb N n d K S fg
  obtain ⟨T, h⟩ := w511153 (r := v405209 (AlgebraicClosure K)) c.finite_toSet hc fun χ _ _ _ =>
    (co N n K χ {I | w585701 I χ} fun _ u => u).imp fun _ u I _ v => (u I v).imp fun _ w => ⟨w.1, w.2.2⟩
  refine w511153 T.finite_toSet h ?_
  rintro J I₀ - ⟨R, _, _, -, z, -, v⟩
  let _ : Algebra K R := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq' rfl
  refine (w811975.v500975 (N := N) (n := n) (d := d) (Ω := AlgebraicClosure K) (R := R) o sl S fg).imp fun s u I g ⟨R', _, _, x, z', a, v'⟩ => u I ⟨g, ?_⟩
  obtain ⟨φ⟩ := v939934 v' v
  obtain ⟨P, p, q, -⟩ := g.1.integral _ (algebraMap K (AlgebraicClosure K))
  obtain ⟨l, m⟩ := not_forall.1 (mt (q 1).2 ((Ideal.ne_top_iff_one P).1 p.ne_top))
  obtain ⟨b, e⟩ := w225675 (l := l) a fun y => m ⟨1, by rw [pow_one, mul_one, a.1 _ 1 (isHomogeneous_X _ l), aeval_X, y]⟩
  exact ⟨_, l, v159054 φ b e⟩
end w675311.D
