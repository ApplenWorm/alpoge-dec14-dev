import P.M12394
import P.M12365
import P.M14847
import P.M06991
import P.M85684
import P.M23913
import P.M83603

namespace w595962

open MvPolynomial Matrix w242173.K w123946

open w807688 in
def w588962 : Prop := ∀ g, ∃ (K : w870640) (_ : NumberField K) (X : w589644 K) (σ : K →+* ℂ) (U : _)
  (t : Fin (dim X) → _) (u : _ →+ w300491 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ w236420 (U := U) t u ∧ w421579 Ω ∧ N.det ≠ 0 ∧
    ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {e : w217432.w340002 →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ}

theorem w160996 (h : v261831 e Λ f) : ∃ s : Finset w217432.w340002, ∀ σ : RingAut ℂ, (∀ x ∈ s, σ (e x) = e x) →
    ∀ z, ∃ w, w717140 f σ z w := by
  classical
  obtain ⟨t, ht, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι w217432.w340002)
    {p : MvPolynomial ι w217432.w340002 | ∀ z, eval₂ e (f z) p = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨t.biUnion coeffs, fun σ hσ z => w239205.T.w457959.v417229 ⟨h.diff, h.ne, h.inj, h.w729444, h.w115587, h.alg⟩
    (fun k => h.ne z (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))) fun p _ _ hp => ?_⟩
  refine (Submodule.span_le (p := RingHom.ker (eval₂Hom e fun i => σ (f z i)))).2 (fun q hq => ?_)
    (sp.le (Submodule.subset_span hp))
  have := congrArg σ (ht hq z)
  rw [map_zero, eval₂_eq, map_sum] at this
  refine (eval₂_eq _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this)
  rw [map_mul, hσ _ (Finset.mem_biUnion.2 ⟨q, hq, coeff_mem_coeffs _ (mem_support_iff.1 hd)⟩)]
  simp

theorem w371194 (h : v261831 e Λ f) :
    v261831 e (Λ.prod Λ) fun (z : E × E) (x : Fin 3 → ι) => ∏ j, f (![z.1, z.2, z.1 + z.2] j) (x j) := by
  let T : E × E →L[ℂ] (Fin 3 → E) := .pi ![.fst ℂ E E, .snd ℂ E E, .fst ℂ E E + .snd ℂ E E]
  have hT : ∀ z, ![z.1, z.2, z.1 + z.2] = T z := fun z => funext fun j => by fin_cases j <;> rfl
  have mem : ∀ z, (T z ∈ AddSubgroup.pi Set.univ fun _ => Λ) ↔ z ∈ Λ.prod Λ := fun z =>
    ⟨fun k => ⟨k 0 trivial, k 1 trivial⟩, fun k j _ => by
      fin_cases j
      exacts [k.1, k.2, add_mem k.1 k.2]⟩
  have p := h.pow 3
  obtain ⟨C, hC, hC'⟩ := h.w115587
  simp only [hT]
  refine ⟨p.diff.comp T.differentiable, fun z => p.ne _, fun z w => (p.inj _ _).trans (by rw [← map_sub, mem]),
    fun z t c k => ?_, ⟨C ×ˢ C, hC.prod hC, fun z => ?_⟩,
    fun z n n₀ k => p.alg _ n n₀ (by rwa [← map_nsmul, mem])⟩
  · have := p.w729444 (T z) (T t) c ((DFunLike.congr_fun ((p.diff _).hasFDerivAt.comp z T.hasFDerivAt).fderiv t).symm.trans k)
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · obtain ⟨a, ha, ha'⟩ := hC' z.1
    obtain ⟨b, hb, hb'⟩ := hC' z.2
    exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

theorem w508357 (h : v261831 e Λ f) :
    ∃ (K : w217432.w870640) (_ : NumberField K) (A : w217432.w589644 K) (c u : _), w874003 e A c Λ f u := by
  obtain ⟨s, hs⟩ := w160996 (w371194 h)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set w217432.w340002)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  refine ⟨IntermediateField.adjoin ℚ s, {}, h.w493826 _ fun σ hσ => ?_⟩
  have key : ∀ z z', ∃ w w', w717140 f σ z w ∧ w717140 f σ z' w' ∧ w717140 f σ (z + z') (w + w') := fun z z' => by
    obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ hx)) (z, z')
    simp only [map_prod] at k
    have := (w618979 (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
      h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
    exact ⟨_, _, this 0, this 1, this 2⟩
  refine w518172 h (Q := w717140 f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, v', a', b', k⟩ := key z z'
  rw [w164218 h k, add_sub_add_comm]
  exact add_mem ((w164218 h a').1 a) ((w164218 h b').1 b)

theorem w673185 (e : w217432.w340002 →+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ := e.toAlgebra
  have : IsScalarTower ℚ w217432.w340002 ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact minpoly.mem_range_of_degree_eq_one _ x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hx.isIntegral.tower_top))

theorem w769606 : w588962 := by
  intro g
  obtain ⟨τ, hτ, -, -, key⟩ := w691403 Set.finite_empty
  have h := w891082 (ν := Fin g) hτ
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w217432.w340002 →+* ℂ := (IsAlgClosed.lift : w217432.w340002 →ₐ[ℚ] ℂ)
  obtain ⟨Λ, hΛ, k⟩ := w239205.T.w532184 h
  obtain ⟨P, hP⟩ := h.w867373
  have tor : v261831 e Λ (w619250 4 _) := ⟨k.diff, k.ne, k.inj, k.w729444, k.w115587, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, w239205.T.w407663.w803498] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key g (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ := w692273 g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => w673185 e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : v422919 (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [v422919, w561525.w586524, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show v779970 4 _ _ = w242173.K.v821038 4 _ a from funext fun b => w791820 h _ b, h.w176660,
      ← eq_inv_smul_iff₀ (w561525.w714227 _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := w508357 tor
  obtain rfl : w807688.dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := w939134 ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, U, t, w, _, LinearMap.toMatrix' T.symm.toLinearMap, rfl, hw, h,
    ?_, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨a, rfl⟩ := P.surjective v
  rw [← hP] at hΛ
  have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols (diagonal fun _ => τ) 1 *ᵥ fun j => (m j : ℂ)) =
      P (w502884 (m ∘ .inl, m ∘ .inr)) := fun m => by
    rw [hP, fromCols_mulVec, one_mulVec]
    rfl
  refine (Eq.congr_left ((hT _).trans (congrArg u (?_ : _ = P a)))).trans
    ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (w239205.T.w407663.w803498.trans ?_)))
  · rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  · exact ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (congrArg P hl).trans (e₁ (Sum.elim l.1 l.2)).symm⟩,
      fun ⟨m, hm⟩ => ⟨_, P.injective (hm.trans (e₁ m))⟩⟩

end w595962
