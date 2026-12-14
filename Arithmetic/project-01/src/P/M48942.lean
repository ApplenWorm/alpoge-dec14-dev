import P.M50898
import P.M66629
import P.M47885
set_option autoImplicit false

noncomputable section
open MvPolynomial
namespace w341306
namespace w979360
theorem w573453 (K L ι κ : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [Finite κ] (x : ι → K) (T : κ → L)
    (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) : ∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : ι → F),
    (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ∃ (A : Subring L) (ψ : A →+* F),
      (∀ j, T j ∈ A) ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap K L (aeval x P) ∈ A, ψ ⟨_, h⟩ = aeval y P := by
  let R := Algebra.adjoin ℚ (Set.range x)
  have : Algebra.IsAlgebraic R K := ⟨fun a => IntermediateField.isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : IntermediateField.adjoin ℚ (Set.range x)))⟩
  have := Algebra.IsAlgebraic.trans R K L
  obtain ⟨g, r, w586492, h⟩ := w455145.w124419 (R := R) ((algebraMap K L).injective.comp Subtype.val_injective) T
  have e := Algebra.adjoin_range_eq_range_aeval ℚ x
  let π : MvPolynomial ι ℚ →+* R := (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom.codRestrict R fun P => e.ge ⟨P, rfl⟩
  have s : Function.Surjective π := fun a => (e.le a.2).imp fun _ => Subtype.ext
  obtain ⟨u, rfl⟩ := s g
  refine ⟨u, fun z => w586492 (Subtype.ext z), fun F _ _ _ y k n => ?_⟩
  obtain ⟨φ, hφ⟩ := w455145.v236714 π s (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] F).toRingHom fun P z => k P (congrArg Subtype.val z)
  obtain ⟨F', A, ψ, f, -, m, v⟩ := h F φ ((hφ u).trans_ne n)
  let l : F' →ₐ[F] F := IsAlgClosed.lift
  exact ⟨A, l.toRingHom.comp ψ, m, fun P => (v (π P)).imp fun _ q => (congrArg l q).trans ((l.commutes _).trans (hφ P))⟩
theorem fin {σ Ω : Type} [CommRing Ω] (D : Finset (σ →₀ ℕ)) (R : D → Multiset Ω) : {P : MvPolynomial σ Ω | (∀ α : D, P.coeff α.1 ∈ R α) ∧ ∀ α ∉ D, P.coeff α = 0}.Finite := by
  refine Set.Finite.of_injOn (f := fun (P : MvPolynomial σ Ω) (α : D) => P.coeff α.1) ?_ ?_ (Set.Finite.pi' fun α => (R α).finite_toSet)
  · exact fun _ m => m.1
  · exact fun P m P' m' e => MvPolynomial.ext _ _ fun α => (em (α ∈ D)).elim (fun a => congrFun e ⟨α, a⟩) fun a => (m.2 α a).trans (m'.2 α a).symm
theorem w022064 {A Ω : Type} [CommRing A] [Field Ω] {f : A →+* Ω} {Q : Polynomial A} {z : Ω} (a : f Q.leadingCoeff ≠ 0) (b : Q.eval₂ f z = 0) : z ∈ (Q.map f).roots :=
  Polynomial.mem_roots'.2 ⟨fun e => a ((Polynomial.coeff_map f _).symm.trans (congrArg (Polynomial.coeff · Q.natDegree) e)), (Polynomial.eval_map _ _).trans b⟩
end w979360
theorem w417005 : w711768 → w401930 := by
  intro w582664 n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, u0, h⟩ := w979360.w573453 K (AlgebraicClosure K) (w276638 n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ w276638 n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun Ω _ _ _ v => ⟨(w979360.fin (w276638 n d) fun α => ((Q α.1).map (aeval v : MvPolynomial (Fin p) ℚ →ₐ[ℚ] Ω).toRingHom).roots).toFinset, fun y hy n0 w573381 => ?_⟩⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, w377402, hP⟩ := h Ω y hy (left_ne_zero_of_mul n0)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at w377402
  obtain ⟨G, z, hz⟩ := w782715.v224196 w582664 j (RingHom.id Ω) x y g A ψ w377402.2.1 w377402.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  rw [MvPolynomial.map_id] at hz
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨fun α => ?_, fun α a => by rw [(hz α).2.1, (hz α).2.2 a, map_zero]⟩⟩
  have k := w782715.v537254 j (RingHom.id Ω) ψ hw (right_ne_zero_of_mul n0) w377402.1 hP (z α.1) (hQ α.1).1 (w377402.2.2.2 α.1 α.2) (by
    rw [(hz α.1).1]
    exact (hQ α.1).2)
  obtain rfl : v = fun a => RingHom.id Ω (aeval y (w a) / aeval y u₀) := funext w573381
  rw [(hz α.1).2.1]
  exact w979360.w022064 k.1 k.2
end w341306
