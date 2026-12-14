import P.M92971
import P.M99259
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField w955610 E291425 w930540 w077334.w618655
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace w756626.K
namespace w439279

theorem w054093 (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω), Nonempty (L →ₐ[k] Ω) ∧ Nonempty (L' →ₐ[k] Ω) := by
  have : Nontrivial (TensorProduct k L L') :=
    (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := L) (B := L') (algebraMap k L').injective).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k L L')
  let _ : Field (TensorProduct k L L' ⧸ m) := Ideal.Quotient.field m
  let π := (IsScalarTower.toAlgHom k _ (AlgebraicClosure (TensorProduct k L L' ⧸ m))).comp (Ideal.Quotient.mkₐ k m)
  exact ⟨AlgebraicClosure (TensorProduct k L L' ⧸ m), inferInstance, inferInstance, inferInstance,
    ⟨π.comp Algebra.TensorProduct.includeLeft⟩, ⟨π.comp Algebra.TensorProduct.includeRight⟩⟩

theorem w641148 (L L' : Type) [Field L] [Field L'] [Algebra w687479 L] [Algebra w687479 L'] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω)
    (_ : IsAlgClosed Ω), Uncountable Ω ∧ Nonempty (L →ₐ[w687479] Ω) ∧ Nonempty (L' →ₐ[w687479] Ω) := by
  let _ : Algebra w687479 ℂ := (IsAlgClosed.lift : w687479 →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  obtain ⟨F, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := w054093 w687479 L L'
  obtain ⟨Ω, _, _, _, ⟨j⟩, ⟨j'⟩⟩ := w054093 w687479 F ℂ
  exact ⟨Ω, inferInstance, inferInstance, inferInstance,
    (j'.toRingHom.injective.comp Complex.ofReal_injective).uncountable, ⟨j.comp f⟩, ⟨j.comp f'⟩⟩

theorem w147368 (a : w687479) : ∀ᶠ R in Filter.atTop, w536022 R a := by
  obtain ⟨p, o, e⟩ : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ w687479).2 (Algebra.IsAlgebraic.isAlgebraic a)
  let H : MvPolynomial Unit ℤ := p.toMvPolynomial ()
  filter_upwards [Filter.eventually_ge_atTop H.totalDegree, Filter.eventually_ge_atTop (∑ m ∈ H.support, (H.coeff m).natAbs)] with R a b
  exact ⟨H, fun h => o (Polynomial.toMvPolynomial_injective () (h.trans (map_zero _).symm)), ⟨a, b.trans Nat.lt_two_pow_self.le⟩,
    (aeval_toMvPolynomial _ _ _).trans e⟩

variable {σ κ F Ω : Type} [Field F] [Algebra w687479 F] [Field Ω] [Algebra w687479 Ω] {g : ℕ}
theorem w351792 (P : MvPolynomial σ w687479) : ∀ᶠ R in Filter.atTop, v071449 R P := by
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree, w147368 0,
    (Filter.eventually_all_finset P.support).2 fun m _ => w147368 (P.coeff m)] with R a b c
  refine ⟨a, fun m => ?_⟩
  by_cases h : m ∈ P.support
  · exact c m h
  · rwa [notMem_support_iff.1 h]

def w987681 (g : ℕ) (a : σ → Ω) (b : Ω) : Prop := ∃ P : MvPolynomial (σ ⊕ Unit) w687479, v071449 g P ∧
  aeval (Sum.elim a fun _ => b) P = 0 ∧ ∃ t, aeval (Sum.elim a fun _ => t) P ≠ 0

theorem w987681.v377363 [IsAlgClosed F] (h : F →ₐ[w687479] Ω) {z : σ → F} {b : Ω} (r : w987681 g (h ∘ z) b) : ∃ c, h c = b := by
  obtain ⟨P, -, e, t, n⟩ := r
  let s : MvPolynomial (σ ⊕ Unit) w687479 →ₐ[w687479] Polynomial F := aeval (Sum.elim (Polynomial.C ∘ z) fun _ => Polynomial.X)
  have k : ∀ t, Polynomial.aevalTower h t (s P) = aeval (Sum.elim (h ∘ z) fun _ => t) P := fun t =>
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower h t).comp s) (by rintro (i | i) <;> simp [s])) P
  let _ := h.toRingHom.toAlgebra
  have i : IsAlgebraic F b := ⟨s P, fun o => n (by rw [← k, o, map_zero]), (k b).trans e⟩
  exact minpoly.mem_range_of_degree_eq_one F b (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible i.isIntegral))

theorem w987681.small (w455305 : w316072) (o : 1 ≤ g) {a : Empty → Ω} {b : Ω} (r : w987681 g a b) : ∃ c, w536022 (U 1 g) c ∧ algebraMap w687479 Ω c = b := by
  obtain rfl : a = Algebra.ofId w687479 Ω ∘ Empty.elim := funext (·.elim)
  obtain ⟨c, rfl⟩ := r.v377363 _
  obtain ⟨P, p, e, t, n⟩ := r
  have i : Function.Injective fun _ : Empty ⊕ Unit => () := by rintro (a | a) (b | b) _ <;> first | rfl | contradiction
  refine ⟨c, (w455305 w687479 Unit Empty g (by simpa)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => n ?_, p.w876644 o i, ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, w943200.map (Algebra.ofId w687479 Ω) _ P p, ← e]
    congr 2
    funext l
    rcases l with l | l
    exacts [l.elim, rfl]

theorem v121055 (w455305 : w316072) [Fintype σ] (o : card σ + 2 ≤ g) {P Q : MvPolynomial σ w687479} (p : v071449 g P) (q : v071449 g Q) : v071449 (U 2 g) (P - Q) := by
  have l := w187501 1 g
  have a := ((w455305 w687479 σ (Fin 2) g (by simpa)).2.1 ![C ((-1 : ℤ) : w687479), Q]
    (Fin.forall_fin_two.2 ⟨w907492 (by omega) (w431187 (by simp; omega)), q⟩)).2
  have b := ((w455305 w687479 σ (Fin 2) (U 1 g) (by simp; omega)).2.1 ![P, _] (Fin.forall_fin_two.2 ⟨p.mono l, a⟩)).1
  rw [w647801] at b
  simpa [sub_eq_add_neg] using b

variable [IsAlgClosed Ω] (w890725 : w864303)
include w890725
theorem up {P : MvPolynomial σ w687479} (p : v071449 g P) : w399838.v071449 (U 1 g) (map (algebraMap w687479 Ω) P) :=
  ⟨by simpa [totalDegree, support_map_of_injective _ (algebraMap w687479 Ω).injective] using p.1.trans (w187501 1 g), fun m => by
    rw [coeff_map]; exact (w890725 Ω Empty Empty g (by simp) ‹_›).2.2.2.2.1 _ (p.2 m)⟩

theorem v105279 {P : MvPolynomial σ Ω} (p : w399838.v071449 g P) : ∃ Q, v071449 (U 1 g) Q ∧ map (algebraMap w687479 Ω) Q = P := by
  have i := (algebraMap w687479 Ω).injective
  have l := w648175 0 g
  choose c n e using fun m => (w890725 Ω Empty Empty g (by simp) ‹_›).2.2.2.1 _ (p.2 m)
  obtain ⟨Q, rfl⟩ : ∃ Q, map (algebraMap w687479 Ω) Q = P :=
    ⟨∑ m ∈ P.support, monomial m (c m), by simp only [map_sum, map_monomial, e, support_sum_monomial_coeff]⟩
  refine ⟨Q, ⟨?_, fun m => ?_⟩, rfl⟩
  · simpa [totalDegree, support_map_of_injective _ i] using p.1.trans (w187501 1 g)
  · rw [← i ((e m).trans (coeff_map _ _ _))]
    exact (n m).mono (by simp at l; omega)

section
variable {T : w399838.w385834 Ω} {α : Type} [w399838.v405338 Ω α] {w w' : T.W} {a a' : α}
omit w890725 [IsAlgClosed Ω] in
theorem w201548 (a : α) (P) : w399838.ev a (map (algebraMap w687479 Ω) P) = aeval (w399838.v405338.e (K := Ω) a) P := eval_map _ _ _

theorem w607116 (h : w399838.Eqv T (U 1 g) w a w' a') (P Q) (p : v071449 g P) (q : v071449 g Q) :
    T.r w (aeval (w399838.v405338.e a) P) (aeval (w399838.v405338.e a) Q) ↔ T.r w' (aeval (w399838.v405338.e a') P) (aeval (w399838.v405338.e a') Q) := by
  simpa only [w201548] using h _ _ (up w890725 p) (up w890725 q)

theorem w416153 (h : ∀ P Q, v071449 (U 1 g) P → v071449 (U 1 g) Q → (T.r w (aeval (w399838.v405338.e a) P) (aeval (w399838.v405338.e a) Q) ↔
    T.r w' (aeval (w399838.v405338.e a') P) (aeval (w399838.v405338.e a') Q))) : w399838.Eqv T g w a w' a' := fun P Q p q => by
  obtain ⟨P', p', rfl⟩ := v105279 w890725 p
  obtain ⟨Q', q', rfl⟩ := v105279 w890725 q
  simpa only [w201548] using h P' Q' p' q'

theorem w689211 {w w'} (h : w399838.Eqv (w611093 Ω) (U 2 g) w a w' a') : w943200 g (w399838.v405338.e (K := Ω) a) (w399838.v405338.e (K := Ω) a') := fun P p => by
  have l := w648175 0 g
  have := w607116 w890725 (g := U 1 g) (by rwa [w647801]) P 0 (p.mono (w187501 1 g)) (w542446 (by simp at l; omega))
  rw [map_zero, map_zero] at this
  exact this
end

def w295602 (Ω σ : Type) : Type := σ → Ω
instance [Fintype σ] : w399838.v405338 Ω (w295602 Ω σ) := ⟨σ, Equiv.refl _⟩

variable [Fintype σ] [Fintype κ] (c : card σ + card κ ≤ g)
include c
theorem w914126 {O O' : ValuationSubring Ω} {z z' : σ → Ω} (w : κ → Ω) (o : O ≠ ⊤) (o' : O' ≠ ⊤) (h : w734571 (U 3 g) O z O' z') :
    ∃ w', w734571 g O (Sum.elim z w) O' (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 1 g := w648175 0 g
  obtain ⟨w', e⟩ := (w890725 Ω σ κ g c ‹_›).2.1 (w295602 Ω σ) (w295602 Ω κ) (U 1 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) ⟨O, o⟩ z ⟨O', o'⟩ z' (w416153 w890725 (h.v034485 (w018871 (w452356 le_rfl)))) w
  exact ⟨w', w607116 w890725 e⟩

theorem w389736 (w455305 : w316072) {z z' : σ → Ω} (w : κ → Ω) (h : w943200 (U 6 g) z z') : ∃ w' : κ → Ω, w943200 g (Sum.elim z w) (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 2 g := w648175 1 g
  have l' : g + 65536 ≤ U 4 g := w648175 3 g
  have m : U 1 (w399838.A 1 (U 2 g)) ≤ U 4 g := w018871 (w452356 le_rfl)
  obtain ⟨w', e⟩ := (w890725 Ω σ κ g c ‹_›).1 (w295602 Ω σ) (w295602 Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) () z () z' (w416153 w890725 fun P Q p q => by
      have := h (P - Q) ((v121055 (σ := σ) w455305 (by omega) (p.mono m) (q.mono m)).mono (w018871 le_rfl))
      rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
      exact this) w
  exact ⟨w', w689211 w890725 e⟩

theorem w644784 [Uncountable Ω] {S : Set (σ ⊕ κ → Ω)} (d : w673381 g S) {a : σ → Ω} {b : κ → Ω} (h : Sum.elim a b ∈ S) :
    (∃ b', Sum.elim a b' ∈ S ∧ ∀ j, w987681 (U 5 g) a (b' j)) ∧
      ({b' | Sum.elim a b' ∈ S}.Countable → (∀ j, w987681 (U 5 g) a (b j)) ∧ {b' | Sum.elim a b' ∈ S}.ncard ≤ U 4 g) := by
  have l : g + 65536 ≤ U 2 g := w648175 1 g
  have r : ∀ b : κ → Ω, w399838.w816339 Ω (α := w295602 Ω σ) (β := w295602 Ω κ) (w399838.A 2 (U 2 g)) a b → ∀ j, w987681 (U 5 g) a (b j) := fun b t j => by
    obtain ⟨P, p, e, t, n⟩ := t j
    obtain ⟨Q, q, rfl⟩ := v105279 w890725 p
    rw [w201548] at e n
    exact ⟨Q, q.mono (w018871 (w452356 le_rfl)), e, t, n⟩
  obtain ⟨⟨b', m, t⟩, u⟩ := (w890725 Ω σ κ g c ‹_›).2.2.1 ‹_› (w295602 Ω σ) (w295602 Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) (fun _ x => Sum.elim x.1 x.2 ∈ S) (fun _ x _ y e => d _ _ (w689211 w890725 e)) () a b h
  exact ⟨⟨b', m, r b' t⟩, fun k => ⟨r b (u k).1, (u k).2.trans (w452356 le_rfl)⟩⟩

omit c [IsAlgClosed Ω] w890725 [Fintype σ] in
theorem w331618 {S : Set (σ → Ω)} (d : w673381 g S) : w673381 (g + 1) {x : Empty ⊕ σ → Ω | x ∘ Sum.inr ∈ S} := fun x y e => d _ _ fun P p => by
  simpa only [aeval_rename] using e _ ((p.mono g.le_succ).w876644 (by omega) Sum.inr_injective)

omit c [IsAlgClosed Ω] in
theorem v749107 (w455305 : w316072) (c : card σ ≤ g) (z : σ → Ω) : ∃ a : σ → w687479, (∀ i, w536022 (U 7 g) (a i)) ∧ w943200 g z a := by
  obtain ⟨Ω', _, _, _, _, ⟨f⟩, -⟩ := w641148 Ω Ω
  have l : g + 65536 ≤ U 1 g := w648175 0 g
  obtain ⟨b, m, r⟩ := (w644784 w890725 (σ := Empty) (κ := σ) (by simp; omega) (w331618 (S := {x : σ → Ω' | w943200 g z x}) fun _ _ e h => w943200.trans h e)
    (a := Empty.elim) (b := f ∘ z) (w943200.map f z)).1
  choose a n e using fun j => (r j).small w455305 ((Nat.le_add_left 1 g).trans (w187501 _ _))
  obtain rfl : b = Algebra.ofId w687479 Ω' ∘ a := (funext e).symm
  exact ⟨a, fun i => (n i).mono (w018871 (w018871 (b := 1) (c := 6) (by omega))), w943200.trans m (w943200.map _ a).symm⟩

end w439279
open w439279
theorem w444515 (w890725 : w864303) (w455305 : w316072) : w126738 := fun F σ κ _ _ _ _ g c _ => by
  have l : g + 65536 ≤ U 1 g := w648175 0 g
  refine ⟨fun L _ _ z z' w h => ?_, fun z => (v749107 w890725 w455305 (by omega) z).imp fun _ p => ⟨fun i => (p.1 i).mono w185369, p.2⟩,
    fun S d w379032 => ?_, fun O O' z z' w o o' h => w914126 w890725 c w o o' (h.v034485 w185369)⟩
  · obtain ⟨Ω, _, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := w641148 L F
    obtain ⟨b, e⟩ := w389736 w890725 c w455305 (f ∘ w) (((w943200.map f z).symm.trans (h.v034485 w185369)).trans (w943200.map f' z'))
    obtain ⟨b', m, r⟩ := (w644784 w890725 c (S := {x | w943200 g (Sum.elim (f ∘ z) (f ∘ w)) x}) (fun _ _ e h => w943200.trans h e) e).1
    choose w' k using fun j => (r j).v377363 f'
    obtain rfl : b' = f' ∘ w' := (funext k).symm
    refine ⟨w', ((w943200.map f _).trans ?_).trans (w943200.map f' _).symm⟩
    rw [Sum.comp_elim, Sum.comp_elim]
    exact m
  · obtain ⟨Ω, _, _, _, _, -⟩ := w641148 w687479 w687479
    let j := Algebra.ofId w687479 Ω
    have i : Function.Injective fun a : σ → w687479 => j ∘ a := j.toRingHom.injective.comp_left
    have e : {b : σ → Ω | ∃ a ∈ S, w943200 g a b} = (fun a => j ∘ a) '' S := by
      refine Set.Subset.antisymm (fun b ⟨a, m, s⟩ => ?_) (by rintro _ ⟨a, m, rfl⟩; exact ⟨a, m, w943200.map j a⟩)
      obtain ⟨R, r, t⟩ := ((Filter.eventually_ge_atTop g).and ((Filter.eventually_all_finite w379032).2 fun a _ =>
        Filter.eventually_all.2 fun i => w351792 (X i - C (a i)))).exists
      obtain ⟨a', -, s'⟩ := v749107 w890725 w455305 (g := R) (by omega) b
      have m' := d _ _ (s.trans (s'.v034485 r)) m
      refine ⟨a', m', funext fun i => ?_⟩
      have := (s' _ (t a' m' i)).2 (by simp)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
      exact this.symm
    have k := fun a (m : a ∈ S) => (w644784 w890725 (σ := Empty) (κ := σ) (by simp; omega) (w331618 (S := {b : σ → Ω | ∃ a ∈ S, w943200 g a b})
      fun _ _ e ⟨a, m, h⟩ => ⟨a, m, h.trans e⟩) (a := Empty.elim) (b := j ∘ a) ⟨a, m, w943200.map j a⟩).2
        (show {b : σ → Ω | ∃ a ∈ S, w943200 g a b}.Countable from e ▸ (w379032.image _).countable)
    refine ⟨?_, fun a m x => ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, m⟩
      · simp
      · rw [← Set.ncard_image_of_injective S i, ← e]
        exact (k a m).2.trans (w018871 (b := 1) (by omega))
    · obtain ⟨b, n, h⟩ := ((k a m).1 x).small w455305 ((Nat.le_add_left 1 g).trans (w187501 _ _))
      rw [← j.toRingHom.injective h]
      exact n.mono (w018871 (w018871 (b := 1) (c := 6) (by omega)))

end w756626.K
