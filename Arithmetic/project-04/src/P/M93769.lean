import P.M95177
import P.M90400
set_option autoImplicit false

noncomputable section
namespace w258468.w069090.Y
open MvPolynomial IntermediateField Set GT w803620.v893965 w258468.W
open w848704 (w508020)
theorem v761359 {m j x : ℕ} (e : 6 ≤ m) (h : j ≤ 10 ^ 7) : w199358 m j x ≤ ack (m + 2) (x + 1) := by
  refine w895310.trans ((ack_mono_right _ (le_trans ?_ (((w641148 e).1.trans_eq (ack_succ_succ m x).symm).trans (ack_succ_right_le_ack_succ_left _ x)))).trans_eq (ack_succ_succ _ x).symm)
  have a := (w641148 (x := x) (e.trans m.le_succ)).2
  have b := lt_ack_right (m + 1) x
  generalize ack (m + 1) x = y at a b
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 ≤ y + 2 by omega))
  exact le_trans (by omega) ((Nat.mul_le_mul_right (y + 2) (Nat.pow_le_pow_left (show 252 ≤ y + 2 by omega) 2)).trans_eq (pow_succ _ _).symm)
variable {k : Type} [Field k] {N M c d : ℕ} {X : Set (Fin N → k)}
def w775528 (c d : ℕ) (P X : Set (Fin N → k)) : Prop := ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ c ∧ P ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 d Z ∧ ∀ e, ¬ w685947 e Z
theorem w934679 (h : v468098 c X) (l : c ≤ d) : v468098 d X := h.imp fun _ h => ⟨fun A a => (h.1 A a).trans l, h.2⟩
theorem v957874 (f : (Fin M → k) →ₗ[k] Fin N → k) : ∃ u : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin M) k, ∀ A, (u A).totalDegree ≤ A.totalDegree ∧ ∀ x, eval x (u A) = eval (f x) A := by
  refine ⟨aeval fun i => ∑ j, f (fun l => if j = l then 1 else 0) i • MvPolynomial.X j, fun A => ⟨?_, fun x => ?_⟩⟩
  · rw [aeval_def, eval₂_eq]
    refine totalDegree_finsetSum_le fun α a => (totalDegree_mul _ _).trans (le_trans (add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans (totalDegree_X j).le))))) ?_)
    exact (zero_add _).trans_le (le_totalDegree a)
  · refine (comp_aeval_apply _ (aeval x) A).trans (congrArg (eval · A) (funext fun i => ?_))
    rw [f.pi_apply_eq_sum_univ x]
    simp [mul_comm]
def v510590 (f : (Fin M → k) → Fin N → k) (Z : Set (Fin M → k)) : Set (Fin N → k) := {y | ∀ P, (∀ x ∈ Z, eval (f x) P = 0) → eval y P = 0}
theorem w373349 (tr : ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L), w909576 k K → w909576 k (adjoin k (range j))) (f : (Fin M → k) →ₗ[k] Fin N → k)
    (h : v468098 c X) {Z : Set (Fin M → k)} (i : w508020 (f ⁻¹' X) Z) : w508020 X (v510590 f Z) ∧ ∀ e, w685947 e (v510590 f Z) → w685947 e Z := by
  obtain ⟨u, hu⟩ := v957874 f
  obtain ⟨T, -, rfl⟩ := h
  obtain ⟨⟨T', hT⟩, ⟨x₀, m₀⟩, pr⟩ := i
  have v : ∀ P, (∀ y ∈ v510590 f Z, eval y P = 0) ↔ ∀ x ∈ Z, eval x (u P) = 0 := fun P =>
    ⟨fun a x m => ((hu P).2 x).trans (a _ fun Q b => b x m), fun a y m => m P fun x b => ((hu P).2 x).symm.trans (a x b)⟩
  refine ⟨⟨⟨{P | ∀ x ∈ Z, eval (f x) P = 0}, Set.ext fun y => ⟨fun m => ⟨fun A a => m A fun x b => (hT.le b).1 A a, m⟩, fun m => m.2⟩⟩, ⟨f x₀, fun Q b => b x₀ m₀⟩, fun A B a => ?_⟩, ?_⟩
  · rw [v, v]
    exact pr _ _ (map_mul u A B ▸ (v _).1 a)
  rintro e ⟨L, _, _, ξ, a, b, _, g, d1, d2, rfl, n, gt⟩
  obtain ⟨L', _, _, η, g'⟩ := w803620.w254386.gen Z ⟨x₀, m₀⟩ pr
  have q : ∀ P, aeval η (u P) = 0 ↔ aeval ξ P = 0 := fun P => by rw [g, g', v]
  have := RingHom.ker_isPrime (aeval (R := k) ξ)
  have r : ∀ (E : Type) [Field E] [Algebra k E] (s : MvPolynomial (Fin N) k →ₐ[k] E), (∀ P, s P = 0 ↔ aeval ξ P = 0) →
      ∃ φ : (RingHom.ker (aeval (R := k) ξ)).ResidueField →ₐ[k] E, ∀ P, φ (algebraMap _ _ P) = s P := fun E _ _ s p =>
    ⟨Ideal.ResidueField.liftₐ (RingHom.ker (aeval (R := k) ξ)) s (fun P o => (p P).2 o) fun P o => Ne.isUnit (mt (p P).1 o), Ideal.ResidueField.lift_algebraMap (RingHom.ker (aeval (R := k) ξ)) s.toRingHom (fun P o => (p P).2 o) fun P o => Ne.isUnit (mt (p P).1 o)⟩
  obtain ⟨φ, hφ⟩ := r L (aeval ξ) fun _ => Iff.rfl
  obtain ⟨ψ, hψ⟩ := r L' ((aeval η).comp u) q
  let w := fun i => algebraMap _ (RingHom.ker (aeval (R := k) ξ)).ResidueField (a i) / algebraMap _ _ b
  have e1 : (adjoin k (range w)).map φ = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b) := by
    rw [adjoin_map, ← range_comp]
    exact congrArg (fun s => adjoin k (range s)) (funext fun i => (map_div₀ φ _ _).trans (congrArg₂ (· / ·) (hφ _) (hφ _)))
  have e2 : (adjoin k (range w)).map ψ = adjoin k (range fun i => aeval η (u (a i)) / aeval η (u b)) := by
    rw [adjoin_map, ← range_comp]
    exact congrArg (fun s => adjoin k (range s)) (funext fun i => (map_div₀ ψ _ _).trans (congrArg₂ (· / ·) (hψ _) (hψ _)))
  rw [← e1] at n gt
  refine ⟨L', inferInstance, inferInstance, η, u ∘ a, u b, _, g', fun i => (hu _).1.trans (d1 i), (hu _).1.trans d2, e2, fun z => n ?_, ?_⟩
  · rw [map_injective ψ (z.trans (IntermediateField.map_bot ψ).symm), IntermediateField.map_bot]
  · have t := tr _ L' ((ψ.comp (adjoin k (range w)).val).comp (equivMap _ φ).symm.toAlgHom) gt
    rwa [show range ((ψ.comp (adjoin k (range w)).val).comp (equivMap _ φ).symm.toAlgHom) = (adjoin k (range w)).map ψ from
      ((equivMap _ φ).symm.surjective.range_comp (ψ ∘ Subtype.val)).trans (image_eq_range ψ _).symm, adjoin_self] at t
theorem w551448 {Ω : Type} [Field Ω] [Algebra Ω k] (K : IntermediateField Ω k) (h : Module.rank Ω K ≤ d) :
    ∃ f : (Fin (N * d) → k) →ₗ[k] Fin N → k, ∀ x, (∀ i, x i ∈ K) → ∃ y, f y = x ∧ ∀ j, y j ∈ range (algebraMap Ω k) := by
  have : Module.Finite Ω K := Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Module.finrank_le_of_rank_le h)
  subst hr
  let b := Module.finBasis Ω K
  refine ⟨LinearMap.pi fun i => ∑ j, (b j : k) • LinearMap.proj (finProdFinEquiv (i, j.castAdd r)), fun x m => ⟨fun o => algebraMap Ω k
    (Fin.append (b.repr ⟨_, m (finProdFinEquiv.symm o).1⟩) 0 (finProdFinEquiv.symm o).2), funext fun i => ?_, fun _ => ⟨_, rfl⟩⟩⟩
  refine Eq.trans ?_ (congrArg K.val (b.sum_repr ⟨_, m i⟩))
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Equiv.symm_apply_apply, Fin.append_left, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm
theorem v879284 {P : Set (Fin N → k)} (h : w775528 c d P X) (g : ∃ e, w685947 e X) : ∃ A : MvPolynomial (Fin N) k, A.totalDegree ≤ c * d ∧ (∃ x ∈ X, eval x A ≠ 0) ∧ ∀ x ∈ P, eval x A = 0 := by
  obtain ⟨𝒵, n, s, h⟩ := h
  obtain ⟨e, g⟩ := g
  obtain ⟨L, _, _, ξ, -, -, -, q, -⟩ := id g
  lift 𝒵 to Finset (Set (Fin N → k)) using finite_of_encard_le_coe n
  have : ∀ Z ∈ 𝒵, ∃ A : MvPolynomial (Fin N) k, A.totalDegree ≤ d ∧ aeval ξ A ≠ 0 ∧ ∀ x ∈ Z, eval x A = 0 := fun Z m => by_contra fun z => by
    obtain ⟨⟨⟨T', a⟩, -⟩, ⟨T, l, b⟩, o⟩ := h Z m
    exact o e ((Set.ext fun x => ⟨fun p => b.ge fun A r => (q A).1 (by_contra fun y => z ⟨A, l A r, y, fun x p => b.le p A r⟩) x p, fun p => (a.le p).1⟩ : X = Z) ▸ g)
  choose! A a1 a2 a3 using this
  refine ⟨∏ Z ∈ 𝒵, A Z, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ d a1).trans (Nat.mul_le_mul_right d (by simpa using n))), by_contra fun z =>
    Finset.prod_ne_zero_iff.2 a2 ((map_prod _ _ _).symm.trans ((q _).2 fun x p => by_contra fun y => z ⟨x, p, y⟩)), fun x p => ?_⟩
  obtain ⟨Z, m, r⟩ := s p
  exact (map_prod _ _ _).trans (Finset.prod_eq_zero m (a3 Z m x r))
theorem v655071 {P : Set (Fin N → k)} (h : w775528 c d P X) (hg : ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L), (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) →
    w909576 k (adjoin k (range ξ))) : P.encard ≤ c := by
  obtain ⟨𝒵, hc, hu, hz⟩ := h
  refine (w803620.w254386.w361913 𝒵 _ hu fun Z w512847 => ?_).trans hc
  obtain ⟨⟨⟨T, hT⟩, w713276, hp⟩, -, hd⟩ := hz Z w512847
  replace hd := hd N
  have w437781 : Z ⊆ X := fun x hx => (hT ▸ hx : x ∈ {x ∈ X | ∀ A ∈ T, eval x A = 0}).1
  obtain ⟨L, _, _, ξ, hξ⟩ := w803620.w254386.gen Z w713276 hp
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd ⟨L, inferInstance, inferInstance, ξ, MvPolynomial.X, 1, adjoin k (range ξ), hξ, fun i => ?_, ?_, ?_, hb,
      hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (w437781 hx)⟩
    · rw [totalDegree_X]
      exact i.pos
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]
theorem push (tr : ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L), w909576 k K → w909576 k (adjoin k (range j))) [Algebra ℚ k] {Ω : IntermediateField ℚ k}
    (K : IntermediateField Ω k) {σ : ℕ} (h : Module.rank Ω K ≤ σ) (x : v468098 σ X) (a : ∀ Y : Set (Fin (N * σ) → k), v468098 σ Y → w775528 c c (v566686 Ω Y) Y)
    (b : ∀ Z, v468098 c Z → ∀ f : (Fin (N * σ) → k) →ₗ[k] Fin N → k, v468098 d (v510590 f Z)) : w775528 c d (v566686 K X) X := by
  obtain ⟨f, hf⟩ := w551448 (N := N) K h
  obtain ⟨u, hu⟩ := v957874 f
  obtain ⟨𝒵, n, s, z⟩ := a (f ⁻¹' X) (let ⟨T, l, e⟩ := x; ⟨u '' T, forall_mem_image.2 fun A m => (hu A).1.trans (l A m), Set.ext fun y => by simp [e, (hu _).2]⟩)
  refine ⟨v510590 f '' 𝒵, (encard_image_le _ _).trans n, fun y m => ?_, forall_mem_image.2 fun Z m => ⟨(w373349 tr f x (z Z m).1).1, b Z (z Z m).2.1 f, fun e o => (z Z m).2.2 e ((w373349 tr f x (z Z m).1).2 e o)⟩⟩
  obtain ⟨w, rfl, p⟩ := hf y m.2
  obtain ⟨Z, q, r⟩ := s (⟨m.1, fun j => let ⟨o, e⟩ := p j; e ▸ o.2⟩ : w ∈ v566686 Ω (f ⁻¹' X))
  exact ⟨_, ⟨Z, q, rfl⟩, fun P v => v w r⟩
section
variable {K : Type} [Field K] [Algebra k K]
theorem w807418 (P : MvPolynomial (Fin N) K) : ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ P.totalDegree) ∧ ∀ x, eval (algebraMap k K ∘ x) P = 0 ↔ ∀ A ∈ T, eval x A = 0 := by
  refine ⟨range fun l : Module.Dual k K => ∑ α ∈ P.support, monomial α (l (P.coeff α)), forall_mem_range.2 fun l => totalDegree_finsetSum_le fun α a =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree a), fun x => ?_⟩
  rw [forall_mem_range, ← Module.forall_dual_apply_eq_zero_iff k]
  refine forall_congr' fun l => Eq.congr_left ?_
  rw [eval_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eval_monomial, mul_comm (l _), ← smul_eq_mul (α.prod _), ← map_smul, Algebra.smul_def, mul_comm]
  simp [Finsupp.prod]
theorem w657581 {Z : Set (Fin N → K)} (h : v468098 d Z) : v468098 d {x | algebraMap k K ∘ x ∈ Z} := by
  obtain ⟨T, l, rfl⟩ := h
  choose U u v using w807418 (k := k) (K := K) (N := N)
  exact ⟨⋃ P ∈ T, U P, fun A a => let ⟨P, p, q⟩ := mem_iUnion₂.1 a; (u P A q).trans (l P p), Set.ext fun x => ⟨fun m A a => let ⟨P, p, q⟩ := mem_iUnion₂.1 a; (v P x).1 (m P p) A q,
    fun m P p => (v P x).2 fun A a => m A (mem_biUnion p a)⟩⟩
theorem w468006 (x : Fin N → k) (P : MvPolynomial (Fin N) k) : aeval (algebraMap k K ∘ x) P = 0 ↔ eval x P = 0 := by
  rw [show aeval (algebraMap k K ∘ x) P = algebraMap k K (eval x P) from aeval_algebraMap_apply K x P, map_eq_zero]
variable [IsAlgClosed k]
variable (K) in
theorem w548574 (h : v468098 d X) : ∃ Y : Set (Fin N → K), v468098 d Y ∧ (∀ x, algebraMap k K ∘ x ∈ Y ↔ x ∈ X) ∧ ∀ P, (∀ x ∈ X, eval x P = 0) → ∀ y ∈ Y, aeval y P = 0 := by
  obtain ⟨T, l, rfl⟩ := h
  refine ⟨{y | ∀ A ∈ T, aeval y A = 0}, ⟨map (algebraMap k K) '' T, forall_mem_image.2 fun A a => (Finset.sup_mono (support_map_subset _ _)).trans (l A a),
    Set.ext fun y => by simp [eval_map, aeval_def]⟩, fun x => forall₂_congr fun A _ => w468006 x A, fun P p y m => ?_⟩
  exact ((RingHom.ker_isPrime (aeval (R := k) y)).radical_le_iff.2 (Ideal.span_le.2 m)) ((vanishingIdeal_zeroLocus_eq_radical (K := k) (Ideal.span T)).le fun x q => p x fun A a => q A (Ideal.subset_span a))
theorem w037300 (h : v468098 c X) (a : ∀ Y : Set (Fin N → K), v468098 c Y → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ d ∧ ⋃₀ 𝒵 = Y ∧ ∀ Z ∈ 𝒵, w508020 Y Z ∧ v468098 d Z) :
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ d ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 d Z := by
  obtain ⟨Y, w223984, y2, w501625⟩ := w548574 K h
  obtain ⟨𝒵, n, rfl, z⟩ := a Y w223984
  obtain ⟨T, -, hT⟩ := h
  lift 𝒵 to Finset (Set (Fin N → K)) using finite_of_encard_le_coe n
  let V : Set (Fin N → K) → Set (Fin N → k) := fun Z => zeroLocus k (vanishingIdeal k Z)
  have pr : ∀ Z ∈ 𝒵, (vanishingIdeal k Z).IsPrime := fun Z m => ⟨(Ideal.ne_top_iff_one _).2 fun o => let ⟨x, q⟩ := (z Z m).1.2.1; one_ne_zero ((map_one _).symm.trans (o x q)), fun {A B} o => by
    simpa only [eval_map, ← aeval_def, mem_vanishingIdeal_iff] using (z Z m).1.2.2 (map (algebraMap k K) A) (map (algebraMap k K) B) fun x q => by rw [← map_mul, eval_map]; exact o x q⟩
  have v : ∀ Z ∈ 𝒵, vanishingIdeal k (V Z) = vanishingIdeal k Z := fun Z m => (vanishingIdeal_zeroLocus_eq_radical _).trans (pr Z m).radical
  have s1 : ∀ Z x, algebraMap k K ∘ x ∈ Z → x ∈ V Z := fun Z x m A o => (w468006 x A).1 (o _ m)
  have s2 : ∀ Z ∈ 𝒵, V Z ⊆ X := fun Z m x q => hT.ge fun A o => q A fun w r => w501625 A (fun x' r' => hT.le r' A o) w ⟨Z, m, r⟩
  have w624511 : ∀ Z ∈ 𝒵, ∃ Z' ∈ 𝒵, ∀ x ∈ V Z, algebraMap k K ∘ x ∈ Z' := fun Z m => by_contra fun o => by
    have : ∀ Z' ∈ 𝒵, ∃ A ∉ vanishingIdeal k Z, ∀ x, algebraMap k K ∘ x ∈ Z' → eval x A = 0 := fun Z' m' => by_contra fun u => by
      obtain ⟨U, -, e⟩ := w657581 (k := k) (z Z' m').2
      exact o ⟨Z', m', fun x q => e.ge fun A r => q A (by_contra fun w => u ⟨A, w, fun x' r' => e.le r' A r⟩)⟩
    choose! A a1 a2 using this
    have := pr Z m
    obtain ⟨Z', m', u⟩ := Ideal.IsPrime.prod_mem_iff.1 ((v Z m).le (show ∏ Z' ∈ 𝒵, A Z' ∈ _ from fun x q => let ⟨Z', m', r⟩ := (y2 x).2 (s2 Z m q)
      (map_prod _ _ _).trans (Finset.prod_eq_zero m' (a2 Z' m' x r))))
    exact a1 Z' m' u
  refine ⟨V '' {Z ∈ (𝒵 : Set _) | V Z = {x | algebraMap k K ∘ x ∈ Z}}, (encard_image_le _ _).trans ((encard_le_encard (sep_subset _ _)).trans n), subset_antisymm (sUnion_subset (forall_mem_image.2 fun Z m => s2 Z m.1))
    fun x q => ?_, forall_mem_image.2 fun Z m => ⟨⟨⟨vanishingIdeal k Z, Set.ext fun x => ⟨fun r => ⟨s2 Z m.1 r, r⟩, fun r => r.2⟩⟩, nonempty_iff_ne_empty.2 fun o => (pr Z m.1).ne_top ?_, fun A B r =>
      ((pr Z m.1).mem_or_mem ((v Z m.1).le r)).imp (fun a x r => r A a) fun a x r => r B a⟩, m.2 ▸ w657581 (z Z m.1).2⟩⟩
  · obtain ⟨Z₀, m₀, r⟩ := (y2 x).2 q
    obtain ⟨_, l, ⟨Z, m, rfl⟩, w382937⟩ := (𝒵.finite_toSet.image V).exists_le_maximal ⟨Z₀, m₀, rfl⟩
    obtain ⟨Z', m', u⟩ := w624511 Z m
    exact ⟨_, ⟨Z', ⟨m', subset_antisymm (fun w p => u w (w382937 ⟨Z', m', rfl⟩ (fun w p => s1 _ _ (u w p)) p)) (s1 Z')⟩, rfl⟩, s1 _ _ (u x (l (s1 _ _ r)))⟩
  · rw [← v Z m.1, o, vanishingIdeal_empty]
theorem proj (h : v468098 c X) (f : (Fin N → k) →ₗ[k] Fin M → k) (a : ∀ Y : Set (Fin (N + M) → K), v468098 (c + 1) Y → v468098 d (v510590 (· ∘ Fin.natAdd N) Y)) : v468098 d (v510590 f X) := by
  obtain ⟨T, l, hT⟩ := h
  obtain ⟨u, hu⟩ := v957874 (LinearMap.funLeft k k (Fin.castAdd (n := N) M))
  obtain ⟨u', hu'⟩ := v957874 (LinearMap.funLeft k k (Fin.natAdd N) - f ∘ₗ LinearMap.funLeft k k (Fin.castAdd M))
  obtain ⟨Y, w223984, y2, w501625⟩ := w548574 K (d := c + 1) (X := {z | z ∘ Fin.castAdd M ∈ X ∧ z ∘ Fin.natAdd N = f (z ∘ Fin.castAdd M)}) ⟨u '' T ∪ range fun i => u' (MvPolynomial.X i), by
    rintro _ (⟨A, m, rfl⟩ | ⟨i, rfl⟩)
    exacts [(hu A).1.trans ((l A m).trans c.le_succ), (hu' _).1.trans ((totalDegree_X i).trans_le (Nat.le_add_left 1 c))], Set.ext fun z => by
      simp only [hT, mem_setOf_eq, mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, (hu _).2, (hu' _).2, eval_X]
      exact and_congr Iff.rfl (funext_iff.trans (forall_congr' fun i => sub_eq_zero.symm))⟩
  refine (Set.ext fun y => ⟨fun m P p => (w468006 y P).1 ((eval_map _ _ P).symm.trans (m _ fun z q => (eval_map _ _ P).trans ((aeval_rename _ z P).symm.trans (w501625 _ (fun x r => ?_) z q)))), fun m P p => ?_⟩ :
    {x | algebraMap k K ∘ x ∈ v510590 (· ∘ Fin.natAdd N) Y} = v510590 f X) ▸ w657581 (a Y w223984)
  · rw [eval_rename, r.2]
    exact p _ r.1
  · obtain ⟨U, -, v⟩ := w807418 (k := k) P
    refine (v y).2 fun A o => m A fun x q => (v _).1 ?_ A o
    have e1 : Fin.append x (f x) ∘ Fin.castAdd M = x := funext (Fin.append_left _ _)
    have e2 : Fin.append x (f x) ∘ Fin.natAdd N = f x := funext (Fin.append_right _ _)
    rw [← e2]
    exact p (algebraMap k K ∘ Fin.append x (f x)) ((y2 _).2 ⟨by rwa [e1], by rw [e1, e2]⟩)
end
end w258468.w069090.Y
