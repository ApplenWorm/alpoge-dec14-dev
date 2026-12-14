import P.M08785
import P.M20706
import P.M26511
import P.M85104
import P.M86472
import P.M78913
import P.M12442
import P.M92473

open w403962 w403962.w864268 w403962.v724242 w403962.v050459 w403962.w730781 w403962.w732699
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain w595962 v531393 w325710

namespace w630365

open w293838 (w539110)

variable {K : w186652} {A B : w864268 K} {b n m g : ℕ}

abbrev w864268.w944370 {F : Type} [Field F] (A : w864268 F) : w440208 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev w893533 (A : w440208 K) : w864268 K := ⟨.mk A.X, A.proper, A.integral⟩

private theorem w955596 {w} : A.w493940 w ↔ w145920 A.w944370 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => w511088.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z =>
    s.2 z z.2) n P.w361092 E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [w267244] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg w511088.v036027 (h ⟨s.toRingEquiv,
      fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [w762857] using hs⟩ n (.ofMul P) (by
        simpa [w267244] using hn) hP)⟩

private theorem w032898 [NumberField K] {w} : A.w966096 w ↔ w145920 A.w944370 w :=
  (w954889 K A.w944370 w).symm

private theorem w921658 [NumberField K] {δ : 𝓞 K} :
    A.w085875 b δ ↔ w595962.w085875 b (δ : K) A.w944370 :=
  and_congr_right' (forall_congr' fun _ =>
    ⟨fun h E u => w032898.1 (h ((v699351 E δ).1 u)),
    fun h u => w032898.2 fun s ⟨E, hs⟩ => h E ((v699351 E δ).2 u) s ⟨E, hs⟩⟩)

private theorem w892896 {o Z} : A.w848504 o Z ↔ ∃ c : w595962.w874488 A.X (Fin m),
    c.w375031 (0 : w620177 A.w944370).v036027 o ∧
      ∀ y, (∃ P : w620177 A.w944370, c.w375031 P.v036027 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

private theorem w156126 {σ Λ} : A.w248542 σ Λ ↔
    ∃ (U : _) (t : Fin (w752377 A.w944370) → _) (u : _ →+ w511088 A.w944370 σ),
      w573454 (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem w848718 (h : w926949 A.w944370 B.w944370) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    w309248 (S := Set.univ) (Set.image_univ ▸ w675366
      (algebraMap K w687479) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg w511088.w361092 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem w289211 {A : w440208 K} {σ U} {t : Fin g → _} {u : _ →+ w511088 A σ}
    (h : w573454 (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) :
      Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const
    ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

private theorem w275898 {M D D' E : ℕ} {L : w158202} [NumberField L]
    (z : w644027 g M L)
    (M₀ : M ≠ 0) (w376869 : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    w202907 ⟨z.Ω, z.w499241⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.w134605 M₀ w376869
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem w873863 {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, w401219 g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → w491250 g M d k (D' (g, d, k)) (E' (g, d, k))) :
    v849713 fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := w156126.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, w376869, h⟩ := h A.v931964
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.w944370 S σ U t u le_rfl rfl (fun w hw => w032898.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.w499241⟩, ⟨N, Q, w289211 hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      w275898 z M₀ w376869 (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, w376869, h⟩ := h' A.v931964
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.w944370 S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => w032898.1 (good w hw)) hu Ω.2 N₀ (fun v w573381 => (h₁ v w573381).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.w499241⟩ = Ω := Subtype.ext e
    exact w275898 z M₀ w376869 (by positivity) hL h₄ le_add_self

theorem w982893 {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero =>
    exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim,
        ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem w923267 {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v :=
    fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v =>
      ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e =>
      e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

open w403962.w864268.Complex in
theorem w496318 {F : Type} [Field F] (A : w864268 F) :
    ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := w313078 ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((w214704 C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (w864268.Complex.w860752 C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', w512847⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val w512847, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.v299143 θ y))

theorem w515974 (i : A.toGrp ≅ B.toGrp) {o : Fin m → _} {Z} (h : B.w848504 o Z) :
    A.w848504 o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := w892896.1 h
  refine w892896.2 ⟨w874488.v663963 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [w874488.w859746 c]
    have : (0 : w620177 A.w944370).v036027 ≫ f.hom.left =
      (0 : w620177 B.w944370).v036027 :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.w361092 ≫ f.hom), (w874488.w859746 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.w361092 ≫ f.inv), (w874488.w859746 c f _ y).2 ?_⟩
    have : P.v036027 = ((P.w361092 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

private theorem w086598 [NumberField K] : w723080 A := by
  refine ⟨?_, fun _ => w032898.trans w955596.symm, ?_, fun σ => ?_, fun B =>
    ⟨fun m o Z h =>
    ⟨fun h' => ?_, fun ⟨f⟩ => w515974 f.symm h⟩, fun b δ f k => ⟨.trans (Eq.le ?_) k.1,
      fun w hw =>
      (k.2 w hw).imp fun _ ⟨p, q, r, ⟨i⟩⟩ => ⟨p, q, r, ⟨f.symm ≪≫ i⟩⟩⟩⟩⟩
  · obtain ⟨n, h⟩ := w496318 A
    rw [w864268.v931964, h]
    rfl
  · obtain ⟨S, hS⟩ := (w143598 K A.w944370).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (w032898.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := w939134 A.w944370 σ
    exact ⟨_, w156126.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := w892896.1 h
    obtain ⟨c', o₂, h'⟩ := w892896.1 h'
    exact w848718 (w297701 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · unfold w864268.v931964
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso ((Grp.forget _).mapIso f)).hom.homeomorph.isHomeomorph ▸ rfl

private theorem w653809 (Ω : w137641 g) : w252331 Ω ≠ 0 := fun e => by
  have h : w021954 Ω.1 := Ω.2
  refine w971493 h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : w439130.w611278.w667951 8 Ω.1 c = w252331 Ω c := by
    unfold w252331 w439130.w611278.w667951 w439130.w611278.w304546
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [w334906 h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [w595962.w944069 h, w360844, zero_add, ← w071700, a, mul_zero,
    Pi.zero_apply]

theorem w395860 : w731238 := by
  refine ⟨fun K _ => ⟨⟨?_, w923267⟩, fun _ => w086598⟩, fun _ _ => w496318,
    fun g =>
    ⟨w653809, ?_, ?_, fun n h =>
      have ⟨K, i, A, k⟩ := w242280 g n h; ⟨K, i, w893533 A, k⟩⟩⟩
  · let β := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j => β.repr (β i * β j) k,
      fun i j => ?_⟩
    simpa only [β, map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using
      (congrArg (algebraMap _ K) (β.sum_repr (β i * β j))).symm
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, w976298, N₀, h⟩ := w769606 g
    exact ⟨K, ‹_›, w893533 A, d, σ, _, ⟨Ω, w976298⟩, w156126.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ =>
        nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩
  · obtain ⟨K, _, A, w, d, h⟩ := w809027 _ g.succ_ne_zero
    exact ⟨K, ‹_›, w893533 A, d, w, mt w032898.1 h⟩

private theorem w716061 {H : ℕ → ℕ → ℕ} (h : ∀ b n, ∀ g ≤ b, w574526 g (min b n) n (H b n)) :
    v028199 fun b n => (b + 1) * H b n := fun b n K _ d D => by
  choose l hl hl' using fun g : Fin (b + 1) => w982893
    (r := fun A B : w864268 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H b n) (p := fun A => A.v931964 = g ∧ A.w085875 b n.factorial) fun f hf =>
      (h b n g g.is_le K (fun i => (f i).w944370) d D (fun i => (hf i).1) fun i w E lt =>
        w032898.1
        ((hf i).2.2 w (by
          rwa [← not_le, ← E.prime.1.dvd_factorial, ← w093269 E, w267244,
            Int.cast_natCast] at lt))).imp
          fun _ => Exists.imp fun _ k => ⟨k.1, w848718 k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl,
    good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

private theorem w275578 {β : Basis (Fin n) ℚ K} {x : w363232 n} :
    w807485 (v994059 β) x A ↔ w595962.w807485 (x.v377247 β) A.w944370 := by
  refine w892896.trans (Iff.trans ?_ ((and_iff_right fun a ha =>
    ?_).trans (and_iff_right fun Q hQ t ht => ?_)).symm)
  · exact exists_congr fun _ => and_congr_right' (forall_congr' fun _ => iff_congr .rfl
      (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm))
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

private theorem w156680 {Φ : w552050} {Q : ∀ {X : Type}, (X → Prop) →
    Prop} (h : ∀ (K : w158202) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, w839453 β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (v994059 β δ) →
      (∀ x ∈ Φ T δ b, ∃ A : w440208 K, w595962.w085875 b (v994059 β δ) A ∧
        w595962.w807485 (w363232.v377247 β x) A) ∧
        ∀ A : w440208 K, w595962.w085875 b (v994059 β δ) A →
          Q fun x => x ∈ Φ T δ b ∧ w595962.w807485 (w363232.v377247 β x) A) :
    v954533 Φ Q := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : v864631)) = v994059 β := funext fun v => by
    rw [v994059, Basis.equivFun_symm_apply]
  have e₂ : v994059 β (β.equivFun δ) = (δ : K) := by
    rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨p, q⟩ :=
    h K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  simp only [e₁, w275578, w921658, ← e₂]
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨w893533 A, k⟩, fun A => q A.w944370⟩

attribute [local irreducible] Computable v531393.v487260 w385343 in
theorem w562623 : v918386 := by
  refine ⟨w395860, fun e C => ⟨fun h => ⟨?_,
    fun g d F _ _ A hg hd => (w810441 e C h g d).v900834 F A.w944370 hd hg,
    w716061 fun b n => (w124117 e C h b n _ le_rfl).classes,
      w156680 (w207492 e C h),
    w156680 fun K _ n β T t δ b o i => (w211716 e C h K n β T t δ b o i).imp_right fun ⟨p,
      q⟩ A good =>
      (p A good).imp fun x k => ⟨k, fun y l => q y l.1 x k.1 A A l.2 k.2 ⟨.refl _, .id _,
        fun _ => by simp⟩⟩⟩,
    w156680 fun K _ n β T t δ b o i => ⟨w403414 e C K n β T t δ b o i, fun _ _ => trivial⟩,
    fun he hC => ⟨w761112 he hC, w980719 he hC, ?_⟩⟩⟩
  · have h := w079816 h
    exact w873863
      (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ =>
        (h (8 * g)).2.2.w130022 (h _).1 (h _).2.1 fun _ => w312143 _⟩)
      fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk =>
        (h g).2.2.w653840 (h g).1 (h g).2.1 hk fun _ => w312143 _⟩
  · have E := (w475071 (w652980 he)
      (w451781 he hC (w652980 he))).comp (.fst (α := ℕ) (β := ℕ))
    exact w470174.w912365 (w470174.w760388 .fst (.const 1))
      (w041307 .fst (w012552 .fst E .snd) .snd)

end w630365
