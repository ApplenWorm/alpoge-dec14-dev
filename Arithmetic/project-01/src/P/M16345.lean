import P.M84087
import P.M14019
import P.M84162
import P.M38877
import P.M46779
import P.M06809
import P.M48535
import P.M01462

namespace w599636

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix IntermediateField IsDedekindDomain w807688 w595962

variable {K : w186652} {A B : w864268 K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev w864268.w944370 (A : w864268 K) : w589644 K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev w893533 (A : w589644 K) : w864268 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem w032898 {w} : A.w966096 w ↔ w807688.w966096 A.w944370 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => w300491.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [w385141] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg w300491.v207258 (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [w963085] using hs⟩ n (.ofMul P) (by simpa [w385141] using hn) hP)⟩

theorem w564551 : A.w085875 b n.factorial ↔ w595962.w205631 b n A.w944370 := by
  have e : ∀ (w : w793557 K) (E : v200799 w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← w093269 E, w385141, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => w032898.1 (h w ((e w E).2 lt)),
    fun h w hw => w032898.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

theorem w921658 [NumberField K] {δ : 𝓞 K} : A.w085875 b δ ↔ w595962.w085875 b (δ : K) A.w944370 :=
  and_congr_right' (forall_congr' fun _ => ⟨fun h E u => w032898.1 (h ((v699351 E δ).1 u)),
    fun h u => w032898.2 fun s ⟨E, hs⟩ => h E ((v699351 E δ).2 u) s ⟨E, hs⟩⟩)

theorem w892896 {o Z} : A.w848504 o Z ↔ ∃ c : w595962.w874488 A.X (Fin m),
    c.w375031 (0 : w207321 A.w944370).v207258 o ∧
      ∀ y, (∃ P : w207321 A.w944370, c.w375031 P.v207258 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem w156126 {σ Λ} : A.w248542 σ Λ ↔
    ∃ (U : _) (t : Fin (dim A.w944370) → _) (u : _ →+ w300491 A.w944370 σ), w236420 (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem w848718 (h : w926949 A.w944370 B.w944370) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    w123946.v849161 (S := Set.univ) (Set.image_univ ▸ w123946.v896483 (algebraMap K w340002) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg w300491.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem w289211 {A : w589644 K} {σ U} {t : Fin g → _} {u : _ →+ w300491 A σ} (h : w236420 (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) : Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem w275898 {M D D' E : ℕ} {L : w870640} [NumberField L] (z : w644027 g M L) (M₀ : M ≠ 0) (w376869 : 8 ∣ M) {x : ℝ}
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
  | zero => exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim, ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem w716061 (hβ : Computable β) (h : w955349 β) : v028199 β := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ d D => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => w982893
    (r := fun A B : w864268 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.v931964 = g ∧ A.w085875 (β n) n.factorial) fun f hf =>
      (h n g g.is_le K (fun i => (f i).w944370) d D (fun i => (hf i).1) fun i => (w564551.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, w848718 k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem w742031 {t : ℕ → ℕ → ℕ} (h : ∀ g d, w296817 g d (t g d)) : v502029 t :=
  fun K _ A => (h _ _ K A.w944370 le_rfl le_rfl).1

theorem w923267 {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v := fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v => ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e => e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

theorem w789656 [NumberField K] : w570397 K :=
  ⟨(Field.exists_primitive_element ℚ K).elim fun α h => ⟨α, by rw [← lift_adjoin_simple, h, lift_top]⟩,
    fun w => (v790910.w153490 w).elim fun E => ⟨E.p, E.prime, E.e, E.above⟩, w923267⟩

theorem w086598 [NumberField K] : w723080 A := by
  refine ⟨fun w h => w032898.2 (w150752 K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩
  · obtain ⟨S, hS⟩ := (w143598 K A.w944370).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (w032898.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := w939134 A.w944370 σ
    exact ⟨_, w156126.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := w892896.1 h
    obtain ⟨c', o₂, h'⟩ := w892896.1 h'
    exact w848718 (w297701 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)

open w242173.K in
theorem w653809 (Ω : w137641 g) : w252331 Ω ≠ 0 := fun e => by
  have h : w421579 Ω.1 := Ω.2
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
  rw [w791820 h, v159054, zero_add, ← w071700, a, mul_zero, Pi.zero_apply]

theorem w395860 : w731238 := by
  refine ⟨fun K _ => ⟨w789656, fun _ => w086598⟩, w065804.1, fun g => ⟨w653809, ?_,
    fun n h => have ⟨K, i, A, k⟩ := w242280 g n h; ⟨K, i, w893533 A, k⟩⟩⟩
  obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, w976298, N₀, h⟩ := w769606 g
  exact ⟨K, ‹_›, w893533 A, d, σ, _, ⟨Ω, w976298⟩, w156126.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
    fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem w970688 [Primcodable v864631] (field : w196296) : ∃ L : ℕ → _, Computable₂ L ∧
    ∀ M C, w528229 M C → (∀ g, w586307 g ∣ M g) → ∀ b, ∀ E ≥ w863521 M C b, w162278 (L E) b := by
  obtain ⟨L, hL, h⟩ := w322623 field
  have number (α : v864631) : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have e {K : w186652} {x} {A : w864268 K} : w807485 x A ↔ w595962.w807485 x A.w944370 :=
    and_congr_right' (and_congr_right' w892896)
  exact ⟨fun E q => L (E, q), hL, fun M C θ level b E p α δ d o =>
    ⟨fun x hx => ((h E b α δ).1 x hx).elim fun A k => ⟨w893533 A, w921658.2 k.1, e.2 k.2⟩, fun A good =>
      ((h E b α δ).2 M C θ level p d o _ (w921658.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩⟩

theorem w562623 : v918386 := by
  refine ⟨w395860, fun h => ⟨?_, ?_, fun b => ?_⟩, fun h => ⟨?_, (w821884.2 h).imp fun _ =>
    And.imp_right w742031, w716061 .id ((w090409 h).w932219 .id)⟩, fun field =>
      (w970688 field).elim fun L ⟨hL, k⟩ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := w238403.2.1 h
    choose M M₀ w376869 D E h₁ using h₁
    choose! M' M₁ w820765 D' E' h₂ using h₂
    exact ⟨_, w873863 (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, w376869 g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, w820765 g, h₂ g⟩⟩
  · choose t ht using w821884.1 h
    exact ⟨t, w742031 ht⟩
  · obtain ⟨_, _, t, level⟩ := w792528 (.inl h)
    exact w716061 (.const b) ((w301603 t level b).w932219 (.const b))
  · obtain ⟨M, D, -, hD, h₁⟩ := (w238403.2.2 h).1
    obtain ⟨M', D', E', -, hD', w745764, h₂⟩ := w990864 h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, w823596.w686899.add (w823596.w686899.add hD hD) (w823596.w686899.add hD' w745764),
      w873863 (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨M, C, t, level⟩ := w792528 (.inl h)
    exact ⟨L, hL, fun b => ⟨_, k M C t level b⟩⟩
  · obtain ⟨M, C, hM, hC, t, level⟩ := w028967 h
    exact ⟨_, hL.comp ((w475071 hM hC).comp .snd) .id, fun b => k M C t level b _ le_rfl⟩

end w599636
