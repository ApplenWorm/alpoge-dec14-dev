import P.M80168
import P.M14019
import P.M16327
import P.M76701
import P.M84162
import P.M39229
import P.M46779

namespace w523715

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix w807688 w595962

variable {K : w186652} {A B : w864268 K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev w864268.w944370 (A : w864268 K) : w589644 K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev w893533 (A : w589644 K) : w864268 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem w032898 {w} : A.w966096 w ↔ w807688.w966096 A.w944370 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => w300491.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [w385141] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg w300491.v207258 (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [w963085] using hs⟩ n (.ofMul P) (by simpa [w385141] using hn) hP)⟩

theorem w564551 : A.w205631 b n ↔ w595962.w205631 b n A.w944370 := by
  have e : ∀ (w : w793557 K) (E : v200799 w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← w093269 E, w385141, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => w032898.1 (h w ((e w E).2 lt)),
    fun h w hw => w032898.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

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

theorem w375055 (h : w816734 β) : w161533 β := by
  obtain ⟨H, L, hH, hL, h⟩ := h
  refine ⟨H, L, hH, hL, fun n K _ A ⟨d, D⟩ good => ?_⟩
  obtain ⟨m, hm, d, hd, c, o, F, h₁, h₂, h₃, h₄⟩ := h n K A.w944370 (d.trans (min_le_left _ _)) good.1
    ⟨d.trans (min_le_right _ _), D⟩ (w564551.1 good).2
  exact ⟨m, hm, d, hd, o, F, h₂, h₃, w892896.2 ⟨c, h₁, h₄⟩⟩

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
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ ⟨d, D⟩ => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => w982893
    (r := fun A B : w864268 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.v931964 = g ∧ A.w205631 (β n) n) fun f hf =>
      (h n g g.is_le K (fun i => (f i).w944370) d D (fun i => (hf i).1) fun i => (w564551.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, w848718 k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem w516569 {H : ℕ → ℕ} {L : ℕ → _} (hH : Computable H)
    (h : ∀ n, w024036 (β n) n (w067386 (H n) (L n))) :
    w133993 β := ⟨H, hH, fun n K _ A σ Λ ⟨d, D⟩ good hΛ => by
  obtain ⟨U, t, u, hu, rfl⟩ := w156126.1 hΛ
  obtain ⟨Ω, N, w976298, N₀, h₁, h₂, ⟨L, _, i, y, κ, e, hL, hy⟩, -⟩ := h n K A.w944370 σ U t u (d.trans (min_le_left _ _))
    good.1 ⟨d.trans (min_le_right _ _), D⟩ (w564551.1 good).2 hu
  exact ⟨⟨Ω, w976298⟩, ⟨N, N₀, h₁, h₂⟩, L, ‹_›, i, y, κ, e, hL, (Real.log_le_self (mulHeight_pos y).le).trans hy⟩⟩

theorem w395860 : w731238 := by
  refine ⟨fun K _ A => ⟨fun w h => w032898.2 (w150752 K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩,
    fun g => ?_⟩
  · obtain ⟨S, hS⟩ := (w143598 K A.w944370).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (w032898.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := w939134 A.w944370 σ
    exact ⟨_, w156126.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := w892896.1 h
    obtain ⟨c', o₂, h'⟩ := w892896.1 h'
    exact w848718 (w297701 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, w976298, N₀, h⟩ := w769606 g
    exact ⟨K, ‹_›, w893533 A, d, σ, _, ⟨Ω, w976298⟩, w156126.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem w562623 : v918386 := by
  refine ⟨w395860, fun h => ⟨?_, fun b => ?_⟩, fun h => ⟨?_, w375055 (w327110.2.1 h),
    w716061 .id ((w090409 h).w932219 .id), ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := w238403.2.1 h
    choose M M₀ w376869 D E h₁ using h₁
    choose! M' M₁ w820765 D' E' h₂ using h₂
    exact ⟨_, w873863 (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, w376869 g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, w820765 g, h₂ g⟩⟩
  · obtain ⟨_, _, t, level⟩ := w792528 (.inl h)
    obtain ⟨H, L, hH, -, k⟩ := (w616985 (.inl h)).1 b
    exact ⟨w375055 (w327110.1 h b),
      w716061 (.const b) ((w301603 t level b).w932219 (.const b)), w516569 hH k⟩
  · obtain ⟨M, D, -, hD, h₁⟩ := (w238403.2.2 h).1
    obtain ⟨M', D', E', -, hD', w745764, h₂⟩ := w990864 h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, w823596.w686899.add (w823596.w686899.add hD hD) (w823596.w686899.add hD' w745764),
      w873863 (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨H, L, hH, -, k⟩ := (w947187 h).1
    exact w516569 hH fun n K _ A σ U t u _ d small => k n K A σ U t u small d

theorem w993157 [Primcodable w340002] (h : w595962.w162278 β) : w162278 β :=
  have e {K : w186652} {x} {A : w864268 K} : w807485 x A ↔ w595962.w807485 x A.w944370 :=
    and_congr_right' (and_congr_right' w892896)
  h.imp fun _ h => ⟨h.1, fun α n _ hn ⟨d, D⟩ => (h.2 α n hn d D).imp
    (fun k x hx => (k x hx).elim fun A k => ⟨w893533 A, w564551.2 k.1, e.2 k.2⟩)
    fun k _ good => (k _ (w564551.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem w446617 (h : w595962.w910376) : w910376 :=
  ⟨h.1, fun c => (h.2 c).imp (fun k G b => w993157 (k G b)) fun k G => w993157 (k G)⟩

end w523715
