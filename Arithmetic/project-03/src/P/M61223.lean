module
public import P.M89247

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w458571
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def w002935 {t : v174850 dep →₀ E} (ht : w710721 p K t) (f : A →ₐ[K] E) : w889322 K A (ι → ℕ) where
  G S := (w189907 p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [w279171], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.v681293 h hx hy

theorem w416869 {t : v174850 dep →₀ E} (ht : w710721 p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (w002935 ht f).G S ↔ f x ∈ w189907 p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : v174850 (w088082 dep) →₀ E} {f : A →ₐ[K] E}

theorem w503276 (hc : w653020 p c) (ht : w710721 p K t)
    (w469651 : ∀ I (β : v973332 dep), p ^ (D + β.1.2 + 1) ≤ w731930 p I β → t I = 0) (hf : Function.Injective f)
    {T : v129527 A (w088082 dep)} (hT : w190906 p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (w107972 : ∀ y : w300491 p (v973332 dep) K, f (ev A (w088082 dep) (w300491.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, w036615 p (w002935 ht f) D n ∧ (∀ β : v973332 dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : v973332 dep → ℤ, val t (w664217 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : v973332 dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.w211147 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, w469651 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : w322549 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (w416869 ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : w189907 p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact w469651 I β hI
    rw [map_zero]
    exact hb ((w416869 ht).1 hx)
  · rw [← w107972, w300491.w117707, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => w299789 (w400189 K) z β i _

omit [CharP K p] in
theorem w650015 {ht : w710721 p K t} {S : v174850 dep → Prop} {x : A}
    (hx : x ∈ ((w002935 ht f).v663963 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, w406730 p K D t s := by
  refine (Submodule.span_le.2 ?_ : w189907 p K t _ ≤ _) ((w416869 ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => w406730 p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem w172881 (hc : w653020 p c) {ht : w710721 p K t} {n : v973332 dep → ℕ → A} (h : w036615 p (w002935 ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : w620892 p c (w002935 ht f) D n M' ν) {M : ℕ} (hM : ∀ β : v973332 dep, D + β.1.2 + 1 ≤ M)
    (w107972 : ∀ z : v973332 dep → ℤ, val t (w664217 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (w888348 p dep c K) (f.comp (aeval fun β : v973332 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  w870149 β := by
    refine (w416869 ht).1 ((w002935 ht f).mono ?_ (h.w916649 β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact w650015 (g.lead h hc a)
  point z := by
    have hR : w038336 fun u w : v973332 dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, w061942 p c D n β (z β.1.1)), (w416869 ht).1 ?_, ?_⟩
    · have := (w002935 ht f).v459462 hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => w061942 p c D n β (z β.1.1)) fun β _ => (w002935 ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.w901788 hc β _)
      rwa [Finset.univ_sum_single fun β : v973332 dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : v973332 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (w888348 p dep c K z) =
          ∏ β : v973332 dep, w360443 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [w888348, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, w401133, w664217, map_intCast, RingHom.coe_coe, aeval_X]
      rw [w107972, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.w107263 hc β (z β.1.1) (hM β)]
      exact (w416869 ht).1 (g.v779970 h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.v642840 hc β
    refine ⟨f (w061942 p c D n β ((p : ℤ) ^ β.1.2)), (w416869 ht).1 (h.w901788 hc β _), q, hq, ?_⟩
    rw [w107972, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.w107263 hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => w568065 hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end w357961.w560388.w846893.w458571
