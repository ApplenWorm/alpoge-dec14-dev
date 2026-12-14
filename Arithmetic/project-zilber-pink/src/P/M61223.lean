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
    (w107972 : ∀ y : w300491 p (v973332 dep) K,
      f (ev A (w088082 dep) (w300491.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, w036615 p (w002935 ht f) D n ∧ (∀ β : v973332 dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ z : v973332 dep → ℤ, val t (w664217 p K z) =
        f (∏ β, ∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  have hp := w400189 (p := p) K (A := A)
  obtain ⟨M, hM, w404670⟩ := v983619 (p := p) T
  obtain ⟨n, hn, hnil, e⟩ := w190906.w211147 hc K hT (D + M) fun I β h =>
    w404670 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left _ _)).trans h)
  refine ⟨n, _, ⟨fun β i => ?_, hnil, fun β x hx => hf ?_⟩, fun β => Nat.add_le_add_left (hM β) D,
    fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : _ ≤ (w002935 ht f).G (· = Pi.single β (p ^ i))) (hn β i)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.subset_span ⟨I, hI, hcoeff I⟩
  · rw [map_zero, ← Submodule.mem_bot K]
    refine (Submodule.span_le.2 ?_ : w189907 p K t _ ≤ ⊥) ((w416869 ht).1 hx)
    rintro _ ⟨I, hI, rfl⟩
    exact w469651 I β hI
  · rw [← w107972, show w300491.map (algebraMap K A) (w664217 p K z) = w664217 p A z from
      funext fun l => map_intCast (WittVector.map _) _, e]
    simp only [map_prod, w299789 hp]
    rfl
omit [CharP K p] in
theorem w650015 {ht : w710721 p K t} {S : v174850 dep → Prop} {x : A}
    (hx : x ∈ ((w002935 ht f).v663963 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, w406730 p K D t s := by
  refine (Submodule.span_le.2 ?_ : w189907 p K t _ ≤ _) ((w416869 ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, e⟩, rfl⟩
  exact (le_iSup₂ (f := fun s _ => w406730 p K D t s) s hs)
    (Submodule.subset_span ⟨I, congrFun e, rfl⟩)
theorem w172881 (hc : w653020 p c) {ht : w710721 p K t} {n : v973332 dep → ℕ → A}
    (h : w036615 p (w002935 ht f) D n) {M' : ℕ} {ν : ι → ℕ → A} (g : w620892 p c (w002935 ht f) D n M' ν) {M : ℕ}
    (hM : ∀ β : v973332 dep, D + β.1.2 + 1 ≤ M)
    (w107972 : ∀ z : v973332 dep → ℤ, val t (w664217 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (w888348 p dep c K) (f.comp (aeval fun β : v973332 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) := by
  refine ⟨fun β => ?_, fun a L hL hL' => ?_, fun z => ?_, fun β => ?_⟩
  · refine (w416869 ht).1 ((w002935 ht f).mono (fun w ⟨s, hs, e⟩ β' => by subst hs e; simp [shift])
      (h.w916649 β 0))
  · have e1 : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      simp only [← Finset.eq_univ_of_forall fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map, Function.comp_def, map_pow]
    rw [e1, AlgHom.comp_apply, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← map_sub]
    exact w650015 (g.lead h hc a)
  · refine ⟨f (∏ β, w061942 p c D n β (z β.1.1)), (w416869 ht).1 ((w002935 ht f).mono (fun w hw β => by
        simpa [Finset.sum_apply, Pi.single_apply] using hw β)
      ((w002935 ht f).v459462 (R := fun a w : v973332 dep → ℕ => w ≤ a) ⟨le_rfl, fun _ _ _ _ => add_le_add⟩
        Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2))) fun β _ =>
          (w002935 ht f).mono (fun w hw => Pi.le_def.2 fun β' => by
            rcases eq_or_ne β' β with rfl | hb <;> simp [hw.1, hw.2 _, *])
            (h.w901788 hc β (z β.1.1)))), ?_⟩
    rw [AlgHom.comp_apply, w888348, map_prod, w107972, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h.w107263 hc β (z β.1.1) (hM β), ← map_sub]
    convert (w416869 ht).1 (g.v779970 h hc z) using 5
    exact (w401133 c _ (aeval (R := K) fun β : v973332 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)).toRingHom
      _ _).trans (by simp [w664217])
  · obtain ⟨q, w190203, hq⟩ := h.v642840 hc β
    refine ⟨f (w061942 p c D n β ((p : ℤ) ^ β.1.2)), (w416869 ht).1 (h.w901788 hc β _), q, w190203, ?_⟩
    rw [w107972, ← map_mul, Finset.prod_eq_single β, Pi.single_eq_same, h.w107263 hc β _ (hM β),
      hq, ← Polynomial.aeval_algHom_apply, map_pow]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, Int.cast_zero]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
      rw [WittVector.zero_coeff, zero_mul, Finset.sum_eq_single 0, pow_zero, mul_one, hc.zero,
        Nat.cast_one]
      · exact fun j _ hj => by rw [zero_pow hj, mul_zero]
      · simp [pow_pos (Fact.out : p.Prime).pos]
    · exact fun h => absurd (Finset.mem_univ β) h
end w357961.w560388.w846893.w458571
