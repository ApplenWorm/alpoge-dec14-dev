import P.M32806
import P.M50603
import P.M58644
set_option autoImplicit false
namespace w803620.w657534
open Set Submodule
variable {k F L K : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K] (j : K →ₐ[k] L)

theorem v467982 (U : Submodule F L) (H : ∀ c : F, c ∉ range (algebraMap k F) → ∃ (s : F →+* F) (α : L →+* L), s c ≠ c ∧ (∀ c a, α (c • j a) = s c • j a) ∧ ∀ u ∈ U, α u ∈ U)
    {u : L} (m : u ∈ U) (n : u ∈ span F (range j)) : u ∈ span F (j '' {a | j a ∈ U}) := by
  classical
  have key : ∀ (S : Finset K) (x : K → F), ∑ i ∈ S, x i • j i ∈ U → ∑ i ∈ S, x i • j i ∈ span F (j '' {a | j a ∈ U}) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      have w726233 : ∀ (y : K → F), ∀ i ∈ S, y i = 0 → ∑ i ∈ S, y i • j i ∈ U → ∑ i ∈ S, y i • j i ∈ span F (j '' {a | j a ∈ U}) := fun y i hi z => by
        rw [← Finset.sum_erase S (f := fun i => y i • j i) (a := i) (by rw [z, zero_smul])]
        exact ih _ (Finset.erase_ssubset hi) y
      have one : ∀ (x : K → F), ∀ i ∈ S, x i = 1 → ∑ i ∈ S, x i • j i ∈ U → ∑ i ∈ S, x i • j i ∈ span F (j '' {a | j a ∈ U}) := fun x i hi e h => by
        by_cases q : ∀ l, x l ∈ range (algebraMap k F) ∨ l ∉ S
        · choose! c hc using fun l (m : l ∈ S) => (q l).resolve_right fun n => n m
          have : ∑ i ∈ S, x i • j i = j (∑ i ∈ S, c i • i) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun l m => by rw [← hc l m, algebraMap_smul, map_smul]
          rw [this] at h ⊢
          exact subset_span ⟨_, h, rfl⟩
        · obtain ⟨l, q⟩ := not_forall.1 q
          obtain ⟨s, α, n, a, b⟩ := H _ fun r => q (.inl r)
          have y : ∑ i ∈ S, (s (x i) - x i) • j i ∈ U := by
            simp only [sub_smul, Finset.sum_sub_distrib, ← a, ← map_sum]
            exact U.sub_mem (b _ h) h
          have e2 : ∑ i ∈ S, (x i - x l / (s (x l) - x l) * (s (x i) - x i)) • j i =
              ∑ i ∈ S, x i • j i - (x l / (s (x l) - x l)) • ∑ i ∈ S, (s (x i) - x i) • j i := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, mul_smul]
          have z := w726233 (fun i => x i - x l / (s (x l) - x l) * (s (x i) - x i)) l (not_not.1 fun r => q (.inr r))
            (by rw [div_mul_cancel₀ _ (sub_ne_zero.2 n), sub_self]) (e2 ▸ U.sub_mem h (U.smul_mem _ y))
          rw [e2] at z
          exact (Submodule.sub_mem_iff_left _ (smul_mem _ _ (w726233 (fun i => s (x i) - x i) i hi (by rw [e, map_one, sub_self]) y))).1 z
      intro x h
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      by_cases z : x i = 0
      · exact w726233 x i hi z h
      have e : ∑ l ∈ S, ((x i)⁻¹ * x l) • j l = (x i)⁻¹ • ∑ l ∈ S, x l • j l := by simp only [Finset.smul_sum, mul_smul]
      exact (smul_mem_iff _ (inv_ne_zero z)).1 (e ▸ one (fun l => (x i)⁻¹ * x l) i hi (inv_mul_cancel₀ z) (e ▸ U.smul_mem _ h))
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 n
  exact key _ _ m

omit [Algebra k F] [IsScalarTower k F L] in
theorem v179057 (T : Submonoid K) {x : L} (h : x ∈ Algebra.adjoin F (j '' T)) : x ∈ span F (j '' T) := by
  have := (Algebra.adjoin_eq_span F (j '' T)).le h
  rwa [show Submonoid.closure (j '' T) = T.map j from Submonoid.closure_eq (T.map j)] at this
section
variable {j} (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ))
include li
theorem w821279 {N N' : Submodule k K} (h : Disjoint N N') : Disjoint (span F (j '' N)) (span F (j '' N')) := by
  have b : ∀ N : Submodule k K, ∃ s : Set K, LinearIndependent k (Subtype.val : s → K) ∧ span k (range (Subtype.val : s → K)) = N ∧
      span F (j '' N) ≤ span F (range (j ∘ (Subtype.val : s → K))) := fun N => by
    obtain ⟨s, -, e, l⟩ := exists_linearIndependent k (N : Set K)
    rw [span_eq] at e
    refine ⟨s, l, by rw [Subtype.range_val, e], span_le.2 ?_⟩
    rintro _ ⟨a, m, rfl⟩
    rw [range_comp, Subtype.range_val]
    exact span_le_restrictScalars k F _ ((span_image j.toLinearMap).ge ⟨a, e.ge m, rfl⟩)
  obtain ⟨s, l, e, q⟩ := b N
  obtain ⟨s', l', e', q'⟩ := b N'
  exact (linearIndependent_sum.1 (li _ _ (l.sum_type l' (by rwa [e, e'])))).2.2.mono q q'
theorem v037707 {N : Submodule k K} {a : K} (h : j a ∈ span F (j '' N)) : a ∈ N := by
  by_contra n
  have := disjoint_def.1 (w821279 li (disjoint_span_singleton_of_notMem n)) _ h (subset_span ⟨a, mem_span_singleton_self a, rfl⟩)
  exact n (((map_eq_zero j).1 this).symm ▸ N.zero_mem)
theorem w789748 (w848696 : ValuationSubring K) (o : ∀ c, algebraMap k K c ∈ w848696) {π : K} (p : w848696.valuation π < 1) (B : Subalgebra k K) (b : ∀ a ∈ B, a ≠ 0 → w848696.valuation a = 1) :
    ∃ O : ValuationSubring L, (∀ a ∈ w848696, j a ∈ O) ∧ O.valuation (j π) < 1 ∧ ∀ q ∈ Algebra.adjoin F (j '' B), q ≠ 0 → O.valuation q = 1 := by
  have le : Algebra.adjoin F (j '' B) ≤ Algebra.adjoin F (j '' w848696) := Algebra.adjoin_mono (image_mono fun a m => by
    by_cases z : a = 0
    exacts [z ▸ w848696.zero_mem, (w848696.valuation_le_one_iff a).1 (b a m z).le])
  let A : Subring L :=
    { carrier := {x | ∃ q ∈ Algebra.adjoin F (j '' B), q ≠ 0 ∧ q * x ∈ Algebra.adjoin F (j '' w848696)}
      mul_mem' := fun ⟨q, m, n, h⟩ ⟨q', m', n', h'⟩ => ⟨_, mul_mem m m', mul_ne_zero n n', mul_mul_mul_comm q _ q' _ ▸ mul_mem h h'⟩
      one_mem' := ⟨1, one_mem _, one_ne_zero, mul_mem (one_mem _) (one_mem _)⟩
      add_mem' := fun ⟨q, m, n, h⟩ ⟨q', m', n', h'⟩ => ⟨_, mul_mem m m', mul_ne_zero n n', by
        convert add_mem (mul_mem (le m') h) (mul_mem (le m) h') using 1
        ring⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, mul_mem (one_mem _) (zero_mem _)⟩
      neg_mem' := fun ⟨q, m, n, h⟩ => ⟨q, m, n, (mul_neg q _).symm ▸ neg_mem h⟩ }
  have r : ∀ x ∈ Algebra.adjoin F (j '' w848696), x ∈ A := fun x h => ⟨1, one_mem _, one_ne_zero, mul_mem (one_mem _) h⟩
  have r' : ∀ a ∈ w848696, j a ∈ A := fun a m => r _ (Algebra.subset_adjoin ⟨a, m, rfl⟩)
  let M : Submodule k K :=
    { carrier := {a | w848696.valuation a < 1}
      add_mem' := w848696.valuation.map_add_lt
      zero_mem' := by simp
      smul_mem' := fun c a h => by
        show w848696.valuation (c • a) < 1
        rw [Algebra.smul_def, map_mul, mul_comm]
        exact mul_lt_one_of_lt_of_le h ((w848696.valuation_le_one_iff _).2 (o c)) }
  obtain ⟨O, l, n⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {(⟨_, r' π ((w848696.valuation_le_one_iff π).1 p.le)⟩ : A)}) fun t => by
    obtain ⟨⟨x, q, m, n, h⟩, e⟩ := isUnit_iff_exists_inv.1 (Ideal.span_singleton_eq_top.1 t)
    have e : j π * x = 1 := congrArg Subtype.val e
    refine n (disjoint_def.1 (w821279 li (N := M) (N' := B.toSubmodule) (disjoint_def.2 fun a v w => by_contra fun z => (show w848696.valuation a < 1 from v).ne (b a w z))) q ?_ (v179057 j B.toSubmonoid m))
    rw [← mul_one q, ← e, mul_left_comm]
    refine (span_le (p := (span F (j '' M)).comap (LinearMap.mulLeft F (j π)))).2 ?_ (v179057 j w848696.toSubring.toSubmonoid h)
    rintro _ ⟨a, v, rfl⟩
    refine subset_span ⟨π * a, ?_, map_mul j π a⟩
    show w848696.valuation (π * a) < 1
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le p ((w848696.valuation_le_one_iff a).2 v)
  refine ⟨O, fun a m => l (r' a m), O.mem_nonunits_iff.1 (n ⟨_, Ideal.mem_span_singleton_self _, rfl⟩), fun q m z => ?_⟩
  have a := (O.valuation_le_one_iff _).2 (l (⟨q, m, z, (mul_inv_cancel₀ z).symm ▸ one_mem _⟩ : q⁻¹ ∈ A))
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 z))] at a
  exact le_antisymm ((O.valuation_le_one_iff _).2 (l (r q (le m)))) a
end

theorem ext1 {E ι : Type} [Field E] [Algebra E F] [IsAlgClosed F] {v : ι → F} (h : IsTranscendenceBasis E v) (φ : MvPolynomial ι E ≃+* MvPolynomial ι E) :
    ∃ τ : F ≃+* F, ∀ P, τ (MvPolynomial.aeval v P) = MvPolynomial.aeval v (φ P) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  refine ⟨IsAlgClosure.equivOfEquiv F F (h.1.aevalEquiv.toRingEquiv.symm.trans (φ.trans h.1.aevalEquiv.toRingEquiv)), fun P => ?_⟩
  rw [← h.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← h.1.algebraMap_aevalEquiv]
  simp
theorem v905798 [CharZero k] [IsAlgClosed F] (c : F) (n : c ∉ range (algebraMap k F)) : ∃ s : F ≃ₐ[k] F, s c ≠ c := by
  by_cases al : IsAlgebraic k c
  · obtain ⟨f, hf⟩ := not_forall.1 fun q => n ((IntermediateField.mem_bot.1
      ((InfiniteGalois.mem_bot_iff_fixed (k := k) (⟨c, mem_algebraicClosure_iff.2 al⟩ : algebraicClosure k F)).2 q)).imp fun _ e => congrArg Subtype.val e)
    obtain ⟨ι, v, h⟩ := exists_isTranscendenceBasis' (algebraicClosure k F) F
    obtain ⟨τ, e⟩ := ext1 h (MvPolynomial.mapEquiv ι f.toRingEquiv)
    have e : ∀ a : algebraicClosure k F, τ a = f a := fun a => by simpa using e (MvPolynomial.C a)
    exact ⟨AlgEquiv.ofRingEquiv (f := τ) fun a => (e (algebraMap k _ a)).trans (congrArg Subtype.val (f.commutes a)), fun q => hf (Subtype.ext ((e _).symm.trans q))⟩
  · obtain ⟨t, l, h⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {c}) (algebraicIndependent_unique_type_iff.2 al)
    have i : (MvPolynomial.aeval fun b : t => (-MvPolynomial.X b : MvPolynomial t k)).comp (MvPolynomial.aeval fun b : t => -MvPolynomial.X b) = AlgHom.id k _ := by
      ext1
      simp
    obtain ⟨τ, e⟩ := ext1 h (AlgEquiv.ofAlgHom _ _ i i).toRingEquiv
    have := charZero_of_injective_algebraMap (algebraMap k F).injective
    refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun a => by simpa using e (MvPolynomial.C a), fun q => al ?_⟩
    have e : τ c = -c := by simpa using e (MvPolynomial.X ⟨c, l rfl⟩)
    rw [CharZero.neg_eq_self_iff.1 (e.symm.trans q)]
    exact isAlgebraic_zero

theorem w433116 (φ : K →+* L) (O : ValuationSubring L) [IsDiscreteValuationRing O] : (∀ a, φ a ∈ O) ∨ IsDiscreteValuationRing (O.comap φ) := by
  refine or_iff_not_imp_left.2 fun n => ?_
  let f : O.comap φ →+* O := φ.restrict _ _ fun _ h => h
  have u : ∀ a, IsUnit (f a) → IsUnit a := fun a h => by
    obtain ⟨b, e⟩ := isUnit_iff_exists_inv.1 h
    have e : φ a * b = 1 := congrArg Subtype.val e
    refine isUnit_iff_exists_inv.2 ⟨⟨a⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ ((map_ne_zero φ).1 (left_ne_zero_of_mul_eq_one e)))⟩
    show φ _ ∈ O
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]
    exact b.2
  have w : WfDvdMonoid (O.comap φ) := Subrelation.wf (r := InvImage DvdNotUnit f) (fun ⟨z, x, p, e⟩ => ⟨fun q => z (Subtype.ext ((map_eq_zero φ).1 (congrArg Subtype.val q))),
    f x, fun q => p (u x q), e ▸ map_mul f _ _⟩) (InvImage.wf f wellFounded_dvdNotUnit)
  have : IsPrincipalIdealRing (O.comap φ) := ((IsBezout.TFAE (R := O.comap φ)).out 4 2).1 w
  refine { not_a_field' := fun q => n fun a => ((O.comap φ).mem_or_inv_mem a).elim id fun m => ?_ }
  by_cases z : a = 0
  · rw [z, map_zero]
    exact O.zero_mem
  obtain ⟨b, e⟩ := (IsLocalRing.isField_iff_maximalIdeal_eq.2 q).mul_inv_cancel (a := ⟨_, m⟩) fun r => inv_ne_zero z (congrArg Subtype.val r)
  have e : a⁻¹ * b = 1 := congrArg Subtype.val e
  rw [(inv_mul_eq_one₀ z).1 e]
  exact b.2

open IntermediateField w740347.w196953.J
def w825489 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K), IsTranscendenceBasis k z → (v810589 F j → IsTranscendenceBasis F (j ∘ z)) ∧
  ∀ (D : σ → Derivation k K K) (D' : σ → Derivation F L L), w387038 z D → w387038 (j ∘ z) D' → ∀ a x, D' a (j x) = j (D a x)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} {m : ℕ}
section
omit [Algebra k F] [Algebra k L] [IsScalarTower k F L]
theorem w874362 (φ : K →+* L) (cm : ∀ a x, D' a (φ x) = φ (D a x)) (u : σ → K) : w707046 D' (φ ∘ u) = φ (w707046 D u) :=
  (congrArg _ (Matrix.ext fun _ _ => cm _ _)).trans (RingHom.map_det _ _).symm
theorem up (φ : K →+* L) (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (f : w387038 z D) (cm : ∀ a x, D' a (φ x) = φ (D a x)) {g : K} (h : g ∈ w392597 D m) :
    φ g ∈ w392597 D' m := w106561.2 fun O w726233 => by
  have := w726233.1
  rcases w433116 φ O with t | t
  · refine ⟨φ ∘ z, fun _ => t _, ?_⟩
    rw [w874362 φ cm, show w707046 D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, one_mul]
    exact (O.valuation_le_one_iff _).2 (t g)
  · obtain ⟨u, p, q⟩ := w106561.1 h (O.comap φ) ⟨t, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ w726233.2 c'⟩
    rw [one_mul, ← map_pow] at q
    obtain ⟨a, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 q
    refine ⟨φ ∘ u, p, ?_⟩
    rw [w874362 φ cm, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left ((O.valuation_le_one_iff _).2 a.2) _
end
variable [CharZero k]
theorem v704198 (fin : w803620.w383877) (f : w387038 z D) : (w392597 D m).FG := by
  obtain ⟨δ, d, c, n, μ, h⟩ := fin k K f.fg σ z D f Empty Empty.elim
  refine ((((fg_span ((finite_range z).insert 1)).pow (c * (m + 0 + 1))).mul (w346913 μ)).map (LinearMap.mulLeft k (δ ^ (m + 0 + 1))⁻¹)).of_le fun g q =>
    ⟨_, h m 0 g (by simpa only [pow_zero] using w106561.1 q), inv_mul_cancel_left₀ (pow_ne_zero _ d) g⟩
variable {j}
omit [Fintype σ] [DecidableEq σ] [CharZero k] in
theorem lift (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) {w848696 : ValuationSubring K} (w628036 : w955610.Over k w848696) {u : σ → K} {i : σ}
    (w269440 : w220459 k w848696 u i) (un : w369767 w848696 (u i)) (tb : IsTranscendenceBasis F (j ∘ u)) : ∃ O : ValuationSubring L, (∀ a ∈ w848696, j a ∈ O) ∧ w220459 F O (j ∘ u) i ∧ ∀ b, j b ∈ O → b ∈ w848696 := by
  obtain ⟨O, w802905, w538570, w179563⟩ := w789748 li w848696 w628036 w269440.2.1 ((MvPolynomial.supported k {i}ᶜ).map (MvPolynomial.aeval u)) (by
    rintro _ ⟨P, p, rfl⟩ n
    exact w269440.2.2 P (fun e => n (by simp [e])) fun q => MvPolynomial.mem_supported.1 p q rfl)
  have w444354 : w220459 F O (j ∘ u) i := ⟨tb, w538570, fun P p q => w179563 _ (by
    have : P ∈ MvPolynomial.supported F {i}ᶜ := MvPolynomial.mem_supported.2 fun l r e => q (by rw [← show l = i from e]; exact r)
    rw [MvPolynomial.supported_eq_adjoin_X] at this
    refine (Subalgebra.mem_comap _ _ _).1 (Algebra.adjoin_le ?_ this)
    rintro _ ⟨l, r, rfl⟩
    exact Algebra.subset_adjoin ⟨u l, ⟨_, MvPolynomial.X_mem_supported.2 r, MvPolynomial.aeval_X _ _⟩, (MvPolynomial.aeval_X (j ∘ u) l).symm⟩)
    ((map_ne_zero_iff _ tb.1).2 p)⟩
  have o : ∀ b, j b ∈ O → b ∈ w848696 := fun b p => by_contra fun n => by
    obtain ⟨c, e⟩ := (w848696.valuation_le_iff _ _).1 (un.2.2 _ (w848696.mem_nonunits_iff.1 (w848696.inv_mem_nonunits_iff.2 (.inr n))))
    have := mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le w538570 ((O.valuation_le_one_iff _).2 (w802905 _ c.2))) ((O.valuation_le_one_iff _).2 p)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm (u i), e, inv_mul_cancel₀ fun q => n (by rw [q]; exact w848696.zero_mem), map_one, map_one] at this
    exact this.false
  exact ⟨O, w802905, w444354, o⟩
omit [Fintype σ] [DecidableEq σ] [CharZero k] in
theorem v508129 {w848696 : ValuationSubring K} {O : ValuationSubring L} (w802905 : ∀ a ∈ w848696, j a ∈ O) (fr : adjoin F (range j) = ⊤) (E : IntermediateField k K) (E' : IntermediateField F L)
    (mm : ∀ x ∈ E, j x ∈ E') {θ : K} {χ : Polynomial E} (top : adjoin E {θ} = ⊤) (w368920 : w862183 w848696 θ χ) : (∀ x, x ∈ adjoin E' {j θ}) ∧ ∃ χ' : Polynomial E', w862183 O (j θ) χ' := by
  obtain ⟨ι, hι⟩ : ∃ ι : E →+* E', (algebraMap E' L).comp ι = (j : K →+* L).comp (algebraMap E K) :=
    ⟨((j : K →+* L).comp (algebraMap E K)).codRestrict _ fun y => mm _ y.2, rfl⟩
  have ev : ∀ p, Polynomial.aeval (j θ) (Polynomial.map ι p) = j (Polynomial.aeval θ p) := fun p => (Polynomial.map_aeval_eq_aeval_map hι p θ).symm
  have w332052 : ∀ b, w848696.valuation b = 1 → O.valuation (j b) = 1 := fun b e => le_antisymm ((O.valuation_le_one_iff _).2 (w802905 _ ((w848696.valuation_le_one_iff _).1 e.le))) (by
    have := (O.valuation_le_one_iff _).2 (w802905 b⁻¹ ((w848696.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])))
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero j).2 fun q => by simp [q] at e)))] at this)
  have le : adjoin F (range j) ≤ (adjoin E' {j θ}).restrictScalars F := adjoin_le_iff.2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff E b).1 (top.ge IntermediateField.mem_top)
    exact (IntermediateField.mem_restrictScalars F).2 ((mem_adjoin_simple_iff E' _).2 ⟨p.map ι, q.map ι, by rw [ev, ev, map_div₀]⟩))
  refine ⟨fun x => (IntermediateField.mem_restrictScalars F).1 (le (fr.ge IntermediateField.mem_top)), χ.map ι, w368920.1.map ι, by rw [ev, w368920.2.1, map_zero], fun n => ?_,
    by rw [Polynomial.derivative_map, ev, w332052 _ w368920.2.2.2]⟩
  rw [Polynomial.coeff_map, show algebraMap E' L (ι (χ.coeff n)) = j (algebraMap E K (χ.coeff n)) from RingHom.congr_fun hι _]
  exact w802905 _ (w368920.2.2.1 n)
theorem w374330 (eta : w803620.w584885) {O : ValuationSubring K} {i : σ} (w269440 : w220459 k O z i) (f : w387038 z D) {θ : K} {χ : Polynomial (adjoin k (range z))} (all : ∀ x, x ∈ adjoin (adjoin k (range z)) {θ})
    (w368920 : w862183 O θ χ) {y : σ → K} (w258636 : ∀ b, y b ∈ O) : O.valuation (w707046 D y) ≤ 1 := by
  have w879939 := w684624 k (adjoin k (range z))
  refine w597286 y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_
  obtain ⟨δ, r⟩ := w142994.w744206 (D (τ b))
  have q : ∀ a ∈ range (algebraMap k K) ∪ range z, δ a ∈ O := fun a m => by
    rw [r]
    exact w142994.v959090 f.dual O _ a m
  rw [← r]
  refine eta (adjoin k (range z)) K O θ χ δ w368920 ?_ _ (all _) (w258636 b)
  rintro _ ⟨c, rfl⟩ p
  exact w719281.v959090 w269440.2.1 w269440.2.2 (f.tb.1.ne_zero i) δ (fun c => q _ (.inl ⟨c, rfl⟩)) (fun l => q _ (.inr ⟨l, rfl⟩)) _ c.2 p
variable (w130284 : w825489) (fin : w803620.w383877) (w401430 : w803620.w357598) (ge : v775441 k K) (fr : v810589 F j) (f : w387038 z D) (f' : w387038 (j ∘ z) D')
include w130284 fin w401430 ge fr f f'
theorem v105279 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w824676 : w803620.w999701) (eta : w803620.w584885) (w420516 : w803620.w494866) {a : K} (h : j a ∈ w392597 D' m) : a ∈ w392597 D m := w106561.2 fun w848696 w726233 => by
  have cF := w684624 k F
  obtain ⟨ge', li, -⟩ := w401430.1 k F L K j f.fg ge fr
  rcases w824676 k K f.fg σ z D f w848696 w726233 with t | ⟨u, i, w269440, un⟩
  · rcases m.eq_zero_or_pos with rfl | m0
    · have o : (1 : L) ∈ w392597 D' 0 := w106561.2 fun O _ => w622566.2 (map_one _).le
      obtain ⟨c, e⟩ := IntermediateField.mem_bot.1 (ge' _ (isIntegral_of_smul_mem_submodule _ (fun e => one_ne_zero ((Submodule.eq_bot_iff _).1 e 1 o)) (v704198 fin f') (j a)
        fun n p => w106561.2 fun O r => ((w106561.1 h O r).mul (w106561.1 p O r)).mono (mul_one _).le).isAlgebraic)
      obtain ⟨b, rfl⟩ := Submodule.mem_one.1 (v037707 li (N := 1) (a := a) (by
        rw [← e, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (subset_span ⟨1, Submodule.one_le.1 le_rfl, map_one j⟩)))
      exact w622566.2 ((w848696.valuation_le_one_iff _).2 (w726233.2 b))
    · obtain ⟨b, hb⟩ := w848696.valuation_surjective (max 1 (w848696.valuation a * 1))
      obtain ⟨u, u1, w780697⟩ := t b
      exact ⟨u, u1, (w142994.v122109 m0 le_rfl (hb.ge.trans w780697)).trans_eq (by rw [inv_one])⟩
  have tb := (w130284 k F L K j σ u w269440.1).1 fr
  obtain ⟨O, w802905, w444354, o⟩ := lift li w726233.2 w269440 un tb
  obtain ⟨y, w258636, hy⟩ := w106561.1 h O (w102785 F L f'.fg σ O _ i w444354).1
  obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := w676138 F L f'.fg σ _ tb
  obtain ⟨θ, χ, top, w368920⟩ := (w420516 k K f.fg σ w848696 u i w269440).2 un
  have mm : ∀ x ∈ adjoin k (range u), j x ∈ adjoin F (range (j ∘ u)) := fun x q =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ u))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) q
  obtain ⟨all, χ', et'⟩ := v508129 w802905 fr.1 _ _ mm top w368920
  have l1 := w374330 eta w444354 f₂ all et' w258636
  have e : w707046 D' (j ∘ u) = j (w707046 D u) := w874362 (j : K →+* L) ((w130284 k F L K j σ z f.tb).2 D D' f f') u
  have n := pow_ne_zero m ((w676138 k K f.fg σ u w269440.1).2 z D f).1
  rw [(ch _ D' f').2 D₂ f₂ y, e, map_mul, one_mul] at hy
  refine ⟨u, (w102785 k K f.fg σ w848696 u i w269440).2.1, ?_⟩
  rw [one_mul, ← map_pow]
  refine (w848696.valuation_le_iff _ _).2 ⟨⟨a / w707046 D u ^ m, o _ ((O.valuation_le_one_iff _).1 ?_)⟩, div_mul_cancel₀ _ n⟩
  rw [map_div₀, map_div₀, map_pow, map_pow]
  exact div_le_one_of_le₀ (hy.trans (pow_le_pow_left' (mul_le_of_le_one_right' l1) m)) zero_le
theorem v417229 [IsAlgClosed F] {g : L} (h : g ∈ w392597 D' m) : g ∈ span F (j '' {a | j a ∈ w392597 D' m}) := by
  have cF := w684624 k F
  obtain ⟨-, -, ex⟩ := w401430.1 k F L K j f.fg ge fr
  have cm := (w130284 k F L K j σ z f.tb).2 D D' f f'
  choose α a1 a2 using fun s : F ≃ₐ[k] F => ex F L j s fr
  have ind : ∀ p : L → Prop, (∀ a, p (j a)) → (∀ c, p (algebraMap F L c)) → (∀ x y, p x → p y → p (x + y) ∧ p (x * y) ∧ p x⁻¹) → ∀ x, p x := fun p a b c x =>
    adjoin_induction F (s := range j) (p := fun x _ => p x) (fun _ ⟨y, e⟩ => e ▸ a y) b (fun x y _ _ q r => (c x y q r).1) (fun x _ q => (c x x q q).2.2) (fun x y _ _ q r => (c x y q r).2.1)
      (fr.1.ge (IntermediateField.mem_top (x := x)))
  have st : ∀ s, ∀ w ∈ w392597 D' m, α s w ∈ w392597 D' m := fun s w => up (α s : L →+* L) (fun c => ⟨_, a2 s c⟩) f' fun b =>
    ind (fun x => D' b (α s x) = α s (D' b x)) (fun a => by rw [cm, a1, a1, cm]) (fun c => by simp [a2]) fun x y p q => by
      simp [p, q, Derivation.leibniz_inv]
  have w136914 : ∀ s x, α s (α s.symm x) = x := fun s => ind _ (fun a => by rw [a1, a1]) (fun c => by simp [a2]) fun x y p q => by simp [p, q]
  have w975141 : ∀ s, ∀ x ∈ Algebra.adjoin F (range j), α s x ∈ Algebra.adjoin F (range j) := fun s x q => by
    induction q using Algebra.adjoin_induction with
    | mem _ q => exact q.elim fun a e => Algebra.subset_adjoin ⟨a, by rw [← e, a1]⟩
    | algebraMap c => rw [a2]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have w398810 : ∀ U : Submodule F L, (∀ s, ∀ u ∈ U, α s u ∈ U) → ∀ u ∈ U, u ∈ Algebra.adjoin F (range j) → u ∈ span F (j '' {a | j a ∈ U}) := fun U H u p q =>
    v467982 j U (fun c n => (v905798 c n).elim fun s e => ⟨s, α s, e, fun c a => by
      show α s (c • j a) = s c • j a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, a1, a2]
      rfl, H s⟩) p (by
      rw [← image_univ] at q ⊢
      exact v179057 j ⊤ q)
  have den : ∀ S : Finset L, ∃ r ∈ Algebra.adjoin F (range j), r ≠ 0 ∧ ∀ x ∈ S, r * x ∈ Algebra.adjoin F (range j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert x S _ ih =>
      obtain ⟨r, p, n, q⟩ := ih
      obtain ⟨a, pa, b, pb, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (IntermediateField.mem_top (x := x)))
      by_cases z : b = 0
      · exact ⟨r, p, n, (Finset.forall_mem_insert _ _ _).2 ⟨by simp [z], q⟩⟩
      · exact ⟨r * b, mul_mem p pb, mul_ne_zero n z, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [mul_assoc, mul_div_cancel₀ _ z]; exact mul_mem p pa,
          fun y w => mul_right_comm r y b ▸ mul_mem (q y w) pb⟩⟩
  obtain ⟨S, e⟩ := v704198 (m := m) fin f'
  obtain ⟨r, p, n, q⟩ := den S
  have := w398810 ((Algebra.adjoin F (range j)).toSubmodule / w392597 D' m) (fun s u t => mem_div_iff_forall_mul_mem.2 fun w v => by
    rw [← w136914 s w, ← map_mul]
    exact w975141 s _ (mem_div_iff_forall_mul_mem.1 t _ (st _ w v))) r (mem_div_iff_forall_mul_mem.2 fun w v =>
      (span_le (p := (Algebra.adjoin F (range j)).toSubmodule.comap (LinearMap.mulLeft F r))).2 q (e.ge v)) p
  obtain ⟨x, hx⟩ := not_forall.1 fun t => n ((span_eq_bot.2 t).le this)
  obtain ⟨⟨a, t, rfl⟩, z⟩ := Classical.not_imp.1 hx
  refine w398810 _ st g h ?_
  rw [← inv_mul_cancel_left₀ z g, ← map_inv₀]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem_div_iff_forall_mul_mem.1 t g h)
theorem v044035 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w824676 : w803620.w999701) (eta : w803620.w584885) (w420516 : w803620.w494866) : w392597 D' m = span F (j '' w392597 D m) := by
  refine le_antisymm (fun g h => ?_) (span_le.2 ?_)
  swap
  · rintro _ ⟨g, h, rfl⟩
    exact up (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)⟩) f ((w130284 k F L K j σ z f.tb).2 D D' f f') h
  have cF := w684624 k F
  have w823501 := w684624 F (AlgebraicClosure F)
  obtain ⟨L', _, _, _, _, j', fr'⟩ := w401430.2 F L f'.fg (AlgebraicClosure F)
  let _ : Algebra k L' := ((algebraMap F L').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure F) L' := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' (algebraMap k F c)
  have gen : ∀ T : Set L, adjoin F T = ⊤ → adjoin (AlgebraicClosure F) (j' '' T) = ⊤ := fun T e => top_le_iff.1 (fr'.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin (AlgebraicClosure F) (j' '' T)).restrictScalars F).comap j')).2 fun y q => subset_adjoin _ _ ⟨y, q, rfl⟩)) trivial)))
  have w602983 : v810589 (AlgebraicClosure F) ((j'.restrictScalars k).comp j) := ⟨(congrArg _ (range_comp j' j)).trans (gen _ fr.1), fr'.2.trans fr.2⟩
  obtain ⟨T, hT⟩ := f'.fg
  obtain ⟨D'', f'', -⟩ := (w676138 _ L' ((congrArg IntermediateField.FG (gen _ hT)).mp (fg_adjoin_of_finite (T.finite_toSet.image j'))) σ _ ((w130284 F _ L' L j' σ _ f'.tb).1 fr')).1
  have u := up (j' : L →+* L') (fun c => ⟨_, (j'.commutes c).trans (IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' c)⟩) f' ((w130284 F _ L' L j' σ _ f'.tb).2 D' D'' f' f'') h
  refine v037707 (w401430.1 F _ L' L j' f'.fg (w401430.1 k F L K j f.fg ge fr).1 fr').2.1 (span_mono ?_ (v417229 w130284 fin w401430 ge w602983 f f'' u))
  rintro _ ⟨a, q, rfl⟩
  exact ⟨j a, subset_span ⟨a, v105279 w130284 fin w401430 ge w602983 f f'' w676138 w102785 w824676 eta w420516 q, rfl⟩, rfl⟩
end w803620.w657534
