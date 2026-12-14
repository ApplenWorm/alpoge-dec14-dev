import P.M71681

noncomputable section

namespace w439130.w611278.w732448

open Function

namespace w954034

variable {k : Type} [Field k]

lemma w431396 {s : Set (v251379 k)} {g : v251379 k ≃ₐ[k] v251379 k} (hg : g ∈ w386139 s) :
    g (v910903 k) = v910903 k ∧ (∀ x ∈ s, g x = x) ∧ ∀ x, IsAlgebraic k x → g x = x := by
  simp only [w386139, mem_fixingSubgroup_iff, AlgEquiv.smul_def] at hg
  exact ⟨hg _ (Or.inl (Set.mem_insert _ _)), fun x hx => hg x (Or.inl (Set.mem_insert_of_mem _ hx)),
    fun x hx => hg x (Or.inr hx)⟩

lemma w786490 {u : v251379 k} {g : v251379 k ≃ₐ[k] v251379 k} (hu : g u = u)
    (a : Algebra.adjoin k {u}) : g a = a := by
  have h : Algebra.adjoin k {u} ≤
      AlgHom.equalizer (g : v251379 k →ₐ[k] v251379 k) (AlgHom.id k _) :=
    Algebra.adjoin_le (by simpa using hu)
  exact h a.2

lemma v797687 {u : v251379 k} {g : v251379 k ≃ₐ[k] v251379 k} (hu : g u = u) {x : v251379 k}
    (hx : x ∈ v942309 u) : g x ∈ v942309 u := by
  let g' : v251379 k →ₐ[Algebra.adjoin k {u}] v251379 k :=
    { (g : v251379 k →+* v251379 k) with commutes' := fun a => w786490 hu a }
  exact (show IsIntegral _ x from hx).map g'

lemma w560633 {u : v251379 k} (hu : u = v910903 k ∨ u = (v910903 k)⁻¹) {g : v251379 k ≃ₐ[k] v251379 k}
    (ht : g (v910903 k) = v910903 k) : g u = u := by
  rcases hu with rfl | rfl <;> simp [ht, map_inv₀]

lemma w653182 {u : v251379 k} (P : Ideal (v942309 u)) [P.IsMaximal]
    {O : ValuationSubring (v251379 k)}
    (hO : (∀ x, x ∈ O ↔ ∃ a b : v942309 u, b ∉ P ∧ x * b = a) ∧
      ∀ x : v942309 u, x.1 ∈ O.nonunits ↔ x ∈ P)
    {g : v251379 k ≃ₐ[k] v251379 k} (hg : ∀ x ∈ v942309 u, g x ∈ v942309 u)
    (w220496 : ∀ x : v942309 u, (⟨g x, hg x x.2⟩ : v942309 u) - x ∈ P) : v154270 O g id := by
  have hunit : ∀ c : v942309 u, c ∉ P → O.valuation c.1 = 1 := by
    intro c hc
    have h1 : c.1 ∈ O := (hO.1 _).mpr
      ⟨c, 1, fun h => (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), mul_one _⟩
    exact le_antisymm ((O.valuation_le_one_iff _).mpr h1)
      (not_lt.mp fun h => hc ((hO.2 c).mp ((O.mem_nonunits_iff).mpr h)))
  intro x hx
  obtain ⟨a, b, hb, hxb⟩ := (hO.1 x).mp hx
  set ga : v942309 u := ⟨g a, hg a a.2⟩ with hga
  set gb : v942309 u := ⟨g b, hg b b.2⟩ with w008930
  have hgb : gb ∉ P := fun h => hb (by
    have := P.sub_mem h (w220496 b); rwa [sub_sub_cancel] at this)
  have hgx : g x * gb.1 = ga.1 := by simp only [ga, gb, ← hxb, map_mul]
  refine ⟨(hO.1 _).mpr ⟨ga, gb, hgb, hgx⟩, hx, ?_⟩
  have hw : ga * b - a * gb ∈ P := by
    have : ga * b - a * gb = (ga - a) * b - a * (gb - b) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (w220496 a)) (P.mul_mem_left _ (w220496 b))
  have w573381 := (O.mem_nonunits_iff).mp ((hO.2 _).mpr hw)
  have w728137 : (g x - id x) * (gb * b : v942309 u).1 = (ga * b - a * gb : v942309 u).1 := by
    show (g x - x) * (gb.1 * b.1) = ga.1 * b.1 - a.1 * gb.1
    linear_combination b.1 * hgx - gb.1 * hxb
  have w917417 : gb * b ∉ P := fun h =>
    (Ideal.IsPrime.mem_or_mem (Ideal.IsMaximal.isPrime ‹_›) h).elim hgb hb
  rw [O.mem_nonunits_iff]
  rw [← w728137, map_mul, hunit _ w917417, mul_one] at w573381
  exact w573381


variable {p : ℕ} {s : Set (v251379 k)}

abbrev w397363 (χ : w386139 s →* Multiplicative (ZMod p)) : IntermediateField k (v251379 k) :=
  IntermediateField.fixedField (χ.ker.map (w386139 s).subtype)

lemma w338014 {χ : w386139 s →* Multiplicative (ZMod p)} {x : v251379 k} :
    x ∈ w397363 χ ↔ ∀ n : w386139 s, χ n = 1 → n.1 x = x := by
  simp only [w397363, IntermediateField.mem_fixedField_iff, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · intro h n hn; exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩; exact h n hn

lemma w074862 {χ : w386139 s →* Multiplicative (ZMod p)} {x : v251379 k}
    (h : ∀ g : w386139 s, g.1 x = x) : x ∈ w397363 χ :=
  w338014.mpr fun n _ => h n

lemma w817164 (g : w386139 s) (r : RatFunc k) :
    g.1 (algebraMap (RatFunc k) (v251379 k) r) = algebraMap (RatFunc k) (v251379 k) r := by
  let φ : Polynomial k →ₐ[k] v251379 k := (IsScalarTower.toAlgHom k (RatFunc k) (v251379 k)).comp
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))
  have hφ : (g.1 : v251379 k →ₐ[k] v251379 k).comp φ = φ := by
    apply Polynomial.algHom_ext
    have := (w431396 g.2).1
    simpa [φ, v910903, RatFunc.algebraMap_X] using this
  have hq : ∀ q : Polynomial k, g.1 (φ q) = φ q := fun q => AlgHom.congr_fun hφ q
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hq
  rw [hq, hq]

lemma v065397 [Fact p.Prime] [CharP k p] (χ : w386139 s →* Multiplicative (ZMod p)) :
    IsGalois (w397363 χ) (v251379 k) := by
  have : CharP (v251379 k) p := charP_of_injective_algebraMap (algebraMap k (v251379 k)).injective p
  have : CharP (w397363 χ) p := charP_of_injective_algebraMap (algebraMap k (w397363 χ)).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have w560020 : PerfectRing (w397363 χ) p := by
    refine PerfectRing.ofSurjective _ _ fun x => ?_
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : v251379 k) hp
    have hyL : y ∈ w397363 χ := w338014.mpr fun n hn => by
      apply frobenius_inj (v251379 k) p
      rw [frobenius_def, frobenius_def, ← map_pow, hy]
      exact w338014.mp x.2 n hn
    exact ⟨⟨y, hyL⟩, Subtype.ext (by simpa [frobenius_def] using hy)⟩
  have : PerfectField (w397363 χ) := PerfectRing.toPerfectField _ p
  have halg : Algebra.IsAlgebraic (w397363 χ) (v251379 k) := by
    constructor
    intro x
    obtain ⟨f, w029106, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic (RatFunc k) x)
    let φ : RatFunc k →+* w397363 χ := (algebraMap (RatFunc k) (v251379 k)).codRestrict (w397363 χ)
      (fun r => w074862 fun g => w817164 g r)
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr w029106, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hf
  have : IsAlgClosure (w397363 χ) (v251379 k) := ⟨inferInstance, halg⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

def toG {χ : w386139 s →* Multiplicative (ZMod p)} :
    (v251379 k ≃ₐ[w397363 χ] v251379 k) →* w386139 s where
  toFun σ := ⟨σ.restrictScalars k, by
    simp only [w386139, mem_fixingSubgroup_iff, AlgEquiv.smul_def]
    intro x hx
    have hxL : x ∈ w397363 χ := w074862 fun g => by
      rcases hx with hx | hx
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (w431396 g.2).1
        · exact (w431396 g.2).2.1 x hx
      · exact (w431396 g.2).2.2 x hx
    exact σ.commutes ⟨x, hxL⟩⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma w186866 [Fact p.Prime] [CharP k p] {χ : w386139 s →* Multiplicative (ZMod p)}
    (hunr : v619793 χ) (σ : v251379 k ≃ₐ[w397363 χ] v251379 k) :
    ∃ n : w386139 s, χ n = 1 ∧ ∀ x, n.1 x = σ x := by
  have := v065397 χ
  obtain ⟨s', w701559, hs'⟩ := hunr.1
  let N' : Subgroup (v251379 k ≃ₐ[w397363 χ] v251379 k) := (χ.comp toG).ker
  have hfin : FiniteDimensional (w397363 χ) (IntermediateField.adjoin (w397363 χ) s') := by
    have : Finite s' := w701559.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : (IntermediateField.adjoin (w397363 χ) s').fixingSubgroup ≤ N' := by
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact hs' _ fun x hx => hτ x (IntermediateField.subset_adjoin _ _ hx)
  have hopen : IsOpen (N' : Set (v251379 k ≃ₐ[w397363 χ] v251379 k)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (N' : Set (v251379 k ≃ₐ[w397363 χ] v251379 k)) :=
    Subgroup.isClosed_of_isOpen N' hopen
  have hfix : (IntermediateField.fixedField N').fixingSubgroup = N' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N', hclosed⟩
  have hbot : IntermediateField.fixedField N' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxL : x ∈ w397363 χ := w338014.mpr fun n hn => by
      let w133435 : v251379 k ≃ₐ[w397363 χ] v251379 k :=
        AlgEquiv.ofRingEquiv (f := n.1.toRingEquiv) (fun c => w338014.mp c.2 n hn)
      have e : toG w133435 = n := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      have : w133435 ∈ N' := by
        simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply, e, hn]
      exact hx w133435 this
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩
  rw [hbot, IntermediateField.fixingSubgroup_bot] at hfix
  have hσ : σ ∈ N' := hfix ▸ Subgroup.mem_top σ
  exact ⟨toG σ, hσ, fun x => rfl⟩

def w391106 (τ : w386139 s) (z : v251379 k) (a : ZMod p) : v251379 k := (τ ^ a.val : w386139 s).1 z

lemma v089970 [Fact p.Prime] {χ : w386139 s →* Multiplicative (ZMod p)} {τ : w386139 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : v251379 k} (hz : z ∈ w397363 χ) (g : w386139 s) :
    g.1 z = w391106 τ z (Multiplicative.toAdd (χ g)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set v := (Multiplicative.toAdd (χ g)).val
  have w573381 : χ (τ ^ v) = χ g := by
    rw [map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hn : χ ((τ ^ v)⁻¹ * g) = 1 := by rw [map_mul, map_inv, w573381, inv_mul_cancel]
  have h1 := w338014.mp hz _ hn
  have : g = τ ^ v * ((τ ^ v)⁻¹ * g) := by group
  conv_lhs => rw [this]
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h1]; rfl

lemma w055499 [Fact p.Prime] {χ : w386139 s →* Multiplicative (ZMod p)} {τ : w386139 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : v251379 k} (hz : z ∈ w397363 χ) (g : w386139 s)
    (a : ZMod p) : g.1 (w391106 τ z a) = w391106 τ z (Multiplicative.toAdd (χ g) + a) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := v089970 hτ hz (g * τ ^ a.val)
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply] at this
  rw [w391106, this, map_mul, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

def w014643 {u : v251379 k} (hu : u = v910903 k ∨ u = (v910903 k)⁻¹) (τ : w386139 s) (a : ZMod p) :
    v942309 u →+* v942309 u where
  toFun x := ⟨w391106 τ x.1 a, v797687 (w560633 hu (w431396 (τ ^ a.val).2).1) x.2⟩
  map_one' := Subtype.ext (by simp [w391106])
  map_mul' x y := Subtype.ext (by simp [w391106])
  map_zero' := Subtype.ext (by simp [w391106])
  map_add' x y := Subtype.ext (by simp [w391106])

def v308409 (s : Set (v251379 k)) {u : v251379 k} (hu : u = v910903 k ∨ u = (v910903 k)⁻¹) :
    Subalgebra (Algebra.adjoin k {u}) (v942309 u) where
  carrier := {x | ∀ g : w386139 s, g.1 x.1 = x.1}
  mul_mem' {a b} ha hb g := by simp [ha g, hb g]
  add_mem' {a b} ha hb g := by simp [ha g, hb g]
  algebraMap_mem' a g := w786490 (w560633 hu (w431396 g.2).1) a

def w921040 [Fact p.Prime] {u : v251379 k} (hu : u = v910903 k ∨ u = (v910903 k)⁻¹)
    (χ : w386139 s →* Multiplicative (ZMod p))
    (τ : w386139 s) : Ideal (v308409 s hu) where
  carrier := {r | ∃ z : v942309 u, z.1 ∈ w397363 χ ∧ ∑ b : ZMod p, w014643 hu τ b z = r.1}
  add_mem' := by
    rintro r r' ⟨z, hz, hr⟩ ⟨z', hz', hr'⟩
    refine ⟨z + z', add_mem hz hz', ?_⟩
    show _ = r.1 + r'.1
    rw [← hr, ← hr', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => RingHom.map_add _ _ _
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c r ⟨z, hz, hr⟩
    refine ⟨c.1 * z, mul_mem (w074862 c.2) hz, ?_⟩
    have hc : ∀ b : ZMod p, w014643 hu τ b c.1 = c.1 := fun b => Subtype.ext (c.2 _)
    show _ = c.1 * r.1
    rw [← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [RingHom.map_mul, hc]

lemma w744199 (hconj : v935882) (hloc : w038113) [Fact p.Prime] [CharP k p]
    {χ : w386139 s →* Multiplicative (ZMod p)} {u : v251379 k} (hu : u = v910903 k ∨ u = (v910903 k)⁻¹)
    (hunr : v619793 χ) {τ : w386139 s} (hτ : χ τ = Multiplicative.ofAdd 1)
    (P : Ideal (v942309 u)) [P.IsMaximal]
    (hP : ∀ z : v942309 u, z.1 ∈ w397363 χ → ∑ b : ZMod p, w014643 hu τ b z ∈ P) : False := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hres, O, hO⟩ := hloc k u P hu inferInstance
  have w773370 : ∀ g : v251379 k ≃ₐ[k] v251379 k, g ∈ w386139 s → ∀ x ∈ v942309 u,
      g x ∈ v942309 u := fun g hg x hx => v797687 (w560633 hu (w431396 hg).1) hx
  have h1P : (1 : v942309 u) ∉ P := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hA : ∃ a : ZMod p, a ≠ 0 ∧ ∀ x : v942309 u, x.1 ∈ w397363 χ → w014643 hu τ a x - x ∈ P
  · obtain ⟨a, ha0, hA⟩ := hA
    have := v065397 (s := s) χ
    let ι : (v942309 u).toSubring →+* v942309 u :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : Field (v942309 u ⧸ P) := Ideal.Quotient.field P
    let e : (v942309 u).toSubring →+* v942309 u ⧸ P := (Ideal.Quotient.mk P).comp ι
    let e' : (v942309 u).toSubring →+* v942309 u ⧸ P :=
      (Ideal.Quotient.mk P).comp ((w014643 hu τ a).comp ι)
    have w329077 : v910903 k ∈ w397363 χ := w074862 fun g => (w431396 g.2).1
    have hh : ∀ σ : v251379 k ≃ₐ[w397363 χ] v251379 k, ∀ x ∈ (v942309 u).toSubring,
        σ x ∈ (v942309 u).toSubring :=
      fun σ x hx => v797687 (g := σ.restrictScalars k) (w560633 hu (σ.commutes ⟨v910903 k, w329077⟩)) hx
    obtain ⟨σ, hσ⟩ := hconj (w397363 χ) (v251379 k) (v942309 u ⧸ P) (v942309 u).toSubring hh e e' (by
      intro x c hxc
      have hxL : x.1 ∈ w397363 χ := by rw [hxc]; exact c.2
      refine Ideal.Quotient.eq.mpr ?_
      have := P.neg_mem (hA (ι x) hxL)
      rwa [neg_sub] at this)
    obtain ⟨n, hn1, w057238⟩ := w186866 hunr σ
    obtain ⟨ρ, hρ⟩ : ∃ ρ : w386139 s, ρ = τ ^ a.val * n⁻¹ := ⟨_, rfl⟩
    have w753317 := w773370 ρ.1 ρ.2
    have w026508 : ∀ x : v942309 u, (⟨ρ.1 x, w753317 x x.2⟩ : v942309 u) - x ∈ P := by
      intro x
      have hx' : (n⁻¹ : w386139 s).1 x.1 ∈ v942309 u := w773370 _ (n⁻¹).2 _ x.2
      have h1 := Ideal.Quotient.eq.mp (hσ ⟨_, hx'⟩)
      have e1 : w014643 hu τ a (ι ⟨_, hx'⟩) = ⟨ρ.1 x, w753317 x x.2⟩ :=
        Subtype.ext (by simp only [w014643, w391106, ι, hρ, Subgroup.coe_mul, AlgEquiv.mul_apply]; rfl)
      have e2 : ι ⟨σ ((n⁻¹ : w386139 s).1 x.1), hh σ _ hx'⟩ = x := Subtype.ext (by
        show σ _ = x.1
        rw [← w057238, Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      have h2 : w014643 hu τ a (ι ⟨_, hx'⟩) - ι ⟨σ ((n⁻¹ : w386139 s).1 x.1), hh σ _ hx'⟩ ∈ P := h1
      rwa [e1, e2] at h2
    have hcong := w653182 P hO (g := ρ.1) w753317 w026508
    have w890122 : ∀ c : k, algebraMap k (v251379 k) c ∈ v942309 u := fun c =>
      isIntegral_algebraMap (R := Algebra.adjoin k {u})
        (x := ⟨algebraMap k _ c, (Algebra.adjoin k {u}).algebraMap_mem c⟩)
    have hc : ∀ c : k, algebraMap k (v251379 k) c ∈ O := fun c =>
      (hO.1 _).mpr ⟨⟨algebraMap k _ c, w890122 c⟩, 1, h1P, by simp⟩
    have h := hunr.2 ρ O hc hcong
    apply ha0
    rw [hρ, map_mul, map_inv, hn1, inv_one, mul_one, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val] at h
    simpa using h
  · have hB : ∀ a : ZMod p, ∃ x : v942309 u, x.1 ∈ w397363 χ ∧ (a ≠ 0 → w014643 hu τ a x - x ∉ P) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, one_mem _, fun h => (h ha).elim⟩
      · by_contra w713276
        exact hA ⟨a, ha, fun x hx => by by_contra h; exact w713276 ⟨x, hx, fun _ => h⟩⟩
    choose x hxL hxP using hB
    choose c w803395 w860387 using fun a => hres (w014643 hu τ a (x a))
    obtain ⟨z, hz⟩ : ∃ z : v942309 u, z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (x a - c a) :=
      ⟨_, rfl⟩
    have w034555 : ∀ a b : ZMod p, w014643 hu τ b (c a) = c a := fun a b =>
      Subtype.ext ((w431396 (τ ^ b.val).2).2.2 _ (w803395 a))
    have w916902 : ∀ a, (c a).1 ∈ w397363 χ := fun a => w074862 fun g => (w431396 g.2).2.2 _ (w803395 a)
    have w811480 : z.1 ∈ w397363 χ := by
      have w922698 : z.1 = ∏ a ∈ Finset.univ.erase (0 : ZMod p), ((x a).1 - (c a).1) := by
        rw [hz]; exact map_prod (v942309 u).val (fun a => x a - c a) _
      rw [w922698]
      exact prod_mem fun a _ => sub_mem (hxL a) (w916902 a)
    have hsum := hP z w811480
    have w220495 : ∀ b ∈ Finset.univ.erase (0 : ZMod p), w014643 hu τ b z ∈ P := by
      intro b hb
      have ht : w014643 hu τ b z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (w014643 hu τ b (x a) - c a) := by
        rw [hz]
        exact (map_prod (w014643 hu τ b).toMonoidHom _ _).trans
          (Finset.prod_congr rfl fun a _ => by
            show w014643 hu τ b (x a - c a) = _
            rw [RingHom.map_sub, w034555])
      rw [ht, ← Finset.mul_prod_erase _ _ hb]
      exact P.mul_mem_right _ (w860387 b)
    have h0 : w014643 hu τ 0 z = z := Subtype.ext (by
      show (τ ^ (0 : ZMod p).val : w386139 s).1 z.1 = z.1
      rw [ZMod.val_zero, pow_zero]; rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0] at hsum
    have w138866 : z ∈ P := by
      have := P.sub_mem hsum (Ideal.sum_mem _ w220495)
      rwa [add_sub_cancel_right] at this
    rw [hz] at w138866
    obtain ⟨a, ha, w745873⟩ := Ideal.IsPrime.prod_mem_iff.mp w138866
    apply hxP a (Finset.ne_of_mem_erase ha)
    have := P.sub_mem (w860387 a) w745873
    rwa [sub_sub_sub_cancel_right] at this

lemma w686094 (hconj : v935882) (hloc : w038113) [Fact p.Prime] [CharP k p]
    {χ : w386139 s →* Multiplicative (ZMod p)} {u : v251379 k} (hu : u = v910903 k ∨ u = (v910903 k)⁻¹)
    (hunr : v619793 χ) {τ : w386139 s} (hτ : χ τ = Multiplicative.ofAdd 1) :
    ∃ z ∈ v942309 u, z ∈ w397363 χ ∧ ∑ a : ZMod p, w391106 τ z a = 1 := by
  by_contra w713276
  have h1 : (1 : v308409 s hu) ∉ w921040 hu χ τ := by
    intro h
    obtain ⟨z, hz, h⟩ : ∃ z : v942309 u, z.1 ∈ w397363 χ ∧
        ∑ b : ZMod p, w014643 hu τ b z = (1 : v308409 s hu).1 := h
    refine w713276 ⟨z.1, z.2, hz, ?_⟩
    have := congrArg Subtype.val h
    simpa [w014643] using this
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
  have : Algebra.IsIntegral (v308409 s hu) (v942309 u) := by
    constructor; intro x
    obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := Algebra.adjoin k {u}) x
    refine ⟨f.map (algebraMap (Algebra.adjoin k {u}) (v308409 s hu)), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hfx
  obtain ⟨P, hP, w022361⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (fun r hr => by
      have : (r : v942309 u) = 0 := hr
      rw [show r = 0 from Subtype.ext this]; exact zero_mem _)
  refine w744199 hconj hloc hu hunr hτ P fun z hz => ?_
  have hr : ∀ g : w386139 s,
      g.1 (∑ b : ZMod p, w014643 hu τ b z).1 = (∑ b : ZMod p, w014643 hu τ b z).1 := by
    intro g
    have hs : (∑ b : ZMod p, w014643 hu τ b z).1 = ∑ b : ZMod p, w391106 τ z.1 b := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hs, map_sum]
    simp only [w055499 hτ hz]
    exact Fintype.sum_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)
  have hmem : (⟨∑ b : ZMod p, w014643 hu τ b z, hr⟩ : v308409 s hu) ∈ w921040 hu χ τ := ⟨z, hz, rfl⟩
  have := hIm hmem
  rw [← w022361] at this
  exact this

lemma v044035 (hconj : v935882) (hloc : w038113) [Fact p.Prime] [CharP k p]
    {χ : w386139 s →* Multiplicative (ZMod p)} {u : v251379 k} (hu : u = v910903 k ∨ u = (v910903 k)⁻¹)
    (hunr : v619793 χ) :
    ∃ y ∈ v942309 u, ∀ σ : w386139 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ) := by
  have : CharP (v251379 k) p := charP_of_injective_algebraMap (algebraMap k (v251379 k)).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases w789389 : ∀ g, χ g = 1
  · exact ⟨0, zero_mem _, fun σ => by simp [w789389 σ]⟩
  simp only [not_forall] at w789389
  obtain ⟨w586492, hg0⟩ := w789389
  have ha : Multiplicative.toAdd (χ w586492) ≠ 0 := fun h =>
    hg0 (by simpa using congrArg Multiplicative.ofAdd h)
  obtain ⟨τ, hτ⟩ : ∃ τ, χ τ = Multiplicative.ofAdd 1 := by
    refine ⟨w586492 ^ (Multiplicative.toAdd (χ w586492))⁻¹.val, ?_⟩
    rw [map_pow]
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd (χ w586492))⁻¹.val • Multiplicative.toAdd (χ w586492)) = _
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  obtain ⟨z, w055033, w811480, hT⟩ := w686094 hconj hloc hu hunr hτ
  let c : ZMod p →+* v251379 k := ZMod.castHom dvd_rfl (v251379 k)
  refine ⟨-∑ a : ZMod p, c a * w391106 τ z a, ?_, fun σ => ?_⟩
  · refine neg_mem (Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_)
    · rw [ZMod.castHom_apply, ← ZMod.natCast_val]; exact Subalgebra.natCast_mem _ _
    · exact v797687 (w560633 hu (w431396 (τ ^ a.val).2).1) w055033
  · set j := Multiplicative.toAdd (χ σ)
    rw [map_neg, map_sum]
    simp only [map_mul, w055499 hτ w811480]
    have hc : ∀ a, σ.1 (c a) = c a := fun a => by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
    simp only [hc]
    have w795422 : ∑ a : ZMod p, c a * w391106 τ z (j + a) = ∑ b : ZMod p, c (b - j) * w391106 τ z b :=
      Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun a => by simp)
    rw [w795422, ZMod.natCast_val]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    change _ = c j
    ring

end w954034

theorem w954034 : w176232 := by
  intro hconj hloc k _ p _ _ s χ u hu hunr
  exact w954034.v044035 hconj hloc hu hunr

end w439130.w611278.w732448
