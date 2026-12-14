module
public import P.M37235

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w822190
variable (S : w192698)

abbrev w274393 (D : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)) :=
  Option (Unit ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool ⊕ D)

def w083519 {K : Type} [Field K] [Algebra S.k K] (θ : S.k) (D : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k))
    (x y : Fin (S.r + 1) → K) (b b' : Fin (S.r + 1)) (a : K) : w274393 S D → K
  | none => a
  | some (.inl _) => algebraMap S.k K θ
  | some (.inr (.inl l)) => Sum.elim x y l
  | some (.inr (.inr (.inl true))) => (x b)⁻¹
  | some (.inr (.inr (.inl false))) => (y b')⁻¹
  | some (.inr (.inr (.inr d))) => aeval (Sum.elim x y) d.1 / a

theorem v621831 {K : Type} [Field K] [Algebra S.k K] {θ : S.k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (V : Subring K) (hQ : ∀ q : ℚ, (q : K) ∈ V) (w636478 : algebraMap S.k K θ ∈ V) (c : S.k) :
    algebraMap S.k K c ∈ V := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hc : c ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ]
    exact Algebra.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem c hc => rw [Set.mem_singleton_iff.1 hc]; exact w636478
  | algebraMap q => simpa using hQ q
  | add c c' _ _ h h' => rw [map_add]; exact add_mem h h'
  | mul c c' _ _ h h' => rw [map_mul]; exact mul_mem h h'

variable {S}
variable {K : Type} [Field K] [Algebra S.k K] (V : ValuationSubring K) (hk : ∀ c : S.k, algebraMap S.k K c ∈ V)

def w273606 : S.k →+* V where
  toFun c := ⟨algebraMap S.k K c, hk c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' c c' := Subtype.ext (map_mul _ c c')
  map_zero' := Subtype.ext (map_zero _)
  map_add' c c' := Subtype.ext (map_add _ c c')

theorem w643550 {σ : Type} (p : MvPolynomial σ S.k) (v : σ → K) (w573381 : ∀ s, v s ∈ V) :
    ∃ h : aeval v p ∈ V, IsLocalRing.residue V ⟨aeval v p, h⟩ =
      eval₂ ((IsLocalRing.residue V).comp (w273606 V hk)) (fun s => IsLocalRing.residue V ⟨v s, w573381 s⟩) p := by
  set e := eval₂ (w273606 V hk) (fun s => (⟨v s, w573381 s⟩ : V)) p
  have he : (e : K) = aeval v p := by
    change V.subtype e = _
    rw [MvPolynomial.eval₂_comp_left, aeval_def]
    rfl
  refine ⟨he ▸ e.2, ?_⟩
  have h1 : (⟨aeval v p, he ▸ e.2⟩ : V) = e := Subtype.ext he.symm
  rw [h1, MvPolynomial.eval₂_comp_left]
  rfl

variable (S) in
theorem v063517 [CharZero K] {θ : S.k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {D : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)} (hD : ∀ j l, S.G.law j l ∈ D)
    {x y : Fin (S.r + 1) → K} (hx : ∀ i, aeval x (S.ρ i) = 0) (hy : ∀ i, aeval y (S.ρ i) = 0) {b b' : Fin (S.r + 1)}
    (hb : S.ω.Λ b = ∅) (hb' : S.ω.Λ b' = ∅) (hxb : x b ≠ 0) (hyb : y b' ≠ 0) {a : K} (ha : a ≠ 0) :
    a⁻¹ ∈ Algebra.adjoin ℚ (Set.range (w083519 S θ D x y b b' a)) := by
  classical
  set z := w083519 S θ D x y b b' a
  set A := Algebra.adjoin ℚ (Set.range z)
  have w338755 : ∀ i, z i ∈ A := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  by_contra hnot
  let f : A.toSubring := ⟨a, w338755 none⟩
  have hI : Ideal.span {f} ≠ ⊤ := by
    intro htop
    obtain ⟨v, w573381⟩ := (Ideal.span_singleton_eq_top.mp htop).exists_right_inv
    apply hnot
    have h1 : a * (v : K) = 1 := congrArg Subtype.val w573381
    rw [inv_eq_of_mul_eq_one_right h1]
    exact v.2
  obtain ⟨V, w030833, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hzV : ∀ i, z i ∈ V := fun i => w030833 (w338755 i)
  have hQ : ∀ q : ℚ, (q : K) ∈ V := fun q => by simpa using w030833 (Subalgebra.algebraMap_mem A q)
  have hk : ∀ c : S.k, algebraMap S.k K c ∈ V :=
    v621831 S hθ V.toSubring hQ (hzV (some (.inl ())))
  have w350689 : V.valuation a < 1 := (V.mem_nonunits_iff).1 (hV ⟨f, Ideal.subset_span rfl, rfl⟩)
  have hxV : ∀ l, x l ∈ V := fun l => hzV (some (.inr (.inl (.inl l))))
  have hyV : ∀ l, y l ∈ V := fun l => hzV (some (.inr (.inl (.inr l))))
  have w983488 : ∀ s, Sum.elim x y s ∈ V := fun s => hzV (some (.inr (.inl s)))
  let _ : Algebra S.k (IsLocalRing.ResidueField V) := ((IsLocalRing.residue V).comp (w273606 V hk)).toAlgebra
  set w804753 : Fin (S.r + 1) → IsLocalRing.ResidueField V := fun l => IsLocalRing.residue V ⟨x l, hxV l⟩
  set yr : Fin (S.r + 1) → IsLocalRing.ResidueField V := fun l => IsLocalRing.residue V ⟨y l, hyV l⟩
  have hunit : ∀ {t : K} (ht : t ∈ V), t⁻¹ ∈ V → t ≠ 0 → IsLocalRing.residue V ⟨t, ht⟩ ≠ 0 := by
    intro t ht hti w846707
    rw [Ne, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, not_lt]
    have h1 := congrArg V.valuation (mul_inv_cancel₀ w846707)
    rw [map_mul, map_one] at h1
    have h2 := (V.valuation_le_one_iff _).2 hti
    by_contra h4
    exact absurd h1 (ne_of_lt ((mul_le_of_le_one_right' h2).trans_lt (not_le.1 h4)))
  have hρ : ∀ (w : Fin (S.r + 1) → K) (hw : ∀ l, w l ∈ V), (∀ i, aeval w (S.ρ i) = 0) →
      ∀ i, aeval (fun l => IsLocalRing.residue V ⟨w l, hw l⟩) (S.ρ i) = 0 := by
    intro w hw h0 i
    obtain ⟨hm, he⟩ := w643550 V hk (S.ρ i) w hw
    have h1 : (⟨aeval w (S.ρ i), hm⟩ : V) = 0 := Subtype.ext (h0 i)
    rw [h1, map_zero] at he
    exact he.symm
  obtain ⟨w728383, hPp⟩ := w473788.v294081.w345183 S.homogeneous (hρ x hxV hx)
    ⟨b, hb, hunit (hxV b) (hzV (some (.inr (.inr (.inl true))))) hxb⟩
  obtain ⟨Qq, hQq⟩ := w473788.v294081.w345183 S.homogeneous (hρ y hyV hy)
    ⟨b', hb', hunit (hyV b') (hzV (some (.inr (.inr (.inl false))))) hyb⟩
  obtain ⟨j, l, hjl⟩ := S.G.complete _ w728383 Qq w804753 yr hPp hQq
  obtain ⟨hm, he⟩ := w643550 V hk (S.G.law j l) (Sum.elim x y) w983488
  have e1 : (Sum.elim w804753 yr) = fun s => IsLocalRing.residue V ⟨Sum.elim x y s, w983488 s⟩ := by
    funext s
    cases s <;> rfl
  rw [e1] at hjl
  have h2 : IsLocalRing.residue V ⟨_, hm⟩ ≠ 0 := by rw [he]; exact hjl
  rw [Ne, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, not_lt] at h2
  have hq := (V.valuation_le_one_iff _).2 (hzV (some (.inr (.inr (.inr ⟨S.G.law j l, hD j l⟩)))))
  have e2 : aeval (Sum.elim x y) (S.G.law j l) = aeval (Sum.elim x y) (S.G.law j l) / a * a := by
    field_simp
  have hlt : V.valuation (aeval (Sum.elim x y) (S.G.law j l)) < 1 := by
    rw [e2, map_mul]
    exact (mul_le_of_le_one_left' hq).trans_lt w350689
  exact absurd h2 (not_le.2 hlt)

end w822190
end w387988.w430892
