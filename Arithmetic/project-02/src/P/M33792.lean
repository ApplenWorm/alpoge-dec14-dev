import P.M48344
import P.M50620
import P.M30183
import P.M31445
import P.M23831
import P.M02113

open w403962.v724242
namespace w595962.w325710

variable {s n g k q d : ℕ} {f : Fin (s + 1) → ℤ} {φ : w507421 f →+* w687479} {K : w158202}

def w702225.v005351 (φ : w507421 f →+* w687479) (β : Module.Basis (Fin n) ℚ K) (x : w702225 n g k f)
    (c : w838412 g k x.1) : Prop :=
  c.origin = φ ∘ x.2.1.1 ∧ (∀ i, c.value i = φ ∘ x.2.1.2 i) ∧ ∀ A : w440208 K, c.w012522 A →
    w807485 (x.2.2.v377247 β) A

private theorem w196175 (h : Function.Injective φ) {α β : Type} [Fintype α] [Fintype β]
    (w : β → w507421 f)
    (A : α → β → w507421 f) : w345566 (fun z : Option α => z.elim w A) ≠ w345566 A ↔
      ∃ v : β → w687479, v ⬝ᵥ φ ∘ w ≠ 0 ∧ ∀ a, v ⬝ᵥ φ ∘ A a = 0 := by
  rw [w543099 h, w543099 h, Option.range_eq, ← not_iff_not,
    not_not]
  refine .trans (b := φ ∘ w ∈ Submodule.span w687479 (Set.range fun a => φ ∘ A a)) ⟨fun e => ?_,
    fun m => ?_⟩ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) e.symm).ge
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact congrArg (fun W : Submodule w687479 _ =>
      Module.finrank w687479 W) (Submodule.span_insert_eq_span m)
  · simp only [w637148, Set.forall_mem_range, not_exists, not_and', not_not]

private theorem w867482 (h : Function.Injective φ) {m m' : ℕ} {o : Fin m → w507421 f}
    {v : Fin m → w920138 g k → w507421 f} {v' : Fin m' → w920138 g k →
      w507421 f} {c : w838412 g k m}
    {c' : w838412 g k m'} (ho : c.origin = φ ∘ o) (w573381 : ∀ i, c.value i = φ ∘ v i) (hv' : ∀ i,
      c'.value i = φ ∘ v' i)
    (S : Finset (w920138 g k × w920138 g k)) : w231021 q d o v v' S ↔ c.w231021 c' q d S := by
  refine and_congr (by simp only [w035732, zero_add, Finset.mem_coe]) ?_
  simp only [w196175 h]
  rw [exists_comm]
  refine (Equiv.curry _ _ _).exists_congr fun G =>
    exists_and_right.trans (and_congr (exists_congr fun i => ?_) ?_)
  · simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ho]
  · simp only [Prod.forall (α := S), Subtype.forall, Prod.forall (α := Fin m'), Finset.mem_coe]
    refine forall₄_congr fun p _ i j => ?_
    simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, w573381, hv', mul_sub, sub_eq_zero,
      Finset.sum_mul, mul_assoc]

private theorem w175631 (h : Function.Injective φ) {m : ℕ} {v : Fin m → w920138 g k →
    w507421 f}
    {c : w838412 g k m} (w573381 : ∀ i, c.value i = φ ∘ v i) {r : w507421 f} {γ : RingAut w687479}
    (hγ : ∀ x, γ (φ x) = φ (v251235 r x)) (l l' : w920138 g k) :
      w891620 r v l l' ↔ c.w891620 γ l l' := by
  simp only [w891620, w838412.w891620, w573381, Function.comp_apply, hγ, ← map_mul, h.eq_iff]

theorem w200862.w891283 {Z : Finset (w507421 f)} (h : w200862 Z φ)
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → w507421 f} (hκ : ∀ i, φ (κ i) = β i) {x y : w702225 n g k f} {c c'}
      (hx : x.v005351 φ β c) (hy : y.v005351 φ β c') :
    v379283 Z κ q d x y ↔ c.w403563 c' K q d := by
  have double (a b : (Fin g → ℤ) × (Fin g → ℤ)) : v341837 (16 * k * w019135 g k) a (2 • b) ↔
      ∃ t, a = 2 • (b + (8 * k * w019135 g k) • t) := by
    simp only [w035732, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul]
  have swap (S : Finset (w920138 g k × w920138 g k)) :
      (S.image Prod.swap : Set (w920138 g k × w920138 g k)) = Prod.swap ⁻¹'
        (SetLike.coe S) := by
    rw [Finset.coe_image, Set.image_swap_eq_preimage_swap]
  have w050415 (S : Finset (w920138 g k × w920138 g k)) :
    (∀ r ∈ Z, (∀ i, v251235 r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, w891620 r x.2.1.2 p.1 p'.1 ∧ w891620 r y.2.1.2 p.2 p'.2) ↔
        ∀ γ : w115993 K, ∀ p ∈ S, ∃ p' ∈ S, c.w891620 γ.1 p.1 p'.1 ∧
          c'.w891620 γ.1 p.2 p'.2 := by
    refine ⟨fun H γ => ?_, fun H r hr fix => ?_⟩
    · obtain ⟨r, hr, hγ⟩ := h.restrict γ.1
      simpa only [w175631 h.injective hx.2.1 hγ, w175631 h.injective hy.2.1 hγ] using
        H r hr fun i => h.injective (by rw [← hγ, hκ, γ.2 _ (β i).2])
    · obtain ⟨-, γ, hγ⟩ := h.extend r hr
      simp only [w175631 h.injective hx.2.1 hγ, w175631 h.injective hy.2.1 hγ]
      exact H ⟨γ, w502414 β (AlgHom.equalizer γ.toRingHom.toRatAlgHom (.id ℚ w687479)) fun i =>
        show γ (β i) = β i by rw [← hκ, hγ, fix]⟩
  simp only [v379283, double, w050415, w867482 h.injective hx.1 hx.2.1 hy.2.1,
    w867482 h.injective hy.1 hy.2.1 hx.2.1, swap]
  refine ⟨fun ⟨S, a, b, c, d, e⟩ => ⟨S, a, b, c, d, e⟩, fun ⟨S, l⟩ => ?_⟩
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨S, l.zero, l.double, l.w050415, l.forward, l.backward⟩

theorem w363232.w942507 : Function.Injective (w363232.v994059 (n := n)) := by
  intro x y e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Encodable.encode_injective e)
  exact Prod.ext (List.ofFn_injective.list_map a)
    ((List.ofFn_injective.prodMap Function.injective_id).list_map.list_map b)

theorem w004438 {S : Finset (Finset (w363232 n))} (h : S.Nonempty) : w409779 S ∈ S := by
  obtain ⟨o, ho, least⟩ := S.exists_min_image (fun o => ∑ x ∈ o, 2 ^ x.v994059) h
  have sum (a : Finset (w363232 n)) : ∑ i ∈ a.image w363232.v994059, 2 ^ i = ∑ x ∈ a, 2 ^ x.v994059 :=
    Finset.sum_image w363232.w942507.injOn
  rwa [w409779, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ho, least⟩, fun a ha =>
    ?_⟩,
    Finset.singleton_biUnion]
  rw [Finset.mem_filter] at ha
  exact Finset.image_injective w363232.w942507 (Finset.geomSum_injective le_rfl
    ((sum a).trans (((ha.2 o ho).antisymm (least a ha.1)).trans (sum o).symm)))

end w595962.w325710
