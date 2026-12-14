module
public import P.M78551
public import P.M29212

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private theorem w781534 (p : ℕ) [Fact (1 < p)] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have w462571 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [w462571, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [w462571, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff] at hl
  exact (ZMod.natCast_eq_zero_iff l p).1 hl

theorem w271300 {p : ℕ} [Fact (1 < p)] (E : Subfield ℂ)
    (hE : ∀ x ∈ w012249 p, x ∈ E) (s : E →+* ℂ) :
    ∃ σ : w012249 p ≃+* w012249 p,
      ∀ x (hx : x ∈ w012249 p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩ := by
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod p)
  have hζ : IsPrimitiveRoot ζ p := w781534 p
  have w130827 : ζ ∈ w012249 p := Subring.subset_closure rfl
  let g : w012249 p →+* ℂ :=
    { toFun := fun x => s ⟨x.1, hE x.1 x.2⟩
      map_one' := map_one s
      map_mul' := fun x y => map_mul s ⟨x.1, hE x.1 x.2⟩ ⟨y.1, hE y.1 y.2⟩
      map_zero' := map_zero s
      map_add' := fun x y => map_add s ⟨x.1, hE x.1 x.2⟩ ⟨y.1, hE y.1 y.2⟩ }
  have hξ : IsPrimitiveRoot (g ⟨ζ, w130827⟩) p := by
    have w745764 : IsPrimitiveRoot (⟨ζ, hE ζ w130827⟩ : E) p :=
      IsPrimitiveRoot.of_map_of_injective (f := E.subtype) hζ Subtype.val_injective
    exact w745764.map_of_injective s.injective
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  obtain ⟨i, -, hi⟩ := hξ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hmem : ∀ x : w012249 p, g x ∈ w012249 p := by
    rintro ⟨x, hx⟩
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [← hk]
      exact pow_mem w130827 k
    | zero => exact (map_zero g).symm ▸ zero_mem _
    | one => exact (map_one g).symm ▸ one_mem _
    | add x y hx hy ihx ihy =>
      exact (map_add g ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem ihx ihy
    | neg x hx ihx => exact (map_neg g ⟨x, hx⟩).symm ▸ neg_mem ihx
    | mul x y hx hy ihx ihy =>
      exact (map_mul g ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem ihx ihy
  let f : w012249 p →+* w012249 p := g.codRestrict _ hmem
  have hinj : Function.Injective f := by
    intro x y hxy
    have h : s ⟨x.1, hE x.1 x.2⟩ = s ⟨y.1, hE y.1 y.2⟩ := congrArg Subtype.val hxy
    have h2 := s.injective h
    exact Subtype.ext (Subtype.mk.inj h2)
  have hsurj : Function.Surjective f := by
    have hle : w012249 p ≤ g.range := by
      refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨⟨ζ, w130827⟩ ^ i, ?_⟩)
      rw [map_pow]
      exact hi
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hle hy
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨RingEquiv.ofBijective f ⟨hinj, hsurj⟩, fun x hx => rfl⟩

end w387988.v752461
