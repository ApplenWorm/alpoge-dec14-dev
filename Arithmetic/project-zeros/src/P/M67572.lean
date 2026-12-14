module

public import P.M20808

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.v493898.w827452.w114381

def v769418 (q m : ℕ) (p : ZMod q × ZMod m) : ZMod (q * m) := ((p.1.val + q * p.2.val : ℕ) : ZMod (q * m))

theorem w799119 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) : p.1.val + q * p.2.val < q * m := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  have h3 : p.2.val + 1 ≤ m := h2
  nlinarith

theorem w233953 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    (v769418 q m p).val = p.1.val + q * p.2.val :=
  ZMod.val_natCast_of_lt (w799119 q m p)

theorem w823022 (q m : ℕ) [NeZero q] [NeZero m] : Function.Bijective (v769418 q m) := by
  have hinj : Function.Injective (v769418 q m) := by
    intro p p' h
    have w573381 := congrArg ZMod.val h
    rw [w233953, w233953] at w573381
    have hq : 0 < q := NeZero.pos q
    have h1 : p.1.val = p'.1.val := by
      have := congrArg (· % q) w573381
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : p.2.val = p'.2.val := by
      have := congrArg (· / q) w573381
      rwa [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add, zero_add] at this
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

theorem w668486 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    ((((v769418 q m p).val / q : ℕ)) : ZMod m) = p.2 := by
  rw [w233953, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
    ZMod.natCast_zmod_val]

theorem w804186 {N : ℕ} {k : Type} [Fintype k] (g z e u Q : k → ℤ) (E : k → ZMod N)
    (hE : ∀ l, ((e l : ℤ) : ZMod N) = E l) (hz : ∀ l, z l = e l + N * Q l) (q t : ℤ) :
    ((∑ l, g l * (z l + q * u l) - t : ℤ) : ZMod N) =
      ∑ l, (g l : ZMod N) * E l + ((∑ l, g l * (q * u l) - t : ℤ) : ZMod N) := by
  simp only [hz, ← hE]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  ring

open MeasureTheory w357961.w080701 in
theorem w775159 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

open MeasureTheory w357961.w080701 in
theorem w891172 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

open MeasureTheory w357961.w080701 in
theorem w820180 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold v780494
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end w920300.v493898.w827452.w114381
