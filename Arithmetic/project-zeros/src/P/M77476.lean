module

public import P.M91504
import P.M42479
import P.M72875
import P.M74183
import P.M59972
import P.M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w219128
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w463828 (E : w541013 L) (r : ℕ) (a : ZMod (E.P ^ r)) (h : ZMod (E.w430760 r)) : ZMod E.top :=
  ((a.val + E.P ^ r * h.val : ℕ) : ZMod E.top)

theorem w715753 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (a : ZMod (E.P ^ r)) (h : ZMod (E.w430760 r)) :
    (w463828 E r a h).val = a.val + E.P ^ r * h.val := by
  have htop : E.P ^ r * E.w430760 r = E.top := by
    simp only [w541013.w430760, w541013.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have ha := ZMod.val_lt a
  have hh := ZMod.val_lt h
  have hlt : a.val + E.P ^ r * h.val < E.top := by
    rw [← htop]
    have : E.P ^ r * h.val + E.P ^ r ≤ E.P ^ r * E.w430760 r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh
    omega
  unfold w463828
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem w824533 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    {a a' : ZMod (E.P ^ r)} {h h' : ZMod (E.w430760 r)} (he : w463828 E r a h = w463828 E r a' h') :
    a = a' ∧ h = h' := by
  have w573381 := congrArg ZMod.val he
  rw [w715753 E hr, w715753 E hr] at w573381
  have w895930 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have h1 : a.val = a'.val := by
    have := congrArg (· % E.P ^ r) w573381
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    exact this
  have h2 : h.val = h'.val := by
    have := congrArg (· / E.P ^ r) w573381
    simp only [Nat.add_mul_div_left _ _ w895930, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem w037968 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (z : ZMod E.top) : ∃ p : ZMod (E.P ^ r) × ZMod (E.w430760 r), w463828 E r p.1 p.2 = z := by
  have htop : E.P ^ r * E.w430760 r = E.top := by
    simp only [w541013.w430760, w541013.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have w895930 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz := ZMod.val_lt z
  have w157548 : z.val / E.P ^ r < E.w430760 r := by
    rw [Nat.div_lt_iff_lt_mul w895930, mul_comm, htop]; exact hz
  refine ⟨(((z.val % E.P ^ r : ℕ) : ZMod (E.P ^ r)), ((z.val / E.P ^ r : ℕ) : ZMod (E.w430760 r))), ?_⟩
  apply ZMod.val_injective
  rw [w715753 E hr, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt w157548,
    Nat.mod_add_div]

theorem w591237 (E : w541013 L) {ν : Type} [Fintype ν] [DecidableEq ν] (r : ℕ) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Ê : ν → w131897 → w778835 E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ] (V : w131897 → Γ)
    (h : w369767 (fun ω => ((fun i => Ê i ω), V ω))) :
    ∃ w220291 : ν → w131897 → w778835 E.w.D E.top, w369767 (fun ω => ((fun i => w220291 i ω), V ω)) ∧ ∀ i, E.v163401 r (w220291 i) = Ê i := by
  classical
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  set w996845 : w131897 → (ν → w778835 E.w.D (E.P ^ r)) × Γ := fun ω => ((fun i => Ê i ω), V ω) with w403388
  obtain ⟨H, hH, hind⟩ := v476373.w161858 (fun _ : Unit => w996845) (fun _ => h.1)
    (ν × E.w.D → ZMod (E.w430760 r))
  have w105903 : w357961.w080701.Indep w996845 H := w357961.w080701.Indep.mono hind (fun ω ω' e => congrFun e ()) (w181844.w656511 H)
  have hU := w181844.w291054 h hH w105903
  have hbij : Function.Bijective (fun p : ((ν → w778835 E.w.D (E.P ^ r)) × Γ) × (ν × E.w.D → ZMod (E.w430760 r)) =>
      (((fun i j => w463828 E r (p.1.1 i j) (p.2 (i, j))) : ν → w778835 E.w.D E.top), p.1.2)) := by
    constructor
    · rintro ⟨⟨a, v⟩, k⟩ ⟨⟨a', v'⟩, k'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      have hij : ∀ i j, a i j = a' i j ∧ k (i, j) = k' (i, j) := fun i j =>
        w824533 E hr (congrFun (congrFun he1 i) j)
      exact Prod.ext (Prod.ext (funext fun i => funext fun j => (hij i j).1) rfl)
        (funext fun p => (hij p.1 p.2).2)
    · rintro ⟨x, v⟩
      refine ⟨⟨⟨fun i j => (w037968 E hr (x i j)).choose.1, v⟩,
        fun p => (w037968 E hr (x p.1 p.2)).choose.2⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      funext i j
      exact (w037968 E hr (x i j)).choose_spec
  refine ⟨fun i ω j => w463828 E r (Ê i ω j) (H ω (i, j)), ?_, fun i => ?_⟩
  · exact w063112.w523873 hU (Equiv.ofBijective _ hbij)
  · funext ω j
    have key : E.v163401 r (fun ω j => w463828 E r (Ê i ω j) (H ω (i, j))) ω j =
        (((w463828 E r (Ê i ω j) (H ω (i, j))).val : ℤ) : ZMod (E.P ^ r)) := by
      simp only [w541013.v163401, w909024, v690086.w178017.w623945, w577046]
    rw [key, w715753 E hr, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]

end w920300.w541013.w219128

end
