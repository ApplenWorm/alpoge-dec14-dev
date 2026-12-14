module
public import P.M84910

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

def w327977 {w875734 : ℕ} (w255117 : ℕ) (L : w131897 → ZMod w875734) : w131897 → ZMod w255117 := fun ω => ((L ω).val : ZMod w255117)

def w437602 {w875734 : ℕ} (w255117 v : ℕ) [NeZero v] (L : w131897 → ZMod w875734) : w131897 → Fin v :=
  fun ω => ⟨((L ω).val / w255117) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩

theorem w106446 {w875734 : ℕ} [NeZero w875734] (w255117 : ℕ) {x y : ZMod w875734} (h1 : x.val % w255117 = y.val % w255117)
    (h2 : x.val / w255117 = y.val / w255117) : x = y :=
  ZMod.val_injective _ (by rw [← Nat.mod_add_div x.val w255117, ← Nat.mod_add_div y.val w255117, h1, h2])

theorem w698462 {a w255117 v : ℕ} (w004919 : 0 < w255117) (ha : a < w255117 * v) : a / w255117 < v :=
  (Nat.div_lt_iff_lt_mul w004919).2 (by rwa [mul_comm] at ha)

def w979591 {w875734 : ℕ} [NeZero w875734] (w255117 v : ℕ) [NeZero w255117] [NeZero v] (h : w255117 * v = w875734) :
    ZMod w875734 ≃ ZMod w255117 × Fin v :=
  Equiv.ofBijective
    (fun x => ((x.val : ZMod w255117), ⟨(x.val / w255117) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
      have w004919 : 0 < w255117 := Nat.pos_of_ne_zero (NeZero.ne w255117)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have w860464 := congrArg ZMod.val h1
      simp only [ZMod.val_natCast] at w860464
      rw [Nat.mod_eq_of_lt (w698462 w004919 (h ▸ ZMod.val_lt x)),
        Nat.mod_eq_of_lt (w698462 w004919 (h ▸ ZMod.val_lt y))] at h2
      exact w106446 w255117 w860464 h2, by simp [ZMod.card, h]⟩)

theorem w789421 {κ : Type} [Fintype κ] [DecidableEq κ] {w875734 : ℕ} [NeZero w875734] (w255117 v : κ → ℕ)
    [∀ k, NeZero (w255117 k)] [∀ k, NeZero (v k)] (h : ∀ k, w255117 k * v k = w875734) (L : κ → w131897 → ZMod w875734)
    (hL : w369767 fun ω k => L k ω) :
    w369767 fun ω k => (w327977 (w255117 k) (L k) ω, w437602 (w255117 k) (v k) (L k) ω) := by
  exact w063112.w523873 hL (Equiv.piCongrRight fun k => w979591 (w255117 k) (v k) (h k))

theorem w733677 {K : Type} [Field K] (W : w058570 K) (P : ℕ) {w875734 w255117 Ω v : ℕ} [NeZero w255117] [NeZero v]
    (hA : w255117 * v = w875734) (w976298 : Ω ∣ w255117) (w286259 : 0 < Ω) (L : w131897 → ZMod w875734) :
    w851296 W (fun ω => (((w327977 w255117 L ω).val : ZMod P), (w327977 w255117 L ω).val / Ω, w437602 w255117 v L ω)) =
      w851296 W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) := by
  subst hA
  obtain ⟨m, rfl⟩ := w976298
  have hpos : 0 < Ω * m := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (Ω * m * v) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hlt : ∀ ω, (L ω).val / (Ω * m) < v := fun ω => w698462 hpos (ZMod.val_lt _)
  have w157548 : ∀ b : ℕ, b / Ω = b % (Ω * m) / Ω + m * (b / (Ω * m)) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b (Ω * m)]
    rw [show Ω * m * (b / (Ω * m)) = m * (b / (Ω * m)) * Ω by ring, Nat.add_mul_div_right _ _ w286259]
  have hcast : ∀ b : ℕ, (b : ZMod P) = ((b % (Ω * m) : ℕ) : ZMod P) + ((Ω * m : ℕ) : ZMod P) * ((b / (Ω * m) : ℕ) : ZMod P) :=
    fun b => by
      have e := congrArg (Nat.cast : ℕ → ZMod P) (Nat.mod_add_div b (Ω * m))
      push_cast at e ⊢
      linear_combination -e
  apply w715882
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, w327977, w437602, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hD⟩ := h
    have hq : (L ω).val / (Ω * m) = (L ω').val / (Ω * m) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hD]
    refine ⟨?_, by rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hD], by rw [hq]⟩
    have e1 := hcast (L ω).val
    have e2 := hcast (L ω').val
    rw [hq] at e1
    linear_combination e2 - e1 + hP
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, w327977, w437602, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hc, hr⟩ := h
    rw [Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at hr
    refine ⟨by rw [hcast (L ω).val, hcast (L ω').val, hP, hr], by rw [w157548 (L ω).val, w157548 (L ω').val, hc, hr]⟩

theorem w750128 {K : Type} [Field K] (W : w058570 K) (P : ℕ) {w875734 Ω v' : ℕ} [NeZero w875734]
    (hB : w875734 = Ω * v') (L : w131897 → ZMod w875734) :
    w851296 W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) = w851296 W (w497955 P Ω v' L) := by
  subst hB
  have w286259 : 0 < Ω := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have w961853 : 0 < v' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hlt : ∀ ω, (L ω).val / Ω < v' := fun ω => w698462 w286259 (ZMod.val_lt _)
  apply w715882
  · intro ω ω' h
    simp only [w497955, v908891, w398963, w136914, w659160, Prod.mk.injEq, Int.cast_natCast] at h
    simp only [Prod.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    have h2 := congrArg ZMod.val h.2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at h2
    exact h2
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true] at h
    simp only [w497955, v908891, w398963, w136914, w659160, Prod.mk.injEq, Int.cast_natCast]
    exact ⟨h.1, by rw [h.2]⟩

end w883580
