module
public import P.M48473

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

namespace w169977
variable (L : w169977)

abbrev w375784 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₀)
abbrev w104937 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₁)
abbrev w383603 : Type := (k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))
abbrev w825489 : Type := Fin L.N → L.w104937 × L.w375784

def w060009 : w131897 → L.w383603 := fun ω k => L.X k ω

def w873598 : w131897 → L.w825489 := fun ω j => (L.w007812 j ω, L.w065886 j ω)

theorem w460177 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : w131897 → Γ}
    (h : w369767 E) (f : Γ →+ Δ) (hf : Function.Surjective f) : w369767 fun ω => f (E ω) :=
  w369767.comp h (w904530 f hf)

def w144948 : L.w383603 × L.w375784 × L.w104937 × L.w825489 →+ L.w375784 × L.w104937 × L.w825489 := AddMonoidHom.snd _ _

def toC : L.w383603 × L.w375784 × L.w104937 × L.w825489 →+ L.w825489 :=
  (AddMonoidHom.snd L.w104937 L.w825489).comp ((AddMonoidHom.snd L.w375784 (L.w104937 × L.w825489)).comp L.w144948)

def toX : L.w383603 × L.w375784 × L.w104937 × L.w825489 →+ L.w383603 := AddMonoidHom.fst _ _

theorem w154117 : w369767 (v908891 L.w060009 L.w873598) :=
  w460177 L.w405995 (L.toX.prod L.toC) (by rintro ⟨x, c⟩; exact ⟨(x, 0, 0, c), rfl⟩)

theorem w341011 : w369767 (v908891 L.w060009 L.Z) :=
  w460177 L.w405995 (L.toX.prod ((AddMonoidHom.fst L.w375784 (L.w104937 × L.w825489)).comp L.w144948))
    (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩)

theorem w566750 {j : ℕ} (hj : j < L.N) : w369767 (v908891 (v908891 L.w060009 (L.w065886 j)) (L.w007812 j)) := by
  let toJ : L.w383603 × L.w375784 × L.w104937 × L.w825489 →+ L.w104937 × L.w375784 :=
    (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.w104937 × L.w375784) ⟨j, hj⟩).comp L.toC
  exact w460177 L.w405995 ((L.toX.prod ((AddMonoidHom.snd L.w104937 L.w375784).comp toJ)).prod
    ((AddMonoidHom.fst L.w104937 L.w375784).comp toJ))
    (by rintro ⟨⟨x, z⟩, r⟩; exact ⟨(x, 0, 0, Pi.single ⟨j, hj⟩ (r, z)), by simp [toJ, toC, w144948, toX]⟩)

abbrev v657442 : ℕ := (L.q₀ : ℕ) ^ (2 * L.b - 1)
abbrev w443991 : ℕ := (L.q₀ : ℕ) ^ ((2 * L.b - 1) * L.n)
abbrev w449001 : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)

def ρ : ℤ := ∑ k ∈ Finset.range L.n, (L.v657442 : ℤ) ^ k

theorem w183530 : (L.v657442 : ℤ) ^ L.n = (L.w443991 : ℤ) := by
  simp only [v657442, w443991]
  push_cast
  rw [← pow_mul]

theorem w066397 : L.w449001 = L.w443991 * L.B₀ := by
  simp only [w449001, w443991, B₀]
  rw [← pow_add]
  congr 1
  have h1 := L.w773154
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

theorem w126463 : (L.w449001 : ℤ) = (L.w443991 : ℤ) * (L.B₀ : ℤ) := by
  rw [L.w066397]
  push_cast
  ring

theorem w097601 : L.w443991 ∣ (L.q₀ : ℕ) ^ L.b₁ := by
  apply pow_dvd_pow
  have := L.w137423
  calc (2 * L.b - 1) * L.n ≤ 2 * L.b * L.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ L.b₁ := this

def w937787 (p : ZMod L.w443991 × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : ZMod L.w449001 :=
  ((p.1.val + L.w443991 * p.2.val : ℕ) : ZMod L.w449001)

theorem w870688 (p : ZMod L.w443991 × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : p.1.val + L.w443991 * p.2.val < L.w449001 := by
  rw [L.w066397]
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + L.w443991 * p.2.val < L.w443991 + L.w443991 * p.2.val := by omega
    _ = L.w443991 * (p.2.val + 1) := by ring
    _ ≤ L.w443991 * L.B₀ := Nat.mul_le_mul_left _ h2

theorem w112075 : Function.Injective L.w937787 := by
  intro p p' h
  have w573381 := congrArg ZMod.val h
  simp only [w937787] at w573381
  rw [ZMod.val_natCast_of_lt (L.w870688 p), ZMod.val_natCast_of_lt (L.w870688 p')] at w573381
  have hpos : 0 < L.w443991 := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : p.1.val = p'.1.val := by
    have := congrArg (· % L.w443991) w573381
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
  have h2 : p.2.val = p'.2.val := by
    have := congrArg (· / L.w443991) w573381
    simpa [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (ZMod.val_lt _)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

def w917375 : ZMod L.w443991 × ZMod ((L.q₀ : ℕ) ^ L.b₀) ≃ ZMod L.w449001 :=
  Equiv.ofBijective L.w937787 ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.w112075, by simp [ZMod.card, L.w066397, B₀]⟩)

def w372588 : L.w104937 →+ ZMod L.w443991 :=
  (AddMonoidHom.mulLeft (L.ρ : ZMod L.w443991)).comp (ZMod.castHom L.w097601 (ZMod L.w443991)).toAddMonoidHom

theorem w245355 (r : L.w104937) : L.w372588 r = ((L.ρ * (r.val : ℤ) : ℤ) : ZMod L.w443991) := by
  show (L.ρ : ZMod L.w443991) * (ZMod.castHom L.w097601 (ZMod L.w443991)) r = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem w149837 : IsUnit (L.ρ : ZMod L.w443991) := by
  rcases Nat.eq_zero_or_pos L.n with h | h
  · have h1 : L.w443991 = 1 := by simp [w443991, h]
    haveI : Subsingleton (ZMod     L.w443991) := by rw [h1]; infer_instance
    exact isUnit_of_subsingleton   _
  · obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
    have hρ : (L.ρ : ZMod L.w443991) =
        1 + (L.v657442 : ZMod L.w443991) * ∑ k ∈ Finset.range m, (L.v657442 : ZMod L.w443991) ^ k := by
      simp only [ρ]
      rw [show Finset.range L.n = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
      push_cast
      rw [Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hρ]
    apply IsNilpotent.isUnit_one_add
    refine ⟨L.n, ?_⟩
    have hz : (L.v657442 : ZMod L.w443991) ^ L.n = 0 := by
      have h2 : (L.v657442 : ℕ) ^ L.n = L.w443991 := by simp only [v657442, w443991, ← pow_mul]
      rw [← Nat.cast_pow, h2, ZMod.natCast_self]
    rw [mul_pow, hz, zero_mul]

theorem w508138 : Function.Surjective L.w372588 := by
  intro y
  obtain ⟨u, hu⟩ := L.w149837
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom L.w097601 (ZMod L.w443991)) (↑u⁻¹ * y)
  refine ⟨r, ?_⟩
  have : L.w372588 r = (L.ρ : ZMod L.w443991) * ZMod.castHom L.w097601 (ZMod L.w443991) r := rfl
  rw [this, hr, ← hu]
  simp

def w621005 (r : L.w104937) : L.w375784 := ((L.ρ * (r.val : ℤ) / (L.w443991 : ℤ) : ℤ) : L.w375784)

def w521337 : L.w104937 × L.w375784 ≃ L.w104937 × L.w375784 where
  toFun p := (p.1, p.2 + L.w621005 p.1)
  invFun p := (p.1, p.2 - L.w621005 p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem w331573 (r : L.w104937) (z : L.w375784) : L.w937787 (L.w372588 r, z + L.w621005 r) =
    ((L.ρ * (r.val : ℤ) + (L.v657442 : ℤ) ^ L.n * (z.val : ℤ) : ℤ) : ZMod L.w449001) := by
  set x := L.ρ * (r.val : ℤ) with hx
  have ha : ((L.w372588 r).val : ℤ) = x % L.w443991 := by rw [w245355, ZMod.val_intCast]
  have hc : ((L.w621005 r).val : ℤ) = x / L.w443991 % L.B₀ := by
    rw [w621005, ZMod.val_intCast]
  have hz : (((z + L.w621005 r).val : ℕ) : ℤ) = ((z.val : ℤ) + x / L.w443991) % L.B₀ := by
    rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add, hc]
    show ((z.val : ℤ) + x / L.w443991 % L.B₀) % (L.B₀ : ℤ) = _
    rw [Int.add_emod_emod]
  have hr : L.w937787 (L.w372588 r, z + L.w621005 r) =
      ((((L.w372588 r).val : ℤ) + (L.w443991 : ℤ) * (((z + L.w621005 r).val : ℕ) : ℤ) : ℤ) : ZMod L.w449001) := by
    simp [w937787]
  rw [hr, ha, hz, L.w183530, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨((z.val : ℤ) + x / L.w443991) / L.B₀, ?_⟩
  rw [L.w126463]
  have e1 := Int.emod_add_mul_ediv x (L.w443991 : ℤ)
  have e2 := Int.emod_add_mul_ediv ((z.val : ℤ) + x / L.w443991) (L.B₀ : ℤ)
  linear_combination (-1 : ℤ) * e1 - (L.w443991 : ℤ) * e2

def w687485 : w131897 → (Fin L.N → ZMod L.w449001) :=
  fun ω j => ((L.ρ * w136914 (L.w007812 j) ω + (L.v657442 : ℤ) ^ L.n * w136914 (L.w065886 j) ω : ℤ) : ZMod L.w449001)

theorem w910875 : w704569 L.w687485 L.w873598 := by
  intro ω ω' h
  funext j
  have := congrFun h j
  simp only [w873598, Prod.mk.injEq] at this
  simp only [w687485, w136914, this.1, this.2]

theorem w301595 (hC : w369767 L.w873598) : w369767 L.w687485 := by
  let w593857 := Equiv.piCongrRight fun _ : Fin L.N => L.w521337
  let h2 : L.w825489 →+ (Fin L.N → ZMod L.w443991 × L.w375784) :=
    Pi.addMonoidHom fun j => (L.w372588.prodMap (AddMonoidHom.id L.w375784)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.w104937 × L.w375784) j)
  have w344415 : Function.Surjective h2 := by
    intro d
    refine ⟨fun j => ((L.w508138 (d j).1).choose, (d j).2), ?_⟩
    funext j
    show (L.w372588 (L.w508138 (d j).1).choose, (d j).2) = d j
    rw [(L.w508138 (d j).1).choose_spec]
  let w763165 := Equiv.piCongrRight fun _ : Fin L.N => L.w917375
  have h1 := w063112.w523873 hC w593857
  have h3 := w063112.w523873 (w369767.comp h1 (w904530 h2 w344415)) w763165
  convert h3 using 1
  funext ω j
  change _ = L.w937787 (L.w372588 (L.w007812 j ω), L.w065886 j ω + L.w621005 (L.w007812 j ω))
  rw [L.w331573]
  rfl

def w376745 (x : L.w383603) : ℤ := (∑ k : Fin L.n, (L.s : ℤ) ^ (k : ℕ) * ((x k).val : ℤ)) / (L.q₀ : ℤ) ^ L.n

def w249891 (j : ℕ) : w131897 → ZMod L.w449001 :=
  fun ω => ((L.w376745 (L.w060009 ω) + L.ρ * w136914 (L.w007812 j) ω + (L.v657442 : ℤ) ^ L.n * w136914 (L.w065886 j) ω : ℤ) : ZMod L.w449001)

theorem w787267 : w369767 (fun ω (j : Fin L.N) => L.w249891 j ω) := by
  obtain ⟨-, hC, hi⟩ := w250976.mp L.w154117
  have hT := L.w301595 hC
  have w941877 : Indep L.w687485 L.w060009 := hi.symm.mono L.w910875 fun _ _ h => h
  have := (Indep.w381272 hT w941877 fun x => Equiv.addLeft fun _ : Fin L.N => ((L.w376745 x : ℤ) : ZMod L.w449001)).1
  convert this using 1
  funext ω j
  simp only [w249891, w687485, Equiv.coe_addLeft, Pi.add_apply]
  push_cast
  ring

end w169977
end w883580
