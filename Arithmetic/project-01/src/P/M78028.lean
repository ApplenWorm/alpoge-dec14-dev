module
public import P.M78228
public import P.M28587

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w398124.w925134 {M : ℕ} (Γ : w398124 g M) : Equiv.Perm (w935068 g M) ×
    (w935068 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.w270132 : ZMod (8 * M ^ 2)),
    (Γ.w118836 : ZMod (8 * M ^ 2)))

private theorem w686993 (M : ℕ) : w794249 M ≠ 0 := exp_ne_zero _

private theorem w930359 {M : ℕ} (hM : 0 < M) : w794249 M ^ (8 * M ^ 2) = 1 := by
  have hN : ((8 * M ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 8 * M ^ 2 ≠ 0)
  rw [w794249, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem w415981 {M : ℕ} (hM : 0 < M) {n m : ℕ}
    (h : (n : ZMod (8 * M ^ 2)) = m) : w794249 M ^ n = w794249 M ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n (8 * M ^ 2), ← Nat.div_add_mod m (8 * M ^ 2), pow_add, pow_add,
    pow_mul (w794249 M) (8 * M ^ 2), pow_mul (w794249 M) (8 * M ^ 2), w930359 hM, one_pow, one_pow, h]

private theorem w102780 {M n : ℕ} {F G : w034115 g}
    (h : w794249 M ^ n • F = w794249 M ^ n • G) : F = G := by
  have hc : w794249 M ^ n ≠ 0 := pow_ne_zero n (w686993 M)
  have h' := congrArg (fun H : w034115 g => (w794249 M ^ n)⁻¹ • H) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'

private theorem w323248 {M : ℕ} (hM : 0 < M) {Γ Γ' : w398124 g M}
    (h : Γ.w925134 = Γ'.w925134) (b : w935068 g M) :
    Γ.v576004 (w252331 M b) = Γ'.v576004 (w252331 M b) := by
  have w063764 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have w354342 : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  set a := Γ.perm.symm b
  have h1 := Γ.w327721 a
  have h2 := Γ'.w327721 a
  have hb : Γ.perm a = b := Γ.perm.apply_symm_apply b
  have hb' : Γ'.perm a = b := w063764 ▸ hb
  rw [hb] at h1
  rw [hb', ← w415981 hM (w354342 a)] at h2
  exact w102780 (h1.symm.trans h2)

private theorem w018483 {M : ℕ} (hM : 0 < M) {Γ Γ' : w398124 g M}
    (h : Γ.w925134 = Γ'.w925134) (E : Fin g → w935068 g M) :
    Γ.v576004 (w829896 M E) = Γ'.v576004 (w829896 M E) := by
  have w063764 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have w354342 : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  have w564680 : (Γ.w270132 : ZMod (8 * M ^ 2)) = Γ'.w270132 := congrArg (fun k => k.2.2.1) h
  set E' := Γ.perm.symm ∘ E
  have h1 := Γ.w297639 E'
  have h2 := Γ'.w297639 E'
  have hb : Γ.perm ∘ E' = E := funext fun j => Γ.perm.apply_symm_apply (E j)
  have hb' : Γ'.perm ∘ E' = E := w063764 ▸ hb
  have hsum : ((Γ.w270132 + ∑ i, Γ.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) =
      ((Γ'.w270132 + ∑ i, Γ'.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rw [w564680]
    simp only [w354342]
  rw [hb] at h1
  rw [hb', ← w415981 hM hsum] at h2
  exact w102780 (h1.symm.trans h2)

theorem w398124.w156449 {M : ℕ} (hM : 0 < M) {Γ Γ' : w398124 g M}
    (h : Γ.w925134 = Γ'.w925134) {F : w034115 g} (hF : F ∈ w666587 g M) : Γ.v576004 F = Γ'.v576004 F := by
  have hvol : (Γ.w118836 : ZMod (8 * M ^ 2)) = Γ'.w118836 := congrArg (fun k => k.2.2.2) h
  refine w912193 (p := fun F => Γ.v576004 F = Γ'.v576004 F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · rw [AlgHom.commutes, AlgHom.commutes]
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (w034115 g), AlgHom.commutes, AlgHom.commutes]
  · exact w323248 hM h
  · exact w018483 hM h
  · intro F G _ _ hF hG
    simp only [map_add, hF, hG]
  · intro F G _ _ hF hG
    simp only [map_mul, hF, hG]
  · intro F _ hF f i
    set v := Function.update (fun s => w252331 M (f s)) i F
    have w573381 : (fun s => Γ.v576004 (v s)) = fun s => Γ'.v576004 (v s) := by
      funext s
      rcases eq_or_ne s i with rfl | hs
      · simp only [v, Function.update_self, hF]
      · simp only [v, Function.update_of_ne hs]
        exact w323248 hM h (f s)
    have h1 := Γ.w531052 v
    have h2 := Γ'.w531052 v
    rw [w573381, h2, w415981 hM hvol] at h1
    exact w102780 h1.symm

end w439130.w611278
