import P.M46262
import P.M10022
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L]

theorem w239502 {σ : Type} {T : σ → L} {N : ℕ} (hN : 0 < N) {a : L} (h : (N : L) * a ∈ w455416 T) : a ∈ w377109 T := by
  have w314287 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : a = (((N : ℚ)⁻¹ : ℚ) : L) * (N * a) := by push_cast; field_simp
  rw [this]
  exact mul_mem (w250134.w058158 T _) (w250134.w727165 h)

theorem w892296 (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : w364621 w (finSuccEquiv n i) = w i := by simp [w364621]

theorem w310941.mono {I : v167553 g M m} {c₀ : w529675 g M} {T : Fin (n + 1) → L} {ξ : Fin m → L} {Y Y' : ℕ}
    {J : MvPolynomial (Fin (n + 1)) ℤ} {S : Set (w355979 g n m)} {Γ : Subgroup (w467740 (g + g))} {ρ : Bool → Γ →* w467740 g}
    (h : w310941 I c₀ T ξ Y J S Γ ρ) (hY : Y ≤ Y') : w310941 I c₀ T ξ Y' J S Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  exact { h with
    size := ⟨h.size.1.trans hR, h.size.2.trans (Real.exp_le_exp.2 hR)⟩
    deg := h.deg.trans hY
    w312549 := fun w => let ⟨A, a, b⟩ := h.w312549 w; ⟨A, a.trans hR, b⟩ }

def v233583 (l : ℕ) (c₀ : w529675 g M) (q : v996760 (g + g) (Fin m)) : (Fin m → ℂ) × (v574918 g → ℂ) × (v574918 g → ℂ) :=
  (q.2, v482476 l c₀ (v379739 q), v482476 l c₀ (v405800 q))

variable (G : v893965 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def v893965.x (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
def v893965.a (a : v574918 g) : G.K T ξ := ⟨G.U a, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨a, rfl⟩))⟩
def v893965.b (a : v574918 g) : G.K T ξ := ⟨G.U' a, IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)⟩

theorem w344230 {c₀ : w529675 g M} {l : ℕ} {σ σ' : L ≃ₐ[v436134 T] L} {p p' : w355979 g n m}
    (h : w484119 G c₀ l T ξ (fun a => G.j (σ a)) p) (h' : w484119 G c₀ l T ξ (fun a => G.j (σ' a)) p') :
    v163401 (G.K T ξ) σ = v163401 (G.K T ξ) σ' ↔ v233583 l c₀ p.2 = v233583 l c₀ p'.2 := by
  constructor
  · intro e
    have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · exact (h.2.1 i).trans ((e' (G.x T ξ i)).trans (h'.2.1 i).symm)
    · exact (h.2.2.2 a).1.symm.trans ((e' (G.a T ξ a)).trans (h'.2.2.2 a).1)
    · exact (h.2.2.2 a).2.symm.trans ((e' (G.b T ξ a)).trans (h'.2.2.2 a).2)
  · intro e
    refine IntermediateField.adjoin_algHom_ext (v436134 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · exact (h.2.1 i).symm.trans ((congrFun (congrArg (·.1) e) i).trans (h'.2.1 i))
    · exact (h.2.2.1 k).trans (h'.2.2.1 k).symm
    · exact (h.2.2.2 a).1.trans ((congrFun (congrArg (·.2.1) e) a).trans (h'.2.2.2 a).1.symm)
    · exact (h.2.2.2 a).2.trans ((congrFun (congrArg (·.2.2) e) a).trans (h'.2.2.2 a).2.symm)
end

theorem w748833 (hA : w550012) {g M : ℕ} (lv : v080436 g M) {c₀ : w529675 g M} {γ : w467740 g} (hγ : γ ∈ w006465 g M ∧ w217070 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) {τ τ' : w300491 g} (h : τ ∈ w499241 g) (h0 : w814753 M τ c₀ ≠ 0) (h' : τ' ∈ w499241 g) (w918091 : w814753 M τ' c₀ ≠ 0)
    (e : v482476 l c₀ τ = v482476 l c₀ τ') : v482476 l c₀ (v089970 γ.1 τ) = v482476 l c₀ (v089970 γ.1 τ') := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ hγ.1 hγ.2
  funext b
  have hb : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := ((hk τ h h0).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := ((hk τ' h' w918091).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [hb] at a1 a2
  rw [e, a2] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

theorem w871586 {g : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* w467740 g) (N : ℕ) (hN : 0 < N) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ j, w217070 N (ρ j h).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let f : Bool → Γ →* v460876 g (ZMod N) := fun j =>
    (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp ((symplecticGroup (Fin g) ℤ).subtype.comp (ρ j))
  let ψ := (Pi.monoidHom f).toHomUnits
  refine ⟨ψ.ker, inferInstance, inferInstance, fun h hh j a b => ?_⟩
  have e : f j h = 1 := congrFun (congrArg Units.val (MonoidHom.mem_ker.1 hh)) j
  have e2 : (((ρ j h).1 a b : ℤ) : ZMod N) = (1 : v460876 g (ZMod N)) a b := congrFun (congrFun e a) b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, e2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem w377019 {d : Type} (r : ℝ) (y : d → ℂ) : w849500 r y (fun _ => 1) ∧ w383030 (fun _ => 1) 0 := by
  refine ⟨⟨analyticOnNhd_const, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C _, fun u _ => by simp⟩,
    1, one_ne_zero, ?_⟩
  simp only [ex, Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, div_one]
  exact tendsto_const_nhds

theorem w238551 {X K e c w219439 : ℕ} (hX : 2 ≤ X) (h : (w219439 : ℝ) ≤ Real.exp ((((X ^ (e + 1) : ℕ) : ℝ) + K) ^ c)) :
    w219439 ≤ 2 ^ (X + K) ^ ((e + 1) * c + 1) := by
  have a : X ^ (e + 1) + K ≤ (X + K) ^ (e + 1) :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow (by omega) K) _) (pow_add_pow_le (by omega) (by omega) (by omega))
  have b : 2 * (X ^ (e + 1) + K) ^ c ≤ (X + K) ^ ((e + 1) * c + 1) := by
    rw [pow_succ' (X + K), pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) b)
  have d : Real.exp (((X ^ (e + 1) + K) ^ c : ℕ) : ℝ) ≤ 4 ^ (X ^ (e + 1) + K) ^ c := by
    rw [← mul_one ((_ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have : (w219439 : ℝ) ≤ 2 ^ (2 * (X ^ (e + 1) + K) ^ c) := by
    rw [pow_mul]
    refine h.trans (le_trans (le_of_eq ?_) (d.trans (le_of_eq (by norm_num))))
    push_cast; rfl
  exact_mod_cast this
end w810138.w527224
