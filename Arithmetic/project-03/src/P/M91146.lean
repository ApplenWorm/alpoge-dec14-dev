import P.M44587

namespace w123946

open Complex w242173 w242173.K
namespace w825139

open w561525 Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

noncomputable def Q (m : ℕ) (β : V n) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : w529675 n m, ex (-2 * sym β (w502884 (up c))) • S (up c) F

theorem w443008 (hm : Even m) (hl : ∀ l, v159054 1 ((m : ℝ) • w502884 l) F = F) {β : V n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = w502884 u) (c c' : (n → ℤ) × (n → ℤ)) :
    ex (-2 * sym β (w502884 (c + (m : ℤ) • c'))) • S (c + (m : ℤ) • c') F =
      ex (-2 * sym β (w502884 c)) • S c F := by
  rw [w193479 hm hl]
  congr 1
  refine w001669 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [w240570, w586524, w668331, w542873, ← w370283, Int.cast_natCast, hu,
    w319795]
  push_cast
  ring

theorem w274201 [NeZero m] (h : w421579 Ω) (hm : Even m) (hF : w750543 Ω 1 F)
    (hl : ∀ l, v159054 1 ((m : ℝ) • w502884 l) F = F) {β : V n} {u : (n → ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = w502884 u) : ∃ c : ℂ, Q m β F = c • v159054 1 β (w385834 Ω) := by
  have h₁ : w750543 Ω 1 (Q m β F) := Finset.sum_induction _ _ (fun _ _ => w750543.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.v159054 h _).smul _).smul _
  have h₂ : ∀ l, v159054 1 (w502884 l) (Q m β F) =
      ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym β (w502884 l)) • Q m β F := by
    intro l
    rw [Q, w760938, ← w900144 (fun c => ex (-2 * sym β (w502884 c)) • S c F) (w443008 hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [w006831, w587992, smul_comm, smul_smul (ex (2 * _)), ← w958366, w240570, w668331]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.v633342 (h₁.v159054 h (-β)) fun l => by
    have e := congrArg (v159054 1 (-β)) (h₂ l)
    rw [w883849, w006831, w006831, w158689, smul_comm, ← inv_smul_eq_iff₀ (w714227 _)] at e
    rw [← e, w883849, add_comm, smul_smul, w129431 (w502884 l), w985354]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (w714227 _), ← w958366]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← w006831, ← hc, w883849, w985354, w728079, add_neg_cancel, w540329]
  simp [w287139]

omit [Fintype n] [DecidableEq n] in
theorem w913576 : Function.Injective (w502884 (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem w143355 {c c' : w529675 n m} {l : (n → ℤ) × (n → ℤ)} (e : up c = up c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end w825139

variable {κ N : ℕ} {σ : RingAut ℂ} {τ : ℂ}
end w123946
