import P.M98976
import P.M89297
import P.M66894
import P.M64859
import P.M74768
import P.M83603
import P.M04784
import P.M57335
import P.M83169

set_option linter.unusedSectionVars false
namespace w357067.w173335

open w217432 v790910 w123946 w892023 w242173.K Matrix w357067.K
variable {g : ℕ} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {L : w870640} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : w811617 (Fin g) → w340002} {Φ : w696799 L (Fin g)}

noncomputable def w086616 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => w443008 Ω (w502884 l)) fun l l' => by rw [w561525.w240570, w479325]).range

theorem w038077 (h : w558391 e Ω c ε θ) (a : w811617 (Fin g)) (b : w529675 (Fin g) 4) :
    w242173.K.v821038 4 Ω (v382633 a) b = c * e (w972854 4 ε θ a b) := by
  rw [← w239205.T.w407663.w689758, w972854, w972854, map_mul, h.ex, h.w456816, mul_left_comm]

theorem w963072 (h : w558391 e Ω c ε θ) (a : w811617 (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    w619250 4 Ω (w443008 Ω (v382633 a)) = t • fun b => e (w972854 4 ε θ a b) := by
  have k := h.sg.w176660 4 (v382633 a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (w384488 _)) fun z : c = 0 => h.sg.w937067 (m := 4) (by decide)
    four_ne_zero (v382633 a) (funext fun b => by rw [w038077 h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (w384488 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_) (mul_smul _ _ _).symm)⟩
  exact funext (w038077 h a)

theorem w457611 (h : w421579 Ω) (z : Fin g → ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ w086616 Ω) :
    ∃ a, w443008 Ω (v382633 a) = z := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := w663529.w831424 (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem tor (h : w558391 e Ω c ε θ) : v261831 e (w086616 Ω) (w619250 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.w867373
  obtain ⟨Λ, m, k⟩ := w239205.T.w532184 h.sg
  obtain rfl : Λ = w086616 Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((w086616 Ω).comap (P : V (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.w729444, k.w115587, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := w457611 h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := w963072 h a
  exact ⟨t, _, ht⟩

theorem w493826 (h : w558391 e Ω c ε θ) (co : v405338 ε θ Φ) :
    ∃ (A : w589644 L) (d u : _) (π : w811617 (Fin g) ⧸ w829584 (Fin g) →+ w207321 A),
      w874003 e A d (w086616 Ω) (w619250 4 Ω) u ∧ (∀ a : w811617 (Fin g), w300491.map A e rfl (π a) = u (w443008 Ω (v382633 a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.w867373
  refine w864067 (tor h) (.mk' (fun a => w443008 Ω (v382633 a)) fun a b => by
    rw [← w479325]
    refine congrArg (w443008 Ω) ?_
    ext <;> simp [w123946.v382633]) (fun a => ?_) (w457611 h.sg) w663529.w876982 Φ fun τ σ s a a' q => ?_
  · refine (exists_congr fun l => ?_).trans w663529.w495393.symm
    change w443008 Ω _ = w443008 Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := w963072 h a
    obtain ⟨t', t0, ht'⟩ := w963072 h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (w619250 4 Ω (w443008 Ω (v382633 a)) b) = _ * w619250 4 Ω (w443008 Ω (v382633 a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end w357067.w173335
