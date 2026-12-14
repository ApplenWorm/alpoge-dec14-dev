import P.M92506
import P.M27904
import P.M47248

open Module Matrix w242173.K w123946 w892023
open w217432 hiding w340002
open w268597 (w340002)
open scoped InnerProductSpace
noncomputable section
namespace w357067

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w870640} [NumberField M] {e : w340002 →+* ℂ} {ε : ℚ → w340002}
section
variable (q : n ≃ n')

def w830936 (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def w039537 : w811617 n' →ₗ[ℚ] w811617 n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem w068094 (a : V n) : w830936 q (w830936 q.symm a) = a := by ext <;> simp [w830936]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem w536091 (a : w811617 n) : w039537 q (w039537 q.symm a) = a := by ext <;> simp [w039537]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem w343051 {a : w811617 n'} (h : a ∈ w829584 n') : w039537 q a ∈ w829584 n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem w609143 (a b : V n') : sym (w830936 q a) (w830936 q b) = sym a b := by
  simp only [sym, w830936, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem w037596 (a b : w811617 n') : w419095 (w039537 q a) (w039537 q b) = w419095 a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem w498572 (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem w950285 (Ω : Matrix n' n' ℂ) (a : V n') : w443008 (Ω.submatrix q q) (w830936 q a) = w443008 Ω a ∘ q :=
  congrArg (· + w040329 a.2 ∘ q) (w498572 q Ω (w040329 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem w078835 (Ω : Matrix n' n' ℂ) (a : V n') :
    w040329 (w830936 q a).1 ⬝ᵥ w443008 (Ω.submatrix q q) (w830936 q a) = w040329 a.1 ⬝ᵥ w443008 Ω a := by
  rw [w950285]
  exact comp_equiv_dotProduct_comp_equiv (w040329 a.1) (w443008 Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem w978671 (Ω : Matrix n' n' ℂ) (a : V n') : w385834 (Ω.submatrix q q) (w830936 q a) = w385834 Ω a := by
  rw [w385834, w385834, w078835, w950285]
  congr 1
  unfold w242173.K.v384309
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg ex ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (w443008 Ω a ∘ q)) (w498572 q Ω fun i => (l i : ℂ))

theorem w412487 (h : w421579 Ω') : w421579 (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem w886661 {F : V n' → ℂ} (h : w380327 Ω' (w829584 n') F) :
    w380327 (Ω'.submatrix q q) (w829584 n) fun a => F (w830936 q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = w830936 q x := ⟨_, (w068094 q a).symm⟩
    have := w068094 q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, w078835, f2]
    rw [w950285]
    congr 2
    funext i
    simp
  · refine (s _ (w343051 q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (w830936 q.symm a)
    simp only [v159054, Pi.smul_apply] at this ⊢
    rw [← this, ← w609143 q.symm]
    rfl

end

theorem w395414 (h : w421579 Ω) (σ : RingAut ℂ) : ∃ Ω' F, w421579 Ω' ∧ w380327 Ω' (w829584 n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : w811617 n →ₗ[ℚ] w811617 n, (∀ l ∈ w829584 n, U l ∈ w829584 n) ∧ ∀ a, N • a ∈ w829584 n →
      σ (w385834 Ω (v382633 a)) = F (v382633 (U a)) ∧
        ∀ b, N • b ∈ w829584 n → σ (ex (w419095 a b : ℚ)) = ex (w419095 (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ := w892023.J.w354863 (w412487 q.symm h) σ
  refine ⟨_, _, w412487 q s, w886661 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, w780697⟩ := k N hN
  have m : ∀ a, N • a ∈ w829584 n → N • w039537 q.symm a ∈ w829584 _ := fun a ha => by
    rw [← map_nsmul]
    exact w343051 _ ha
  refine ⟨w039537 q ∘ₗ U ∘ₗ w039537 q.symm, fun l hl => w343051 _ (u1 _ (w343051 _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← w978671 q.symm]
    refine (w780697 _ (m a ha)).1.trans (congrArg F ?_)
    exact (w068094 q.symm _).symm
  · rw [← w037596 q.symm, (w780697 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, w037596]

theorem w667691 {c : ℂ} {θ : w811617 n → w340002} {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)}
    (h : w558391 e Ω c ε θ) (k : w892023.Lw ε θ Φ)
    (u : ∃ m, ∀ g : v419327 M, w788031 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    w294945 ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (w335630 h 0).choose_spec
  refine ⟨fun r hr => w702885.v074346 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.w456816] using w603196 h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable w340002 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ w340002).trans (by simp))
  obtain ⟨σ, hσ⟩ := w240783 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, w207706⟩ := w395414 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [v159054, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (w207706 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.w456816, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end w357067

end
