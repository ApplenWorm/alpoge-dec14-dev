import P.M52004
import P.M62452
import P.M63081
import P.M39144
import P.M44587

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K w123946 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}

theorem w118873 {x : V (Fin g)} : x ∈ w433119 g ↔ ∃ l, x = w502884 l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [w502884]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [w502884]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [w502884]⟩

def w598374 (g : ℕ) : w811617 (Fin g) →+ V (Fin g) := AddMonoidHom.mk' v382633 fun a b => by ext <;> simp [v382633]

theorem w871522 {n : ℕ} {a : w811617 (Fin g)} : n • v382633 a ∈ w433119 g ↔ n • a ∈ w829584 _ := by
  rw [w663529.w495393, ← w118873]
  exact iff_of_eq (congrArg _ (map_nsmul (w598374 g) n a).symm)

theorem w959501 {a : w811617 (Fin g)} : v382633 a ∈ w433119 g ↔ a ∈ w829584 _ := by simpa using w871522 (n := 1)

theorem w084821 {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ w433119 g) : ∃ a, v382633 a = x := by
  obtain ⟨l, hl⟩ := w118873.1 h
  exact w663529.w831424 ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem w681900 {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ w433119 g, U l ∈ w433119 g) :
    ∃ U' : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g), (∀ a, v382633 (U' a) = U (v382633 a)) ∧ ∀ l ∈ w829584 _, U' l ∈ w829584 _ := by
  choose f hf using fun a : w811617 (Fin g) => show ∃ b, w598374 g b = U (w598374 g a) by
    obtain ⟨m, m0, hm⟩ := w663529.w876982 a
    exact w084821 m0 (map_nsmul U m _ ▸ h _ (w871522.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => w663529.w055114 (show w598374 g _ = w598374 g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => w959501.1 ?_⟩
  exact (congrArg (· ∈ w433119 g) (hf l)).mpr (h _ (w959501.2 hl))

open w663529 in
theorem w709260 (h : w421579 Ω) {n : ℕ} (hn : n ≠ 0) {U : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ w829584 _ → U a - a ∈ w829584 _) {a : w811617 (Fin g)} (ha : n • a ∈ w829584 _) :
    w385834 Ω (v382633 (U a)) = w385834 Ω (v382633 a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := w901582 ha hμ
  have := (w603196 h one_ne_zero).w443008 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + w419095 a ((2 * n) • l) = 2 * (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [w419095, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, w561525.w001669 (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), w561525.w287139, one_mul]

end w239205.T
