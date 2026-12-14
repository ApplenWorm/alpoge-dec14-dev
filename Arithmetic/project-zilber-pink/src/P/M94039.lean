import P.M71329
import P.M25418
import P.M90223
import P.M63646
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w837530.w740639
open w581521 w581521.w234091 w581521.w234091.v747052 Matrix
open w399838 (w271790 w524132 w265480 w671894)
variable {D D' E E' : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem w451825 (h : w028215 e) (x y : w295602 D.n ℚ) (x' y' : w295602 D'.n ℚ) :
    v780494 e x x' ⬝ᵥ w825663 E.L ℚ *ᵥ v780494 e y y' = x ⬝ᵥ w825663 D.L ℚ *ᵥ y + x' ⬝ᵥ w825663 D'.L ℚ *ᵥ y' := by
  rw [L.w891079, L.w891079, L.w891079, h.1, h.1, w832040, trace, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [diag_apply, w327368, fromBlocks_apply₁₁, fromBlocks_apply₂₂, trace]
theorem v930599 {e' : Fin D.n ⊕ Fin E.n ≃ Fin E'.n} (h : w028215 e) (h' : w028215 e') :
    ∃ U : w508236 E'.n, E'.Sub U ∧ E'.v699124 U 2 ∧ ∀ a b c, v780494 e' a (v780494 e b c) ∈ w398963 U ↔ a = b := by
  obtain ⟨U, m⟩ : ∃ U : w508236 E'.n, ∀ a b c, v780494 e' a (v780494 e b c) ∈ U ↔ a = b :=
    ⟨LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ fun i => e' (.inl i)) (LinearMap.funLeft ℚ ℚ fun i => e' (.inr (e (.inl i)))), fun a b c => by
      simp only [LinearMap.mem_eqLocus, funext_iff, LinearMap.funLeft_apply, v747052.w556606, v747052.w682564]⟩
  have o : ∀ {α : Type} (z : w295602 E'.n α), ∃ a b c, z = v780494 e' a (v780494 e b c) := fun z => by
    obtain ⟨a, y, rfl⟩ := w738141 (e := e') z
    obtain ⟨b, c, rfl⟩ := w738141 (e := e) y
    exact ⟨a, b, c, rfl⟩
  refine ⟨U, fun x p x' p' => ?_, ⟨two_pos, fun z => ?_⟩, fun a b c => ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := o x
    obtain ⟨a', b', c', rfl⟩ := o x'
    rw [h'.1, w560952, h.1, w560952, m, (m _ _ _).1 p, (m _ _ _).1 p']
  · obtain ⟨a, b, c, rfl⟩ := o z
    have k : ∀ a b c, w684624 (v780494 e' a (v780494 e b c)) = v780494 e' (w684624 a) (v780494 e (w684624 b) (w684624 c)) := fun a b c =>
      (w853860 Int.cast).trans (congrArg _ (w853860 Int.cast))
    refine ⟨v780494 e' (a + b) (v780494 e (a + b) (c + c)), by rw [k, m], fun x p => ?_⟩
    obtain ⟨a', b', c', rfl⟩ := o x
    rw [show _ - _ = v780494 e' (w684624 a - w684624 b) (v780494 e (w684624 b - w684624 a) 0) from funext fun i => by
      obtain ⟨j | j, rfl⟩ := e'.surjective i
      · simp [w684624, v747052.w556606]; ring
      · obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [w684624, v747052.w556606, v747052.w682564] <;> ring, w451825 h', w451825 h, (m _ _ _).1 p]
    simp only [sub_dotProduct, zero_dotProduct]
    ring
  · simp only [L.w990276, w853860, m]
    exact ⟨fun k => funext fun i => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_sub]; exact sub_eq_zero.2 (congrFun (k φ) i)), fun k φ => by rw [k]⟩
theorem w251442 {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (h : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : ∀ y ∈ D.X, w343542 α *ᵥ y + 0 ∈ D'.X) :
    w271790 D D' α 0 := by
  refine ⟨h, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, k⟩
  have b : D'.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D'.v804134 0 ≤ ⊥) u), mulVec_zero]
theorem w031092 {R : ℕ} (b : w524132 R) (p : Prop) [Decidable p] : w399838.w123946 R (if p then 1 else 0 : ℚ) := by
  have : 1 ≤ R := le_trans (by decide) b
  split_ifs
  exacts [by simpa using w399838.w060607.w511838 (K := ℚ) (c := 1) (by simpa using this) this, w399838.w060607.w031921 this]
theorem w429480 (y : w295602 D.n ℝ) : w343542 (1 : w427199 D.n ℚ) *ᵥ y + 0 = y := by simp [w343542]
theorem w280084 (h : w028215 e) : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, w271790 E D' α 0 ∧ (∀ R, w524132 R → w399838.w599178 R α) ∧
    ∀ x x', w343542 α *ᵥ v780494 e x x' + 0 = x' := by
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, ∀ i j, α i j = if e (.inr i) = j then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ x x', α *ᵥ v780494 e x x' = x' := fun x x' => funext fun i => by simp [a, mulVec, dotProduct, v747052.w682564]
  have k' : ∀ x x', w343542 α *ᵥ v780494 e x x' + 0 = x' := fun x x' => funext fun i => by
    simp [a, w343542, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ), v747052.w682564]
  refine ⟨α, w251442 (fun x => ext_iff_mulVec.2 fun z => ?_) fun y u => ?_, fun R b i j => a i j ▸ w031092 b _, k'⟩
  · obtain ⟨x, x', rfl⟩ := w738141 (e := e) x
    obtain ⟨z, z', rfl⟩ := w738141 (e := e) z
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, w560952, k, k, k]
  · obtain ⟨x, x', rfl⟩ := w738141 (e := e) y
    rw [k']
    exact ((h.2.1 _ _).1 u).2
open w399838.K
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {F : ℕ → ℕ} (g : w265480 F) {R : ℕ} (b : w524132 R) {κ ι a c d : Type} [Fintype κ] [Fintype ι] [Fintype a] [Fintype c] [Fintype d]
include g b
theorem w427107 (n1 : Fintype.card κ ≤ R) (w570428 : Fintype.card ι ≤ R) (w074350 : Fintype.card a ≤ R) (w809400 : Fintype.card c ≤ R) (w888237 : Fintype.card d ≤ R)
    (α : ι → κ →₀ ℕ) (n : ∀ i k, α i k ≤ R) {H : (κ × d → ℂ) → Prop} {G : (d → ℂ) × (a → ℂ) → Prop} {G' : (d → ℂ) × (c → ℂ) → Prop}
    (h : w671894 R H) (k : w671894 R G) (k' : w671894 R G') : w671894 (F^[40] R) fun z : (ι × a → ℂ) × (c → ℂ) => ∃ (u : κ → ℂ) (v : d → ℂ) (w : a → ℂ),
      H (fun i => u i.1 * v i.2) ∧ G (v, w) ∧ G' (v, z.2) ∧ ∀ i, z.1 i = (∏ k ∈ (α i.1).support, u k ^ α i.1 k) * w i.2 := by
  have := w126738.w601798 v783589.w303121 g b
  have : w219439 (w601798 g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : w219439 (w601798 g b) (Fintype.card ι) 0 := ⟨w570428⟩
  have : w219439 (w601798 g b) (Fintype.card a) 0 := ⟨w074350⟩
  have : w219439 (w601798 g b) (Fintype.card c) 0 := ⟨w809400⟩
  have : w219439 (w601798 g b) (Fintype.card d) 0 := ⟨w888237⟩
  have : ∀ i k, w219439 (w601798 g b) (α i k) 0 := fun i k => ⟨n i k⟩
  have := (w673381.v376620 (s := w601798 g b) h).comp
  have := (w673381.v376620 (s := w601798 g b) k).comp
  have := (w673381.v376620 (s := w601798 g b) k').comp
  exact w946645 (w601798 g b) 40
theorem w623365 (n1 : Fintype.card κ ≤ R) (w809400 : Fintype.card c ≤ R) {G : (κ → ℂ) × (c → ℂ) → Prop} (k : w671894 R G) :
    w671894 (F^[9] R) fun x => ∃ y, G (x, y) := by
  have := w126738.w601798 v783589.w303121 g b
  have : w219439 (w601798 g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : w219439 (w601798 g b) (Fintype.card c) 0 := ⟨w809400⟩
  have := (w673381.v376620 (s := w601798 g b) k).comp
  exact w946645 (w601798 g b) 9
end w837530.w740639
