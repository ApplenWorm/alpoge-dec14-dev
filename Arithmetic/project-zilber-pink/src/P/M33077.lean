import P.M56617
import P.M13999
import P.M95536
import P.M06092
import P.M56286

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3
set_option pp.maxSteps 90
noncomputable section
namespace w581521.w926680.U
open Matrix Complex
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 toR w238469 w550940 w465531 w814766 w814753)
open W (w093127 w039537 w409063 w225675 v699051)
open w964983 (v376252 v930430)
open w964983.P (w611667)
open R (w258383 w698773)
open H (w109143 w249891 G w146112 w277091 w820551 w425330)
open N (w165337)
open w569026.w725121 (w484330 v905798)
open scoped N.w931005
variable {D : w063846} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y : w295602 D.n ℝ} {𝒥 f : w295602 D.n ℝ → ℂ}
  {Γ : Subgroup (w473129 D.n)} {S : Matrix (w613553 g) (Fin g) ℝ}

theorem w481604 {n : ℕ} (v : w295602 n ℝ) : w039537 1 v = v := (congrArg (· *ᵥ v) L.w261683).trans (one_mulVec v)
theorem w035235 (m : y ∈ D.X) : y ∈ w409063 D (w093127 1) := ⟨m, w481604 y⟩
theorem v994885 {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) (c : ℂ) (n : ℕ) : ‖c‖ * ‖v‖ ^ n ≤ ‖fun i => c * v i ^ n‖ := by
  obtain ⟨i, h⟩ := Finite.exists_max fun i => ‖v i‖
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [norm_mul, norm_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem w917971 {l : w427199 D.n ℚ} {B' : ℕ} (h : w775528 D l r τ B q) (a : B ≤ B') : w775528 D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, w569026.w708367.w278755 h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.w481399.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.w033404 y m v e).imp_right fun b z => (b z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (w569026.w708367.w842308 m.1 v))⟩
theorem w767663 {Γ' : Subgroup (w473129 D.n)} {Y' : ℕ} (L : w816164 D Γ Y) (L' : w816164 D Γ' Y') : w816164 D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem w441847 (w925231 : w810138.w006228) (w293067 : w810138.w883958) : w810138.w089537 := w810138.w478083 w925231 w293067 w810138.w039942
theorem w822764 (up : w662510) (s : v699051 D) (h : w775528 D 1 r τ B q) {N : ℕ} (n : 0 < N) : ∃ Γ Y, w816164 D Γ Y ∧ ∀ γ ∈ Γ, ∃ δ : w810138.w467740 g,
    w810138.w217070 N δ.1 1 ∧ ∀ y ∈ D.X, τ (v089970 γ y) = w810138.v089970 δ.1 (τ y) := by
  obtain ⟨c, up⟩ := up D.n g q
  have l : B ≤ B + (w825663 D.L ℤ).det.natAbs := Nat.le_add_right _ _
  exact (up D 1 r τ (B + (w825663 D.L ℤ).det.natAbs) le_rfl s ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (Nat.le_add_left _ _))) (w917971 h l) rfl N n).imp fun _ a => ⟨_, a⟩

variable (h : w775528 D 1 r τ B q)
include h
theorem w114934 (m : y ∈ D.X) : τ y ∈ w499241 g := R.v458770 h (w035235 m)
variable (w456816 : w385834 D 1 τ p b 𝒥)
include w456816
theorem w543708 {u : w300491 g → ℂ} (a : w810138.w131941 u) : D.w750543 fun y => u (τ y) := by
  choose f f1 f2 using w456816.w499379.2
  choose φ p1 p2 using f1
  have e : ∀ y ∈ D.X, τ y = of fun i j => φ i j (D.co D.y₀ y) := fun y m => Matrix.ext fun i j => (f2 i j y (w035235 m)).trans (p2 i j y m)
  exact ⟨_, DifferentiableOn.comp a (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (p1 i))
    (Set.forall_mem_image.2 fun y m => Set.mem_of_eq_of_mem (e y m).symm (w114934 h m)), fun y m => congrArg u (e y m)⟩

end w581521.w926680.U
