module

public import P.M61046
public import P.M50049
public import P.M79874
public import P.M42304
public import P.M12837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845.w304262
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w047857

section w897473
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K} [DecidableEq K]

theorem w874057 (γ : GL (Fin 2) K) (z : M.F) : (w628217.w220534 Λ z).w091073 γ = w628217.w220534 Λ z := by
  apply w560912.ext
  funext a
  simp only [w628217.w091073, w628217.w220534, w560912.w040377]
  exact w775528.ext fun s => rfl

theorem w992745 (γ : GL (Fin 2) K) (z : M.F) (ξ : w628217 Λ M) :
    w530770 (w628217.w220534 Λ z) (ξ.w091073 γ) = w530770 (w628217.w220534 Λ z) ξ := by
  have h := (w628217.w870212 (w628217.w220534 Λ z) ξ OnePoint.infty z γ).1
  rwa [w874057] at h

theorem w824871 (γ : GL (Fin 2) K) (ξ : w628217 Λ M) : w225675 (ξ.w091073 γ) ^ 2 = w225675 ξ ^ 2 := by
  rw [← w903466.w206583, ← w903466.w206583]
  exact (w628217.w870212 ξ ξ OnePoint.infty 0 γ).1

theorem w769490 (γ : GL (Fin 2) K) (ξ : w628217 Λ M) : (ξ.w091073 γ).v593690 = ξ.v593690 :=
  (w628217.w870212 ξ ξ OnePoint.infty 0 γ).2.1

theorem w332658 (γ : GL (Fin 2) K) (ξ : w628217 Λ M) (s : OnePoint K) (z : M.F) :
    w628217.v748064 s z (ξ.w091073 γ) = w628217.v748064 (γ • s) z ξ :=
  (w628217.w870212 ξ ξ s z γ).2.2

end w897473

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

theorem w995781 (w : ℤ) : v617641.v749107 p (some w) = ((w : w702044 p) : OnePoint (w702044 p)) := by
  simp [v617641.v749107, v617641.v500975, v343061]

theorem w183688 : v617641.v749107 p none = (OnePoint.infty : OnePoint (w702044 p)) := by
  simp [v617641.v749107, v617641.v500975, v343061]

theorem w878039 (v : w702044 p) :
    ((w068121 v : GL (Fin 2) (w702044 p)) : Matrix (Fin 2) (Fin 2) (w702044 p)) = !![1, v; 0, 1] := rfl

open Classical in
theorem w385807 (v : w702044 p) : w068121 v • (OnePoint.infty : OnePoint (w702044 p)) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff, w878039]
  simp

open Classical in
theorem w171957 (v₀ w : ℤ) :
    w068121 (-(v₀ : w702044 p)) • v617641.v749107 p (some w) = v617641.v749107 p (some (w - v₀)) := by
  rw [w995781, w995781, OnePoint.smul_some_eq_ite, w878039]
  simp [sub_eq_add_neg]

open Classical in
theorem w166335 (v₀ : ℤ) (v : v617641) :
    w068121 (-(v₀ : w702044 p)) • v617641.v749107 p v = v617641.v749107 p (v.map (· - v₀)) := by
  cases v with
  | none => simp only [Option.map_none]; rw [w183688]; exact w385807 _
  | some w => exact w171957 v₀ w

theorem w503902 (a : w228079 r) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (v₀ w : ℤ) :
    w085783 S n a (fun ω => w786356 (v₀ : ZMod (p ^ n)) (Z ω)) (w - v₀) = w085783 S n a Z w := by
  unfold w085783
  congr 1
  funext ω
  simp only [w786356, Matrix.mulVec_mulVec, w700195]
  congr 2
  push_cast
  ring

theorem w986575 {a : w228079 r} (ha : w192414 n a) (w741467 : w518834 p a) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (s : ZMod (p ^ n)) : w541456 S n a (fun ω => w786356 s (Z ω)) = w541456 S n a Z := by
  unfold w541456
  exact w732523 S (fun i => ha (Fin.rev i)) (w137077.w180297 w741467) (w747695 r s).1
    (fun i => by rw [(w747695 r s).2 i]; exact isUnit_one) w512847

theorem w513023 {a : w228079 r} (ha : w192414 n a) (w741467 : w518834 p a) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (v₀ : ℤ) (v : v617641) :
    w497057 S n a Z v = w497057 S n a (fun ω => w786356 (v₀ : ZMod (p ^ n)) (Z ω)) (v.map (· - v₀)) := by
  cases v with
  | none => exact (w986575 S ha w741467 w512847 _).symm
  | some w => exact (w503902 S a Z v₀ w).symm

omit [Fact p.Prime] [W.IsDense] in
theorem w879104 {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (k : ℕ) : w883580.w849085 n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

theorem w100935 (hW : w883580.w356041) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p) :
    w192414 n (v993865 r n (w868153 U)) := fun _ =>
  w879104 (w883580.Cone.w307353.w383446 hW hUo.measurableSet hUI le_rfl) _

omit [Fact p.Prime] [W.IsDense] in
theorem w696892 (γ : ℝ → ℝ≥0) : w518834 p (v993865 r n γ) := by
  intro i j μ _
  simp only [v993865, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

end w920300.w047857.w365845.w304262

namespace w920300.w047857.w365845
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

open Classical in
theorem w227960 (hW : w883580.w356041) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ v383305 p)
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 n c)
    {η : w250134 p W.M} (hη : w769085 S n U (fun ω => w786356 (v₀ : ZMod (p ^ n)) (Z ω)) 0 c η) :
    w769085 S n U Z v₀ c (w628217.w091073 (w068121 (-(v₀ : w702044 p))) η) := by
  have w251034 : ∀ y : Fin (r + 1) → ℕ → ℝ≥0, w228431 n y → w192414 n (w908345 y U) := fun y hy => w925054.w786595 hy hU.measurableSet hUI
  have hUT : w192414 n (v993865 r n (w868153 U)) := w304262.w100935 hW hU hUI
  refine
    { w361703 := ?_, fix := ?_, pos := ?_, neg := ?_, w803044 := ?_, con := ?_, fib := ?_, dg := ?_,
      w459321 := ?_, w171322 := ?_, gen := ?_, w899386 := ?_, w404222 := ?_ }
  · unfold w628217.w106031
    rw [w304262.w769490]
    exact hη.w361703
  · intro s g hg
    rw [w628217.w154097]
    refine hη.fix _ g ?_
    change (fun ω => w786356 (v₀ : ZMod (p ^ n)) (w205776 g Z ω)) = _
    rw [hg]
  · intro u hu
    rw [w304262.w992745]
    exact hη.pos u hu
  · intro B
    rw [w304262.w992745]
    exact hη.neg B
  · rw [w304262.w824871]
    exact hη.w803044
  · intro y hy hg
    rw [w304262.w332658, w304262.w171957, ← w304262.w503902 S (w908345 y U) Z v₀ v₀, sub_self]
    exact hη.con y hy hg
  · intro hg
    rw [w628217.w154097, w304262.w171957, ← w304262.w503902 S (w908345 c U) Z v₀ v₀, sub_self]
    exact hη.fib hg
  · intro hf
    unfold w628217.v201174
    rw [w304262.w769490]
    exact hη.dg hf
  · intro hf x hx
    rw [w304262.w332658, w304262.w385807,
      ← w304262.w986575 S hUT (w304262.w696892 _) w512847 (v₀ : ZMod (p ^ n))]
    exact hη.w459321 hf x hx
  · intro hf y hy hfy hg
    rw [w304262.w332658, w304262.w385807,
      ← w304262.w986575 S (w251034 y hy) hfy w512847 (v₀ : ZMod (p ^ n))]
    exact hη.w171322 hf y hy hfy hg
  · intro hf y hy hfy v
    rw [w304262.w992745, w304262.w513023 S (w251034 y hy) hfy w512847 v₀ v]
    exact hη.gen hf y hy hfy _
  · intro hi v
    rw [w628217.w154097, w304262.w166335, w304262.w513023 S (w251034 c hc) hi.1 w512847 v₀ v]
    exact hη.w899386 hi _
  · intro hi w y hy hg
    rw [w304262.w332658, w304262.w171957, ← w304262.w503902 S (w908345 y U) Z v₀ w]
    exact hη.w404222 hi _ y hy hg

end w920300.w047857.w365845

