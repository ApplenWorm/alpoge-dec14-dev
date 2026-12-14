module
public import P.M61046
public import P.M92525
public import P.M69342
public import P.M85129
public import P.M05742
public import P.M79874
public import P.M50049
public import P.M42304
public import P.M01645
public import P.M77331
public import P.M63296
public import P.M50574
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import P.M12329
import P.M93186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857

namespace w851491

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

omit [W.IsDense] in
theorem w995781 (v : ℤ) : v617641.v749107 p (some v) = ((v : w702044 p) : OnePoint (w702044 p)) := by
  show ((algebraMap (ZMod p) (w702044 p) (v : ZMod p) : w702044 p) : OnePoint (w702044 p)) = _
  rw [map_intCast]

omit [W.IsDense] in
theorem w183688 : v617641.v749107 p none = (OnePoint.infty : OnePoint (w702044 p)) := rfl

omit [W.IsDense] in
theorem w885649 [DecidableEq (w702044 p)] (v s : w702044 p) :
    w068121 v • (s : OnePoint (w702044 p)) = ((s + v : w702044 p) : OnePoint (w702044 p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [w068121, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem w701317 {R : Type*} [CommRing R] (v : R) (y : Fin (r + 1) → R) : w786356 (0 : R) (w786356 v y) = w786356 v y := by
  simp only [w786356, Matrix.mulVec_mulVec, w700195, zero_add]

variable {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
theorem w392838 (a : w228079 r) (v : ℤ) :
    w085783 S n a (fun ω => w786356 (v : ZMod (p ^ n)) (Z ω)) 0 = w085783 S n a Z v := by
  unfold w085783
  congr 1
  funext ω
  rw [Int.cast_zero, w701317]

theorem w978206 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (t : ℝ≥0) (v : ℤ) :
    w085783 S n (t • a) Z v = t • w085783 S n a Z v := by
  unfold w085783
  exact w883580.Cone.w273869 S ha t (w137077.w954222 w512847 _)

theorem w206439 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (t : ℝ≥0) :
    w541456 S n (t • a) Z = t • w541456 S n a Z := by
  unfold w541456
  exact w883580.Cone.w273869 S (fun i => ha (Fin.rev i)) t w512847

theorem w645896 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (g : w328301) (v : ℤ) :
    g • w085783 S n a Z v = w085783 S n a (w205776 g Z) v := by
  unfold w085783
  rw [(w883580.Cone.w339247 S ha).eqv g _ (w137077.w954222 w512847 _)]
  rfl

omit [W.IsDense] in
theorem w176246 (g : w328301) (η : w250134 p W.M) (s : OnePoint (w702044 p)) :
    (w628217.hom (W.act.hom g) (W.w610832 g Unit) η).v892529 s = g • η.v892529 s := by
  rw [w628217.w884748]
  rfl

omit [W.IsDense] in
theorem w575017 (g : w328301) (η : w250134 p W.M) (s : OnePoint (w702044 p)) (z : W.M.F) :
    w628217.v748064 s (g • z) (w628217.hom (W.act.hom g) (W.w610832 g Unit) η) = w628217.v748064 s z η :=
  w628217.w199524 η s z (W.act.hom g) (W.w610832 g Unit)

omit [W.IsDense] in
theorem w070706 {η : w250134 p W.M} {s : OnePoint (w702044 p)} {z : W.M.F} {t : ℝ≥0} (ht : 0 < t)
    (hz : w225675 z ^ 2 = w225675 η ^ 2) (h : (t : ℝ) * w225675 z ^ 2 ≤ w628217.v748064 s (t • z) η) : η.v892529 s = z := by
  have h2 := w628217.w863831 η s (t • z)
  rw [w126598] at h2
  have h3 : w225675 z ^ 2 ≤ w530770 z (η.v892529 s) :=
    le_of_mul_le_mul_left (h.trans h2) (by exact_mod_cast ht)
  apply w903466.w539883.w620398
  rw [w628217.w528274, ← hz, w044525]
  linarith

end w851491

open w851491

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w821050 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    {η : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ c η) (hic : w948984 p (w908345 c U)) :
    (∀ v : v617641, η.v892529 (v617641.v749107 p v) = w497057 S (m + 1) (w908345 c U) (fun ω α => w223371 (m := m) ι r α ω) v) ∧
    ∀ (v : ℤ) y, w228431 (m + 1) y → w118923 p (w868153 U) (w908345 y U) →
      w183652 p (m + 1) (w908345 y U) (w908345 c U) ≤
        w628217.v748064 (v617641.v749107 p (some v)) (w085783 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) v) η := by
  classical
  obtain ⟨w428842, -, w254702, -, -, -⟩ := w238327 S ι hφ hU hUI ok hξ hX hc hη
  obtain ⟨-, -, w694815, -⟩ := w361879 S ι hφ hU hUI ok hξ hX hc hη hic.1
  have w512847 : w369767 fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω := by
    have h := w536483 (ι := ι) (1 : w234091 p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
        fun ω α => w223371 (p := p) (m := m) ι r α ω := by
      funext ω l
      simp only [w223371]
      rw [w151609.w981806]
    rwa [e] at h
  set Z : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => w223371 (m := m) ι r α ω with w508491
  have hT : w192414 (m + 1) (w908345 c U) := w925054.w786595 hc hU.measurableSet hUI
  set C : ℝ≥0 := ∑ i, c i 0 with hC
  set t : ℝ≥0 := (1 + C)⁻¹ with ht
  have w821773 : (1 + C) ≠ 0 := by positivity
  have w846707 : 0 < t := by rw [ht]; exact inv_pos.2 (pos_iff_ne_zero.2 w821773)
  have hle : ∀ i j, t * c i j ≤ 1 := by
    intro i j
    calc t * c i j ≤ t * (1 + C) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc c i j ≤ c i 0 := hc.1 i (Nat.zero_le j)
            _ ≤ C := Finset.single_le_sum (f := fun i => c i 0) (fun _ _ => by positivity) (Finset.mem_univ i)
            _ ≤ 1 + C := le_add_self
      _ = 1 := by rw [ht]; exact inv_mul_cancel₀ w821773
  have w082701 : w228431 (m + 1) (t • c) :=
    ⟨fun i a b hab => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hc.1 i hab) (by positivity),
      fun i j hj => by simp only [Pi.smul_apply, smul_eq_mul, hc.2 i j hj, mul_zero]⟩
  have w340248 : w908345 (t • c) U = t • w908345 c U := by
    funext i j
    simp only [w908345, Pi.smul_apply, smul_eq_mul, smul_smul]
  have w549888 : w118923 p (w868153 U) (w908345 (t • c) U) := by
    intro i j μ _
    simp only [w908345, Pi.smul_apply, smul_eq_mul]
    calc t * c i.castSucc j * w868153 U μ ≤ 1 * w868153 U μ := mul_le_mul_of_nonneg_right (hle _ _) (by positivity)
      _ = w868153 U μ := one_mul _
      _ ≤ t * c i.succ j * w868153 U μ + w868153 U μ := le_add_self
  have w421401 : w192414 (m + 1) (t • w908345 c U) := w340248 ▸ w925054.w786595 w082701 hU.measurableSet hUI
  have w209224 : η.v892529 ((0 : w702044 p) : OnePoint (w702044 p)) = w085783 S (m + 1) (w908345 c U) Z 0 := by
    have hnz : w225675 (w085783 S (m + 1) (w908345 c U) Z 0) ^ 2 = w225675 η ^ 2 := by
      rw [w254702, ← w206583]
      exact w157749 S hT hT w512847 (some 0)
    refine w070706 w846707 hnz ?_
    have h := w428842 (t • c) w082701 w549888
    have e : w530770 (w085783 S (m + 1) (t • w908345 c U) Z 0) (w085783 S (m + 1) (w908345 c U) Z 0) =
        w183652 p (m + 1) (t • w908345 c U) (w908345 c U) := w157749 S w421401 hT w512847 (some 0)
    rw [w340248, ← e, w978206 S hT w512847, w126598, w206583] at h
    exact h
  have w905377 : η.v892529 OnePoint.infty = w541456 S (m + 1) (w908345 c U) Z := by
    have hnz : w225675 (w541456 S (m + 1) (w908345 c U) Z) ^ 2 = w225675 η ^ 2 := by
      rw [w254702, ← w206583]
      exact w157749 S hT hT w512847 none
    refine w070706 w846707 hnz ?_
    have hf : w518834 p (w908345 (t • c) U) := by
      rw [w340248]
      intro i j μ hμ
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hic.1 i j μ hμ) (by positivity)
    have h := w694815 (t • c) w082701 hf w549888
    have e : w530770 (w541456 S (m + 1) (t • w908345 c U) Z) (w541456 S (m + 1) (w908345 c U) Z) =
        w183652 p (m + 1) (t • w908345 c U) (w908345 c U) := w157749 S w421401 hT w512847 none
    rw [w340248, ← e, w206439 S hT w512847, w126598, w206583] at h
    exact h
  have w592256 : ∀ v : ℤ, ∃ g : w328301, w205776 g Z = fun ω => w786356 (v : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v => w352282.w855205 w512847 (w137077.w954222 w512847 _)
  have w002235 : ∀ v : ℤ, η.v892529 ((v : w702044 p) : OnePoint (w702044 p)) = w085783 S (m + 1) (w908345 c U) Z v := by
    intro v
    obtain ⟨g, hg⟩ := w592256 v
    have w495259 := w989525 S ι hφ hic hU hUI ok hξ hX hc hη hg
    have e1 : η.v892529 ((v : w702044 p) : OnePoint (w702044 p)) =
        (w628217.w091073 (w068121 (v : w702044 p)) η).v892529 ((0 : w702044 p) : OnePoint (w702044 p)) := by
      rw [w628217.w154097, w885649, zero_add]
    rw [e1, ← w495259, w176246, w209224, w645896 S hT w512847, hg, w392838]
  refine ⟨fun v => ?_, fun v y hy hgy => ?_⟩
  · cases v with
    | none => rw [w183688]; exact w905377
    | some v => rw [w995781]; exact w002235 v
  · obtain ⟨g, hg⟩ := w592256 v
    have w495259 := w989525 S ι hφ hic hU hUI ok hξ hX hc hη hg
    have w083031 : w192414 (m + 1) (w908345 y U) := w925054.w786595 hy hU.measurableSet hUI
    have w337609 : w085783 S (m + 1) (w908345 y U) Z v = g • w085783 S (m + 1) (w908345 y U) Z 0 := by
      rw [w645896 S w083031 w512847, hg, w392838]
    have e2 : w628217.v748064 ((v : w702044 p) : OnePoint (w702044 p)) (g • w085783 S (m + 1) (w908345 y U) Z 0) η =
        w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) (g • w085783 S (m + 1) (w908345 y U) Z 0)
          (w628217.w091073 (w068121 (v : w702044 p)) η) := by
      rw [(w628217.w870212 (ξ := η) (η := η) (s := ((0 : w702044 p) : OnePoint (w702044 p)))
        (z := g • w085783 S (m + 1) (w908345 y U) Z 0) (w068121 (v : w702044 p))).2.2, w885649, zero_add]
    rw [w995781, w337609, e2, ← w495259, w575017]
    exact w428842 y hy hgy

end w920300.w047857.w365845
