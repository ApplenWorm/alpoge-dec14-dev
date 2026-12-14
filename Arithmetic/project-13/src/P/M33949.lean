module

public import P.M69642
public import P.M50779
public import P.M15486
import P.M21322

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

def w766327 (f : Nat.Primes → ℝ≥0∞) : Prop := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace w766327
variable {f g : Nat.Primes → ℝ≥0∞}

theorem v665726 : w766327 fun _ => 0 := by simp [w766327]
theorem mono (hg : w766327 g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : w766327 f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : w766327 f) (hg : w766327 g) : w766327 fun ℓ => f ℓ + g ℓ := by
  simp only [w766327, mul_add, ENNReal.tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hf, hg⟩
theorem v254817 (hf : w766327 f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h => by
  have hl : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := ENNReal.ne_top_of_tsum_ne_top hf ℓ
  rw [h, ENNReal.mul_top (by simpa using hl)] at this
  exact this rfl
theorem v406039 (hf : w766327 f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using
    ENNReal.summable_toReal hf
theorem v261534 (hf : w766327 f) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.v406039.mul_left c).of_norm_bounded fun ℓ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end w766327

namespace v746865
variable {A : v746865}

private theorem w499614 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.w546686 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (w550236 S S') =
      (A.pl ℓ).T.rel (A.w199037 ℓ (S ⊔ S')) (A.w199037 ℓ S ⊔ A.w199037 ℓ S') := by
  have : w837720 ℚ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [w837720]
  rw [w546686, this, A.w789482, v747052.Sub.w182493, v747052.Sub.w182493]
  simp only [v747052.Sub.v117787]

variable (A) in
abbrev w882117 := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.tov747052.Sub Unit

instance : IsModularLattice A.w882117 where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def w386586 (S : A.M.Sub Unit) : A.w882117 := (S, fun ℓ => A.w199037 ℓ S)

namespace w882117
def v777704 (a : A.w882117) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.w199037 ℓ a.1) (a.2 ℓ)

structure w767388 (a : A.w882117) : Prop where
  word : A.v968609 a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.w199037 ℓ a.1
  fin : w766327 a.v777704

variable {a b : A.w882117}

theorem w437649 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (w386586 S).v777704 ℓ = 0 := (A.pl ℓ).T.w644840 le_rfl

theorem w851878 {S : A.M.Sub Unit} (h : A.v968609 S) : (w386586 S).w767388 :=
  ⟨h, fun _ => le_rfl, w766327.v665726.mono fun ℓ => (w437649 S ℓ).le⟩

theorem w563552 (ha : a.w767388) (hb : b.w767388) (ℓ : Nat.Primes) :
    (a ⊔ b).v777704 ℓ + (a ⊓ b).v777704 ℓ =
      a.v777704 ℓ + b.v777704 ℓ + (A.pl ℓ).T.rel (A.w199037 ℓ (a.1 ⊔ b.1)) (A.w199037 ℓ a.1 ⊔ A.w199037 ℓ b.1) := by
  have hle : A.w199037 ℓ a.1 ⊔ A.w199037 ℓ b.1 ≤ A.w199037 ℓ (a.1 ⊔ b.1) := (A.w199037 ℓ).mono.le_map_sup _ _
  simp only [v777704, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [w569206, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.w680505 (ha.le ℓ) (hb.le ℓ), add_comm]

variable (d : v622112 A)
include d

theorem w432907 (ha : a.w767388) (hb : b.w767388) :
    w766327 fun ℓ => (A.pl ℓ).T.rel (A.w199037 ℓ (a.1 ⊔ b.1)) (A.w199037 ℓ a.1 ⊔ A.w199037 ℓ b.1) := by
  simp only [← w499614]
  exact d.summable _ _ (w999643 ha.word hb.word)

theorem w767388.v479243 (ha : a.w767388) (hb : b.w767388) : (a ⊔ b).w767388 where
  word := w842092 ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.w199037 ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (w432907 d ha hb)).mono fun ℓ =>
    le_self_add.trans (w563552 ha hb ℓ).le

theorem w767388.v467638 (ha : a.w767388) (hb : b.w767388) : (a ⊓ b).w767388 where
  word := w067405 ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (w569206 ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (w432907 d ha hb)).mono fun ℓ =>
    le_add_self.trans (w563552 ha hb ℓ).le

theorem w383499 (ha : a.w767388) (hb : b.w767388) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).v777704 ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).v777704 ℓ).toReal =
      ∑' ℓ, w ℓ * (a.v777704 ℓ).toReal + ∑' ℓ, w ℓ * (b.v777704 ℓ).toReal + ∑' ℓ, w ℓ * A.w640768 ℓ a.1 b.1 := by
  have hs := w432907 d ha hb
  rw [← ((ha.v479243 d hb).fin.v261534 hw).tsum_add ((ha.v467638 d hb).fin.v261534 hw),
    ← (ha.fin.v261534 hw).tsum_add (hb.fin.v261534 hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.v261534 hw).add (hb.fin.v261534 hw)).tsum_add (hs.v261534 hw))
  rw [← mul_add, ← ENNReal.toReal_add ((ha.v479243 d hb).fin.v254817 ℓ) ((ha.v467638 d hb).fin.v254817 ℓ),
    w563552 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).v254817 ℓ) (hs.v254817 ℓ),
    ENNReal.toReal_add (ha.fin.v254817 ℓ) (hb.fin.v254817 ℓ), mul_add, mul_add]
  rfl
end w882117

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem w795289 : w386586 (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => w422231 ℓ)

theorem w023011 : Monotone (w386586 : A.M.Sub Unit → A.w882117) := fun _ _ h => ⟨h, fun ℓ => (A.w199037 ℓ).mono h⟩

theorem w103253 (hY : v631890.w937865 r Y) : v631890.w937865 r fun j => w386586 (Y j) :=
  ⟨w023011.comp_antitone hY.anti, fun j => w023011 (hY.top j), fun j hj => by rw [hY.bot j hj, w795289]⟩

def w839409 (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.w882117 :=
  v631890.conv r (fun j => w386586 (Y j)) (fun j => w386586 (Z j)) i

theorem w084239 (i : ℤ) : (w839409 r Y Z i).1 = v631890.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : A.w882117 => a.1) (fun _ _ => rfl) rfl

theorem w645236 (i : ℤ) (ℓ : Nat.Primes) :
    (w839409 r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.w199037 ℓ (Y j ⊓ Z (i - j)) := by
  simp only [w569206]
  exact Finset.apply_sup_eq_sup_comp (fun a : A.w882117 => a.2 ℓ) (fun _ _ => rfl) rfl

theorem w432028 (d : v622112 A) (h : ∀ j, A.v968609 (Y j) ∧ A.v968609 (Z j)) (i : ℤ) : (w839409 r Y Z i).w767388 := by
  unfold w839409 v631890.conv
  exact Finset.sup_induction (w795289 ▸ w882117.w851878 w870049) (fun _ ha _ hb => w882117.w767388.v479243 d ha hb)
    fun j _ => (w882117.w851878 (h j).1).v467638 d (w882117.w851878 (h (i - j)).2)

theorem w806752 (d : v622112 A) (hY : v631890.w937865 r Y) (w512847 : v631890.w937865 r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.v968609 (Y j) ∧ A.v968609 (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.v968609 S → A.v968609 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.w640768 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((w839409 r Y Z i).v777704 ℓ).toReal - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (v631890.conv r Y Z i) := by
  have key := v631890.w595259 (w103253 hY) (w103253 w512847) hq (congrArg w386586 h0) w882117.w767388
    (fun j => ⟨w882117.w851878 (h j).1, w882117.w851878 (h j).2⟩) (fun _ _ => w882117.w767388.v479243 d)
    (fun _ _ => w882117.w767388.v467638 d) (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.v777704 ℓ).toReal)
    (by rw [← w795289]; simp only [w882117.w437649]; simpa [w386586] using h₀) e fun a b ha hb => by
      have := hχ _ _ ha.word hb.word
      have := w882117.w383499 d ha hb hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [w882117.w437649, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← w084239]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [w839409, w386586] at this ⊢; linarith)

end v746865
end w357961
