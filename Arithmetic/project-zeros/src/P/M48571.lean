module

public import P.M09839
public import P.M03453
public import P.M19487
import P.M69197
import P.M72663
import P.M05742
import P.M33010
import P.M72443
import P.M01645
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w636434

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.v468098.w137839 w920300.w651662

private theorem w438524 (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : v617641, s.v500975 p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [v617641.v500975]⟩

private theorem w763996 {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    v617641.v500975 p (some x) ≠ v617641.v500975 p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem w189079 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => v617641.v500975 p (some (w592841 v)) := by
  intro a b hab
  have w387345 : ∀ a b : Fin 3, |w592841 b - w592841 a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, w592841 b - w592841 a = 0 → a = b := by decide
  by_contra w713276
  exact w763996 hp (fun h => w713276 (hinj a b h)) (w387345 a b) hab

private theorem w514803 {w : w883580.w178017} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → w228079 m)
    (E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : v617641) :
    v173046.w720366 (w := w) P n a E v = w497057 (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold v173046.w720366
  rw [dif_pos hP, Finset.univ_unique]
  exact w068635 _ _

private theorem w409536 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    v173046.w040076 (2 * r : ℝ≥0) (fun b : Unit × Fin (w021946 β r + 1) => w763547 h η β r k₀ i (b.2 : ℕ)) () =
      v493898.w631223 (w021946 β r) ((w858668 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η)
        ((w593578 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((w021946 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [v173046.w040076, w763547, w495364, w189047.w321324, v493898.w631223, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem w901780 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 m b) (hmn : m ≤ n) :
    w883580.w849085 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

theorem w966533 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∃ (h7 : 7 ≤ (P : ℕ)) (L : w325693 (P : ℕ) sc.n) (B : Set ℝ)
      (N : Finset (OnePoint (ZMod (P : ℕ)))) (ℓ : OnePoint (ZMod (P : ℕ)) → v617641) (s : v617641),
      1 ≤ sc.n ∧ w021946 β r < (P : ℕ) ∧ N.card = 3 ∧ (∀ v, (ℓ v).v500975 (P : ℕ) = v) ∧ w129042 L B ∧
      ∀ E : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
        w045136 h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ •
          w474316 (w.sys P h7) L (w021946 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s := by
  classical
  obtain ⟨c, hc⟩ := w355065.w201753
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U w683295 US zc hN w907243 P hP i
  obtain ⟨w384177, w049930, w743437, w518737, -⟩ := hc hN w907243 P hP
  have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := w907243.r_le
  obtain ⟨L, w364312, -, w114902, w836084, hLc, w285542, -⟩ :=
    w886295 hN (p := (P : ℕ)) (n := sc.n) w384177 w049930 hrn le_rfl w743437 i
  have w653026 : 1 ≤ w288658 β r := by unfold w288658; have := hN.w879364; omega
  have hρ : (0 : ℝ) < (w288658 β r : ℝ) := by exact_mod_cast w653026
  have w437021 : 0 < w841399 h := by unfold w841399; have := hN.h_pos; positivity
  have w831488 : L.a = w714283 h β r * ((w288658 β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, w714283,
      Real.coe_toNNReal _ (mul_nonneg w437021.le hρ.le), w364312]
    field_simp
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => v617641.v500975 (P : ℕ) (some (w592841 v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → v617641 := fun u =>
    if hu : ∃ v : Fin 3, v617641.v500975 (P : ℕ) (some (w592841 v)) = u then some (w592841 hu.choose)
    else (w438524 (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).v500975 (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (w438524 (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (w189079 w134757)]
    simp
  have w165096 : w192414 sc.n (v493898.w631223 (w021946 β r) L.b L.c) := fun l =>
    w901780 (v493898.w925054.w083825 L.w118035 L.w510227 l) (by rw [w114902]; exact hrn)
  refine ⟨w134757, L, w851890 h η k₀, N, ℓ, some 0, sc.w098468, w518737, hNcard, hℓ, w285542, fun E hE => ?_⟩
  have w512847 : w369767 fun o l => E o ((), l) :=
    hE.comp (w357961.w080701.w546029 (Equiv.arrowCongr (Equiv.punitProd (Fin (w021946 β r + 1))) (Equiv.refl _)))
  have w167635 : v173046.w917994 (P : ℕ) (0, 1) = v617641.v500975 (P : ℕ) (some 0) := by
    simp [v173046.w917994, v617641.v500975]
  unfold w045136 w651662.w474316
  rw [w167635]
  refine congrArg (fun x => (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ • x) ?_
  refine w191077.w996528 _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, v617641.v500975 (P : ℕ) (some (w592841 v')) = v617641.v500975 (P : ℕ) (some (w592841 v)) :=
    ⟨v, rfl⟩
  have w127989 : ℓ (v617641.v500975 (P : ℕ) (some (w592841 v))) = some (w592841 hex.choose) := dif_pos hex
  simp only [v173046.w726541, w903466.w360789]
  rw [dif_pos hex, w127989, w802653 (w.sys P w134757) w165096 L.a w512847, w514803 P w134757, w409536 hN.w879364,
    ← w836084, ← hLc, w831488]

end w920300.v468098.w636434
