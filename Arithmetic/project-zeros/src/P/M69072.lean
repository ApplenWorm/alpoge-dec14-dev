module

public import P.M09839
public import P.M03453
import P.M69197
import P.M71348
import P.M72663
import P.M05742
import P.M79874
import P.M33010
import P.M72443
import P.M01645
import P.M51185
import P.M94857
import P.M10674
import P.M74183
import P.M31879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w137839

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

private theorem w901780 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 m b) (hmn : m ≤ n) :
    w883580.w849085 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

private def w109232 (q m : ℕ) : (Unit × Fin (m + 1) → ZMod q) ≃ (Fin (m + 1) → ZMod q) where
  toFun x l := x ((), l)
  invFun y u := y u.2
  left_inv _ := rfl
  right_inv _ := rfl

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
  have hpos : (((w021946 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [v173046.w040076, w763547, w495364, w189047.w321324, v493898.w631223, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem w542470 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n m : ℕ} {a : w228079 m} (ha : w192414 n a) (g : w328301) {E : w131897 → Fin (m + 1) → ZMod (p ^ n)}
    (hE : w369767 E) (u : v617641) : g • w497057 S n a E u = w497057 S n a (w205776 g E) u := by
  cases u with
  | none => exact (w883580.Cone.w339247 S (fun i => ha _)).eqv g E hE
  | some v => exact (w883580.Cone.w339247 S ha).eqv g _ (w137077.w954222 hE _)

theorem w530629 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      w838105 (w648824.v670591 sc 1) (w045136 h η β r k₀ w sc.n i P)
              (fun E => (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ •
                v173046.w720366 (w := w) P sc.n (fun _ : Unit => w835683 h η β r k₀ i) E (some 0)) ∧
        w838105 (w648824.v670591 sc 1) (w045136 h η β r k₀ w sc.n i P)
          (fun E => v173046.w720366 (w := w) P sc.n (fun _ : Unit => fun _ => w155692 h η r k₀) E (some 0)) ∧
        Eqv (w045136 h η β r k₀ w sc.n i P) ∧
        (∀ E, w369767 E → v050344 E (w045136 h η β r k₀ w sc.n i P E)) := by
  classical
  obtain ⟨c, hc⟩ := w355065.w201753
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U w683295 US zc hN w907243 P hP i
  obtain ⟨w384177, w049930, w743437, w518737, w032394⟩ := hc hN w907243 P hP
  have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := w907243.r_le
  obtain ⟨L, w364312, -, w114902, w836084, hLc, w285542, w245137, w518073, w406952, hc₀, w116257⟩ :=
    w886295 hN (p := (P : ℕ)) (n := sc.n) w384177 w049930 hrn le_rfl w743437 i
  have w653026 : 1 ≤ w288658 β r := by unfold w288658; have := hN.w879364; omega
  have hρ : (0 : ℝ) < (w288658 β r : ℝ) := by exact_mod_cast w653026
  have w437021 : 0 < w841399 h := by unfold w841399; have := hN.h_pos; positivity
  have w831488 : L.a = w714283 h β r * ((w288658 β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, w714283,
      Real.coe_toNNReal _ (mul_nonneg w437021.le hρ.le), w364312]
    field_simp
  have w482674 : ((3 : ℕ) : ℝ≥0) * w714283 h β r ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    unfold w714283
    exact (Real.toNNReal_pos.2 (mul_pos w437021 hρ)).ne'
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
  have w324393 : w192414 sc.n ((L.a : ℝ≥0) • v493898.w631223 (w021946 β r) L.b L.c) := fun l =>
    v493898.w925054.w591781 (w165096 l) L.a
  have w911542 : ∀ E : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      w369767 fun o l => E o ((), l) :=
    fun E hE => hE.comp (w357961.w080701.w546029 (w109232 ((P : ℕ) ^ sc.n) (w021946 β r)))
  have w423081 : ∀ E : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      w045136 h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ •
        w651662.w474316 (w.sys P w134757) L (w021946 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) (some 0) := by
    intro E hE
    have w512847 := w911542 E hE
    have w167635 : v173046.w917994 (P : ℕ) (0, 1) = v617641.v500975 (P : ℕ) (some 0) := by
      simp [v173046.w917994, v617641.v500975]
    unfold w045136 w651662.w474316
    rw [w167635]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹)) ?_
    refine w191077.w996528 _ (fun u hu => ?_) _
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ v' : Fin 3, v617641.v500975 (P : ℕ) (some (w592841 v')) = v617641.v500975 (P : ℕ) (some (w592841 v)) :=
      ⟨v, rfl⟩
    have w127989 : ℓ (v617641.v500975 (P : ℕ) (some (w592841 v))) = some (w592841 hex.choose) := dif_pos hex
    simp only [v173046.w726541, w903466.w360789]
    rw [dif_pos hex, w127989, w802653 (w.sys P w134757) w165096 L.a w512847, w514803 P w134757, w409536 hN.w879364,
      ← w836084, ← hLc, w831488]
  have key : ∀ w427199 : w228079 (w021946 β r), w192414 sc.n w427199 →
      (∀ l j μ, μ ∈ w651662.w118222 L.a → w651662.w186447 (w021946 β r) L.a L.b L.c l j μ ≤ w427199 l j μ) →
      (∀ l j μ, μ ∉ w651662.w118222 L.a → w427199 l j μ = w427199 0 j μ) →
      (∀ j μ, μ ∉ w651662.w118222 L.a → j < L.w675108 → L.c 0 μ ≠ 0 →
        3 * (L.a : ℝ) * ((2 * r : ℝ) + w021946 β r / 2) + μ * w021946 β r / 2 ≤ w427199 0 j μ) →
      ∀ E E' : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 (v908891 E E') →
        dist (w045136 h η β r k₀ w sc.n i P (fun ω => E ω + E' ω) ⊞₂
            (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ • w497057 (w.sys P w134757) sc.n w427199 (fun o l => E' o ((), l)) (some 0))
          (w045136 h η β r k₀ w sc.n i P E ⊞₂
            (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ • w497057 (w.sys P w134757) sc.n w427199 (fun o l => E' o ((), l)) (some 0)) ≤
          w648824.v670591 sc 1 := by
    intro w427199 w979586 hhi hcst w800715 E E' w004449
    rw [w423081 _ (w063112.w812984 (w368836.w082672 w004449)), w423081 _ (w063112.w812984 w004449),
      ← w903466.w658576, ← w903466.w658576, w903466.v039638, dist_comm]
    have w518767 : w369767 fun ω => ((fun l => E ω ((), l)), (fun l => E' ω ((), l))) :=
      w368836.w536229 w004449 (w357961.w080701.w546029 (w109232 _ _))
        (w357961.w080701.w546029 (w109232 _ _))
    have w472461 := w651662.w477397 (w.sys P w134757) w.w012600 sc.w098468 w134757 w518737 L hNcard ℓ hℓ w518767 w285542 w979586 hhi hcst
      hc₀ w800715 (some 0)
    calc _ ≤ (((((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(w651662.w739605 (P : ℕ) (w021946 β r) sc.n)) :=
          mul_le_mul_of_nonneg_left w472461 (NNReal.coe_nonneg _)
      _ ≤ w648824.v670591 sc 1 := w032394
  have w075391 : Eqv (w045136 h η β r k₀ w sc.n i P) := by
    intro g E hE
    rw [w423081 E hE, w423081 _ (hE.w205776 g), smul_comm g]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹)) ?_
    unfold w651662.w474316
    rw [w862898]
    refine w191077.w996528 _ (fun u _ => ?_) _
    simp only [w903466.w360789]
    exact w542470 (w.sys P w134757) w324393 g (w911542 E hE) (ℓ u)
  have w465220 : w883580.w849085 sc.n (w155692 h η r k₀) := by
    unfold w155692
    refine w901780 (w189047.w984150 (k₀ := k₀) (k₁ := w517947 η) ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩ h η) hrn
    · intro a b hab
      dsimp only
      split_ifs with hb ha
      · exact le_rfl
      · exact absurd ⟨lt_of_le_of_lt hab hb.1, hb.2⟩ ha
      · simp
      · exact le_rfl
    · split_ifs <;> simp
    · exact if_neg fun hh => absurd hh.1 (not_lt.2 hj)
    · split_ifs at hjk with hh
      · exact hh.2
      · exact absurd rfl hjk
  have hle : ∀ l j μ, w835683 h η β r k₀ i l j μ ≤
      ((((3 : ℕ) : ℝ≥0) * w714283 h β r) • fun _ : Fin (w021946 β r + 1) => w155692 h η r k₀) l j μ := by
    intro l j μ
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using w488191.w327316 hN i l j μ
  refine ⟨?_, ?_, w075391, fun E hE => w075391.v062926 hE⟩
  · intro E E' w004449
    simp only [w514803 P w134757]
    exact key _ w245137 w518073 w406952 w116257 E E' w004449
  · intro E E' w004449
    have hZ' := w911542 E' (w063112.w949131 w004449)
    have w434411 : v173046.w720366 (w := w) P sc.n (fun _ : Unit => fun _ => w155692 h η r k₀) E' (some 0) =
        (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ • w497057 (w.sys P w134757) sc.n
          ((((3 : ℕ) : ℝ≥0) * w714283 h β r) • fun _ : Fin (w021946 β r + 1) => w155692 h η r k₀)
          (fun o l => E' o ((), l)) (some 0) := by
      rw [w514803 P w134757, w802653 (w.sys P w134757) (fun _ => w465220) _ hZ', smul_smul, inv_mul_cancel₀ w482674,
        one_smul]
    simp only [w434411]
    exact key _ (fun l => v493898.w925054.w591781 w465220 _)
      (fun l j μ hμ => (w518073 l j μ hμ).trans (hle l j μ)) (fun _ _ _ _ => rfl)
      (fun j μ hμ hj hc => (w116257 j μ hμ hj hc).trans (NNReal.coe_le_coe.2 (hle 0 j μ))) E E' w004449

end w920300.v468098.w137839
