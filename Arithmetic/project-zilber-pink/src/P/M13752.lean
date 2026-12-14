module
public import P.M69642
public import P.M67832
public import P.M75980
public import P.M47483
import P.M12300
import P.M07097
import P.M26028

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {A : v746865}

theorem w098782 {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  by_cases h2 : y.2 = 0
  · have h1 : y.1 ≠ 0 := fun h1 => hy (Prod.ext h1 h2)
    have hx2 : x.2 = 0 := by
      have h' : x.2 * y.1 = 0 := by rw [← h, h2, mul_zero]
      exact (mul_eq_zero.1 h').resolve_right h1
    refine ⟨x.1 / y.1, fun hc => hx (Prod.ext ?_ hx2), Prod.ext ?_ ?_⟩
    · rcases div_eq_zero_iff.1 hc with h' | h'
      · exact h'
      · exact absurd h' h1
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [h2, mul_zero]
      exact hx2
  · refine ⟨x.2 / y.2, fun hc => hx ?_, Prod.ext ?_ ?_⟩
    · have hx2 : x.2 = 0 := by
        rcases div_eq_zero_iff.1 hc with h' | h'
        · exact h'
        · exact absurd h' h2
      have h' : x.1 * y.2 = 0 := by rw [h, hx2, zero_mul]
      exact Prod.ext ((mul_eq_zero.1 h').resolve_right h2) hx2
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h2]
      exact h
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ h2]

theorem w552798 {K : Type} [Field K] (s : OnePoint K) : w904492.v749107 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [w904492.v749107]
  | coe a => simp [w904492.v749107]

theorem w889114 {K : Type} [Field K] (P : ℕ) [CharP K P] (hP : P ≠ 1) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  have h1 : (p.1 : K) = 0 := congrArg Prod.fst h
  have h2 : (p.2 : K) = 0 := congrArg Prod.snd h
  rw [CharP.intCast_eq_zero_iff K P] at h1 h2
  obtain ⟨a, b, hab⟩ := hp
  have h3 : (P : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  exact hP (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

theorem w052776 {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (t : Matrix m n ℤ) (i : m) (j : n) :
    w837720 K t i j = (t i j : K) := by
  simp [w837720]

theorem w836020 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (h : t.det = 1) :
    (w837720 K t).det = 1 := by
  have e : w837720 K t = (Int.castRingHom K).mapMatrix t := by
    ext i j
    simp [w052776]
  rw [e, ← RingHom.map_det, h, map_one]

def w348812 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, w904492.w327685 (y v) R) : w904492.v999155 A.M k where
  g v := w837720 ℚ (w858857 v)
  det v := by
    rw [w836020 _ (w557112 v)]
    exact one_ne_zero
  w560302 v w hvw := by
    simp only [w052776]
    exact_mod_cast sub_ne_zero.1 (hap hvw)
  z := y
  R _ := R
  int := hy

theorem w082471 {L : Type*} [w694147 L] (x : w560912 L) : x.v933416 0 = x :=
  w560912.ext (funext fun a => by simp)

theorem w165265 {K : Type} [Field K] {M : w322504.{0} K} {z : M.F} {R : ℕ} (h : w904492.w327685 z R) :
    w032032 z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a]
  refine le_antisymm ?_ bot_le
  rw [← h.2.2]
  apply z.anti
  have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := h1
  exact_mod_cast h2

theorem w419384 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.w932892 y) (h : x.1 * y.2 = x.2 * y.1) : D.v565840.v892529 x = D.v892529 y := by
  obtain ⟨c, hc, rfl⟩ := w098782 hx hy.1 h
  rw [w904492.w519466 D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [w082471]) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, w082471]
  exact w904492.v999155.w775319 D hy
theorem w192740 {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) (R : ℕ) (hy : ∀ v, w904492.w327685 (y v) R) :
    (w348812 w858857 w557112 hap y R hy).w932892 (v385319 p) := by
  refine ⟨w889114 0 zero_ne_one hp, fun v => ?_⟩
  show w837720 ℚ (w858857 v) 0 0 * (p.1 : ℚ) + w837720 ℚ (w858857 v) 0 1 * (p.2 : ℚ) ≠ 0
  rw [w052776, w052776]
  exact_mod_cast hoff v

theorem w104685 {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, (w858857 v 0 0 : ℚ) * (w904492.v749107 (nd v)).1 + (w858857 v 0 1 : ℚ) * (w904492.v749107 (nd v)).2 = 0)
    {N : Finset (OnePoint ℚ)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, w904492.w327685 (z (nd v)) R) {s : OnePoint ℚ} (hs : (w904492.v749107 s).1 * p.2 = (w904492.v749107 s).2 * p.1) :
    w674138 N z R s = (w348812 w858857 w557112 hap (fun v => z (nd v)) R hz).v892529 (v385319 p) := by
  rw [w009761 (w348812 w858857 w557112 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show w837720 ℚ (w858857 v) 0 0 * (w904492.v749107 (nd v)).1 + w837720 ℚ (w858857 v) 0 1 * (w904492.v749107 (nd v)).2 = 0
      rw [w052776, w052776]
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact w419384 _ (w552798 s) (w192740 w557112 hap hp hoff _ R hz) hs

end w883580
