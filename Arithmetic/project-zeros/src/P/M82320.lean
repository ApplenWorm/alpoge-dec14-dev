module

public import P.M07945
public import P.M04424
public import P.M99192
public import P.M15877
public import P.M64957
public import P.M23575
public import P.M58997

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 Classical

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def w917994 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

def w726541 {k : ℕ} (P : Nat.Primes) (n : ℕ) (ν : Fin k → ℤ) (nd : Fin k → v617641) (t : ℝ≥0) (c ρ₀ : Fin k → ℝ≥0)
    (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun u =>
  if h : ∃ i, v617641.v500975 (P : ℕ) (some (ν i)) = u then
    (t * c h.choose) • w720366 P n (w040076 (ρ₀ h.choose) (g h.choose)) E (nd h.choose)
  else 0

theorem w834328 {sc : w816080} (w890153 : w648824.w841544 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (w602379 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (w240261 : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (w449538 : (t : ℝ) ≤ sc.G) (R : ℕ) (w889387 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → v617641)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, w849085 sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (w463900 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q' α)] (J : ∀ i α, w.w514595 sc (Q i α) (g i α))
    (hQ : ∀ i α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q i α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) {o : ℝ}
    (ho : ∀ i, w790130 (w889322.smul (c i) (v493246 Q' (nd i) (ρ₀ i) (w782227 (ρ₀ i) (J i)))) (R / t) o) :
    v359527.v922859 sc (sc.τ / sc.T)
      (w482450 hν pt t R fun i => w889322.smul (c i) (v493246 Q' (nd i) (ρ₀ i) (w782227 (ρ₀ i) (J i))))
      (fun P E => ((k : ℝ≥0) * t)⁻¹ •
        v812354 (P : ℕ) (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some (ν i))) (w726541 P sc.n ν nd t c ρ₀ g E)
          (w917994 (P : ℕ) pt))
      (w648824.v670591 sc 6 + 10 * o) := by
  intro X hX
  obtain ⟨w957859, w108647, -, -, -, -⟩ := w658928.w170040 w890153
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w116903 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hu
  have w911673 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg w404670.le _
  have w484762 : ∀ i, v477383.v542217 (w889322.smul (c i) (v493246 Q' (nd i) (ρ₀ i) (w782227 (ρ₀ i) (J i))))
      (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := fun i =>
    w658928.w521067 w890153 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i) (hQ i) hQ' (w463900 i) hnm
  have w418967 := w658928.w783863 w890153 hν hk w602379 w167635 w240261 t htT w449538 R w889387 hΛ _ ho w484762 X hX
  have hρ : ∀ i, (r : ℝ) + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    have h1 := hc i
    have h2 := (c i).2
    linarith
  have w800729 := fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    w671825 w890153 (nd i) (hnd i) (ρ₀ i) (hρ i) (J i) (hst i) (hg i) (hQ i) hQ' (w463900 i) hnm X hX
  have w264725 := v052466.w600634 sc.ω Finset.univ (fun _ => w648824.v670591 sc 5) _ w800729
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω w264725 w418967) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (k : ℝ) * w648824.v670591 sc 5 ≤ sc.T ^ (1 / 1000 : ℝ) * w648824.v670591 sc 5 :=
      mul_le_mul_of_nonneg_right w602379 (Real.rpow_nonneg w404670.le _)
    linarith
  · rintro P - ⟨h4, hinj, w539097⟩ E hE w441161
    have w159705 : ∀ i, dist (w.A.w420401 P ((v493246 Q' (nd i) (ρ₀ i) (w782227 (ρ₀ i) (J i))).Y X))
        ((w.core P).v133105 (w720366 P sc.n (w040076 (ρ₀ i) (g i)) E (nd i))) ≤ w648824.v670591 sc 5 :=
      fun i => h4 i (Finset.mem_univ i) E hE w441161
    set y : Fin k → (w.core P).W'.M.F := fun i => c i • w720366 P sc.n (w040076 (ρ₀ i) (g i)) E (nd i) with hy
    have w512847 : ∀ v, w726541 P sc.n ν nd t c ρ₀ g E (v617641.v500975 (P : ℕ) (some (ν v))) = t • y v := by
      intro v
      have hex : ∃ i, v617641.v500975 (P : ℕ) (some (ν i)) = v617641.v500975 (P : ℕ) (some (ν v)) := ⟨v, rfl⟩
      have hch : hex.choose = v := hinj hex.choose_spec
      rw [w726541, dif_pos hex, hch, hy, mul_smul]
    have hd : ∀ v, dist (w.A.w420401 P ((w889322.smul (c v) (v493246 Q' (nd v) (ρ₀ v) (w782227 (ρ₀ v) (J v)))).Y X))
        ((w.core P).v133105 (y v)) ≤ sc.T ^ (1 / 1000 : ℝ) * w648824.v670591 sc 5 := by
      intro v
      have w144612 : (c v : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h1 := hc v
        have h2 := (ρ₀ v).2
        have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      show dist (w.A.w420401 P (c v • (v493246 Q' (nd v) (ρ₀ v) (w782227 (ρ₀ v) (J v))).Y X))
        ((w.core P).v133105 (c v • w720366 P sc.n (w040076 (ρ₀ v) (g v)) E (nd v))) ≤ _
      rw [w357961.v746865.w817772, (w.core P).w460046, w903466.v039638]
      exact mul_le_mul w144612 (w159705 v) dist_nonneg (Real.rpow_nonneg w404670.le _)
    have hsum : ∑ v, dist (w.A.w420401 P ((w889322.smul (c v) (v493246 Q' (nd v) (ρ₀ v) (w782227 (ρ₀ v) (J v)))).Y X))
        ((w.core P).v133105 (y v)) ≤ k * (sc.T ^ (1 / 1000 : ℝ) * w648824.v670591 sc 5) := by
      calc _ ≤ ∑ _v : Fin k, sc.T ^ (1 / 1000 : ℝ) * w648824.v670591 sc 5 := Finset.sum_le_sum fun v _ => hd v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have w157548 : 2 * (∑ v, dist (w.A.w420401 P ((w889322.smul (c v) (v493246 Q' (nd v) (ρ₀ v) (w782227 (ρ₀ v) (J v)))).Y X))
        ((w.core P).v133105 (y v))) / k ≤ 2 * (sc.T ^ (1 / 1000 : ℝ) * w648824.v670591 sc 5) := by
      rw [div_le_iff₀ w532320]
      linarith
    have w579674 : 20 / (t : ℝ) ≤ 20 / sc.T := div_le_div_of_nonneg_left (by norm_num) w404670 htT
    have w739633 : 20 / sc.T = 20 * (1 / sc.T) := by ring
    have w754179 : 10 / sc.T = 10 * (1 / sc.T) := by ring
    refine le_trans (w539097 y _ w512847) ?_
    beta_reduce
    linarith

theorem w673700 {sc : w816080} (w890153 : w648824.w841544 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (w602379 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (w240261 : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (w449538 : (t : ℝ) ≤ sc.G) (R : ℕ) (w889387 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → v617641)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, w849085 sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (w463900 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ i α, w.w514595 sc (Q i α) (g i α)) (q₀ : ℕ) [NeZero q₀]
    (hQ : ∀ i α, 3 ^ r * (r + 1) * (q₀ : ℝ) * sc.T ^ 10 ≤ Q i α) (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀)
    {o : ℝ} (w122121 : o ≤ 1 / 100) (ho : ∀ i, w790130 (w889322.smul (c i) (v493246 (fun _ => q₀) (nd i) (ρ₀ i) (w782227 (ρ₀ i) (J i)))) (R / t) o)
    (c' : ℝ≥0) (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, w849085 sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.w514595 sc q₀ (a' α)) (δ₀ : ℝ)
    (w423081 : sc.ω.w953472 (1 / 8) fun P => ∀ E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      dist (((((k : ℝ≥0) * t)⁻¹ •
        v812354 (P : ℕ) (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some (ν i))) (w726541 P sc.n ν nd t c ρ₀ g E)
          (w917994 (P : ℕ) pt)) : (w.core P).W'.M.F)) (c' • w720366 P sc.n (fun φ l => a' (φ, l)) E (some 0)) ≤ δ₀) :
    w623087 (w482450 hν pt t R fun i => w889322.smul (c i) (v493246 (fun _ => q₀) (nd i) (ρ₀ i) (w782227 (ρ₀ i) (J i))))
      (w889322.smul c' (w889322.v361912 fun α => (J' α).tow223076.tow889322)) (δ₀ + w648824.v670591 sc 7 + 50 * o) := by
  intro X hX
  obtain ⟨-, -, w710631, w299581, w122025, w470346⟩ := w658928.w170040 w890153
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w532320 : 0 < k := by omega
  have w116903 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, w532320⟩ X hX
    exact dist_nonneg.trans hu
  have h7 : 0 ≤ w648824.v670591 sc 7 := Real.rpow_nonneg w404670.le _
  have w911673 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg w404670.le _
  have hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    have w094685 : (1 : ℝ) ≤ q₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₀)
    have a1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.w487912])
    have hfac : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    have hle : (q₀ : ℝ) ≤ Q ⟨0, w532320⟩ α := by
      have h1 := hQ ⟨0, w532320⟩ α
      nlinarith [mul_le_mul_of_nonneg_left hfac (by linarith : (0 : ℝ) ≤ q₀)]
    exact (Real.log_le_log (by linarith) hle).trans (w463900 ⟨0, w532320⟩ α)
  have hS := w834328 (Q' := fun _ => q₀) w890153 hν hk w602379 w167635 w240261 t htT w449538 R w889387 hΛ nd hnd c ρ₀ hc hst hg
    hnm w463900 J (fun i α _ => hQ i α) (fun _ => hq₀) ho
  obtain ⟨hTS, hTR⟩ := w658928.w045134 w890153 q₀ c' hc' hst' ha' J' hnm hq₀ hlq
  have w484762 := fun i => w658928.w521067 (Q' := fun _ => q₀) w890153 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i)
    (fun α _ => hQ i α) (fun _ => hq₀) (w463900 i) hnm
  have w784561 := w658928.w881301 w890153 hν hk w602379 w167635 w240261 t htT w449538 R w889387 _ ho w484762
  have hτ : 0 < sc.τ / sc.T := div_pos sc.w282656 w404670
  have w925897 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.w282656.le (by linarith [sc.w487912])
  have hq : ∀ _ : Φ × Fin (r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q₀ := by
    intro _
    rw [div_mul_eq_mul_div, le_div_iff₀ w404670]
    linarith
  have hε : w648824.v670591 sc 6 + 10 * o + w648824.v670591 sc 6 ≤ 1 / 2 := by linarith
  have hN := w658928.w867807 w890153 hΛ hτ w925897 hnm hq hlq w784561 hTR hε hS hTS w423081
  refine (hN X hX).trans ?_
  have w739633 : 20 / sc.T = 20 * (1 / sc.T) := by ring
  linarith

end w920300.v173046
