module
public import P.M48164
import P.M19820
import P.M34049
import P.M30227
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem w409499 (ω : v052466) {a b : w.A.M.F} {G o : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 10 ≤ ω.Λ)
    (ha : w.v090508 a G G o) (hb : w.v090508 b G G o) :
    w.v090508 (a ⊞₂ b) (G + G + 1 / G) (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) (2 * o + 1 / G) ∧
      ω.w953472 (1 / G) fun P => dist (w.A.w420401 P (a ⊞₂ b)) (w.A.w420401 P a ⊞₂ w.A.w420401 P b) ≤ 4 * o + 2 / G := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, w573381, hvb⟩ := hb
  have w736210 : 0 < G := by linarith
  have hδ1 : 1 / G ≤ 1 := by rw [div_le_one w736210]; linarith
  obtain ⟨z, hz, w775185, w172296⟩ :=
    w429240 w.w727006 ω hG le_rfl hδ1 le_rfl le_rfl le_rfl le_rfl hΛ hu w573381
  have w046396 : dist (u ⊞₂ v) (a ⊞₂ b) ≤ o + o := (w933315 u v a b).trans (add_le_add hua hvb)
  have hd : dist z (a ⊞₂ b) ≤ 2 * o + 1 / G := by
    have := dist_triangle z (u ⊞₂ v) (a ⊞₂ b)
    linarith
  refine ⟨⟨z, hz, hd⟩, v052466.w953472.mono ω w172296 le_rfl fun P _ hP => ?_⟩
  have h1 : dist (w.A.w420401 P (a ⊞₂ b)) (w.A.w420401 P z) ≤ 2 * o + 1 / G := by
    rw [dist_comm]; exact (w.w429674 P z (a ⊞₂ b)).trans hd
  have h2 : dist (w.A.w420401 P u ⊞₂ w.A.w420401 P v) (w.A.w420401 P a ⊞₂ w.A.w420401 P b) ≤ o + o :=
    (w933315 _ _ _ _).trans (add_le_add ((w.w429674 P u a).trans hua) ((w.w429674 P v b).trans hvb))
  have h3 := dist_triangle4 (w.A.w420401 P (a ⊞₂ b)) (w.A.w420401 P z) (w.A.w420401 P u ⊞₂ w.A.w420401 P v)
    (w.A.w420401 P a ⊞₂ w.A.w420401 P b)
  have e2 : 2 / G = 2 * (1 / G) := by ring
  linarith [hP.1]

theorem w672908 {G Λ ε : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 20 ≤ Λ) (hε : ε ≤ 1 / 10) :
    1 / 4 + ε + ε + ε + 1 / G + 1 / G +
        ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
            2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) < 1 := by
  have w736210 : 0 < G := by linarith
  have w463900 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos w736210).trans (by linarith)
  have w823810 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have w626430 : (10 : ℝ) ^ 6 ≤ G ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  have hB : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) ≤ 10 ^ 5 * G ^ 2 := by
    have : 10 ^ 4 * (G + G + 1) * Real.log G ≤ 10 ^ 4 * (G + G + 1) * G :=
      mul_le_mul_of_nonneg_left w463900 (by positivity)
    nlinarith
  have hnum : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) ≤ 5000 * G ^ 5 := by
    have e1 : 2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) = 4000 * G ^ 5 := by field_simp; ring
    have e2 : 2 * (10 ^ 5 * G ^ 2) ≤ 1000 * G ^ 5 := by
      have : G ^ 5 = G ^ 2 * G ^ 3 := by ring
      rw [this]; nlinarith [pow_pos w736210 2]
    rw [e1]; linarith
  have w060343 : (10 : ℝ) ^ 22 ≤ G ^ 11 := by
    have : (100 : ℝ) ^ 11 ≤ G ^ 11 := pow_le_pow_left₀ (by norm_num) hG 11
    norm_num at this ⊢; linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (8 * G ^ 4) * Λ := by positivity
  have w762077 : ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    have : 5000 * G ^ 5 ≤ 1 / 100 * (1 / (8 * G ^ 4) * Λ) := by
      rw [show 1 / 100 * (1 / (8 * G ^ 4) * Λ) = Λ / (800 * G ^ 4) by field_simp <;> norm_num]
      rw [le_div_iff₀ (by positivity)]
      have : 5000 * G ^ 5 * (800 * G ^ 4) = 4000000 * G ^ 9 := by ring
      rw [this]
      have w739633 : G ^ 20 = G ^ 9 * G ^ 11 := by ring
      have : 4000000 * G ^ 9 ≤ G ^ 9 * G ^ 11 := by nlinarith [pow_pos w736210 9]
      linarith
    linarith
  have w498175 : 1 / G ≤ 1 / 100 := by
    rw [div_le_div_iff₀ w736210 (by norm_num)]; linarith
  linarith

theorem w055772 {T G o : ℝ} (hT : (10 : ℝ) ^ 12 ≤ T) (w743664 : T ≤ G) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    12 * o + 17 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hs : (100 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have e : ((10 : ℝ) ^ 12) ^ (1 / 6 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 12) = (100 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set t := T ^ (-(1 / 3 : ℝ)) with ht
  have w846707 : 0 < t := Real.rpow_pos_of_pos w404670 _
  have h12 : T ^ (-(1 / 2 : ℝ)) = t * (T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [ht, ← Real.rpow_neg w404670.le, ← Real.rpow_add w404670]; norm_num
  have h1 : (T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hG : 1 / G ≤ t * (1 / 100) := by
    have hTi : T⁻¹ = t * (T ^ (2 / 3 : ℝ))⁻¹ := by
      rw [ht, ← Real.rpow_neg w404670.le, ← Real.rpow_add w404670, ← Real.rpow_neg_one]; norm_num
    have h23 : (100 : ℝ) ≤ T ^ (2 / 3 : ℝ) := by
      have : T ^ (2 / 3 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
      rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    have : 1 / G ≤ T⁻¹ := by
      rw [one_div]; exact inv_anti₀ w404670 w743664
    rw [hTi] at this
    have h2 : (T ^ (2 / 3 : ℝ))⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have ho' : o ≤ t * (1 / 100) := ho.trans (by rw [h12]; exact mul_le_mul_of_nonneg_left h1 w846707.le)
  rw [pow_one]
  have : 17 / G = 17 * (1 / G) := by ring
  rw [this]; nlinarith

theorem w087791 (hT : w648824.w841544 sc) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ)
    (w617200 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (w497336 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : w889322 w (∀ α, ZMod (Q α))} {y : w889322 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (w448493 : v477383.v542217 ξ sc.G sc.G o) (hyR : v477383.v542217 y sc.G sc.G o)
    {w558227 yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (w813229 : ∀ P, Eqv (w558227 P)) (w716559 : ∀ P, Eqv (yp P)) (hξ : v922859 sc τ' ξ w558227 ε) (hy : v922859 sc τ' y yp ε)
    (hD : sc.ω.w953472 (1 / 4) fun P => w838105 δ (w558227 P) (yp P)) :
    Le w961946 ξ y (δ + 4 * ε + 4 * o + w648824.v670591 sc 1) := by
  have hG : 100 ≤ sc.G := sc.w487912.trans sc.w935568
  have w736210 : 0 < sc.G := by linarith
  have w224057 : (10 : ℝ) ^ 12 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912])
  have w923552 : sc.G ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ w736210.le ?_ 20) sc.w659948
    rw [le_div_iff₀ sc.w126749]; nlinarith [mul_le_mul_of_nonneg_left he1 w736210.le]
  have w142391 : sc.G ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) w923552
  have hτ1 : τ' ≤ 1 := by
    refine w925897.trans (le_trans sc.w840497 (pow_le_one₀ (div_nonneg sc.w126749.le (by linarith [sc.w487912])) ?_))
    rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912]
  refine ⟨fun d => ?_, fun A X w611673 => ?_⟩
  · have : (fun a : ∀ α, ZMod (Q α) => w961946 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := by
      funext a; rfl
    rw [this]
    exact (Equiv.addRight _).bijective
  ·
    let sh : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (w961946 p.1 p.2, p.2)
        invFun := fun p => (p.1 - fun α => ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [w961946]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [w961946]) rfl }
    have w005783 : w369767 (v908891 (fun o => w961946 (A o) (X o)) X) := w063112.w523873 w611673 sh
    have hA : w369767 A := w063112.w812984 w611673
    have hX : w369767 X := w063112.w949131 w611673
    have hAs : w369767 fun o => w961946 (A o) (X o) := w063112.w812984 w005783
    obtain ⟨hx, w978027⟩ := w409499 sc.ω hG w142391 (w448493 A hA) (hyR X hX)
    obtain ⟨hx', w122963⟩ := w409499 sc.ω hG w142391 (w448493 _ hAs) (hyR X hX)
    have h1 := v052466.w953472.v873474 sc.ω hD (hξ A hA)
    have h2 := v052466.w953472.v873474 sc.ω h1 (hξ _ hAs)
    have h3 := v052466.w953472.v873474 sc.ω h2 (hy X hX)
    have h4 := v052466.w953472.v873474 sc.ω h3 w978027
    have w264725 := v052466.w953472.v873474 sc.ω h4 w122963
    have w418967 : sc.ω.w953472 (1 / 4 + ε + ε + ε + 1 / sc.G + 1 / sc.G) fun P =>
        dist (w.A.w420401 P (ξ.Y A ⊞₂ y.Y X)) (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ y.Y X)) ≤
          δ + 4 * ε + 8 * o + 4 / sc.G := by
      refine v052466.w953472.mono sc.ω w264725 le_rfl fun P hP h => ?_
      obtain ⟨⟨⟨⟨⟨w649543, hsA⟩, w750086⟩, w324854⟩, hr0⟩, hr1⟩ := h
      have w768970 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.w694196 P hP).2 _
      have hm : ∀ α, 10 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ τ' * q α := fun α => by
        push_cast; linarith [hq α]
      obtain ⟨E, E', w004449, w129952, w669738, w695223⟩ := w672673.w895511 w611673 hτ1 hm hQ
      have w904687 : w369767 E := w063112.w812984 w004449
      have w783851 : w369767 E' := w063112.w949131 w004449
      let pl : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) ≃
          (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => Prod.ext (by simp) rfl
          right_inv := fun p => Prod.ext (by simp) rfl }
      have w497668 : w369767 (v908891 (fun o => E o + E' o) E') := w063112.w523873 w004449 pl
      have w240064 : w369767 fun o => E o + E' o := w063112.w812984 w497668
      have d1 := hsA E w904687 w129952
      have d2 := w324854 E' w783851 w669738
      have d3 := w750086 (fun o => E o + E' o) w240064 w695223
      have w485701 := w649543 E E' w004449
      have w015032 : dist (w.A.w420401 P (ξ.Y A) ⊞₂ w.A.w420401 P (y.Y X))
          ((w.core P).v133105 (w558227 P E ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).w046540]; exact (w933315 _ _ _ _).trans (add_le_add d1 d2)
      have w271599 : dist (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o))) ⊞₂ w.A.w420401 P (y.Y X))
          ((w.core P).v133105 (w558227 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).w046540]; exact (w933315 _ _ _ _).trans (add_le_add d3 d2)
      have w685942 : dist ((w.core P).v133105 (w558227 P E ⊞₂ yp P E'))
          ((w.core P).v133105 (w558227 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ δ := by
        rw [(w.core P).w188693.dist_eq, dist_comm]; exact w485701
      have t1 := dist_triangle4 (w.A.w420401 P (ξ.Y A ⊞₂ y.Y X)) (w.A.w420401 P (ξ.Y A) ⊞₂ w.A.w420401 P (y.Y X))
        ((w.core P).v133105 (w558227 P E ⊞₂ yp P E')) ((w.core P).v133105 (w558227 P (fun o => E o + E' o) ⊞₂ yp P E'))
      have w280803 := (dist_comm _ _).le.trans w271599
      have w701365 := (dist_comm _ _).le.trans hr1
      have t2 := dist_triangle ((w.core P).v133105 (w558227 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o))) ⊞₂ w.A.w420401 P (y.Y X))
        (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ y.Y X))
      have w823203 := dist_triangle (w.A.w420401 P (ξ.Y A ⊞₂ y.Y X))
        ((w.core P).v133105 (w558227 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ y.Y X))
      have e2 : 2 / sc.G = 2 * (1 / sc.G) := by ring
      have w033666 : 4 / sc.G = 4 * (1 / sc.G) := by ring
      linarith
    have hS : sc.G + sc.G + 1 / sc.G + 2 * (1 / sc.G) ≤ sc.G ^ 2 := by
      have : 1 / sc.G ≤ 1 := by rw [div_le_one w736210]; linarith
      nlinarith
    have key := w.w761885 (δ := 1 / sc.G) (S := sc.G ^ 2) (K := 1 / (8 * sc.G ^ 4)) hx hx'
      (by positivity) hS hS (by positivity) sc.ω w418967 (w672908 hG w923552 hε)
    have hsq : Real.sqrt (8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4))) = 1 / sc.G := by
      rw [show 8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4)) = (1 / sc.G) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    have w032394 := w055772 w224057 sc.w935568 ho
    have : w648824.v670591 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
    rw [hsq] at key
    rw [this]
    have w033666 : 4 / sc.G = 4 * (1 / sc.G) := by ring
    have w672676 : 17 / sc.G = 17 * (1 / sc.G) := by ring
    linarith

end w920300.v359527
