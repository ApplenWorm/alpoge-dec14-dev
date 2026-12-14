module

public import P.M08298
import P.M09987
import P.M07097
import P.M10674
import P.M88122
import P.M07387
import P.M71103
import P.M78171
import P.M89781
import P.M99878
import P.M59505
import P.M14974
import P.M74183
import P.M44968
import P.M01722
import P.M17797
import P.M26407

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

private theorem w247322 (τ h : ℝ) : 0 ≤ w001460 τ h := Real.sqrt_nonneg _

private theorem w815182 {τ h h' : ℝ} (hτ : 0 ≤ τ) (hh : h ≤ h') : w001460 τ h ≤ w001460 τ h' := by
  unfold w001460
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hh hτ]

theorem w132258 {y : w889322 w Γ} {S Λ Λ' e e' : ℝ} (h : v974137 y S Λ e) (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    v974137 y S Λ' e' := by
  intro X X' hX hX' τ h0 h1 hτ
  have := h X X' hX hX' τ h0 h1 hτ
  have hk := w247322 τ S
  nlinarith [mul_le_mul_of_nonneg_right hΛ hk]

theorem w892367 {f : Γ' → Γ} (hf : v527728 f) {y : w889322 w Γ} {S Λ e : ℝ} (h : v974137 y S Λ e) :
    v974137 (v663963 f hf y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  refine h _ _ (w723595 hf X hX) (w723595 hf X' hX') τ h0 h1 ?_
  refine le_trans (v724198.w344807 fun o ho => ?_) hτ
  intro hc
  exact ho (by rw [hc])

theorem w755996 {y y' : w889322 w Γ} {S Λ Λ' e e' : ℝ} (h : v974137 y S Λ e) (h' : v974137 y' S Λ' e') :
    v974137 (add y y') S (Λ + Λ') (e + e') := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  have b := h' X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ y'.Y X) (y.Y X' ⊞₂ y'.Y X') ≤ _
  refine (w903466.w933315 _ _ _ _).trans ?_
  linarith

theorem w171939 (c : ℝ≥0) {y : w889322 w Γ} {S Λ e : ℝ} (h : v974137 y S Λ e) :
    v974137 (y.smul c) S (c * Λ) (c * e) := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (c • y.Y X) (c • y.Y X') ≤ _
  rw [w903466.v039638]
  have hc : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_le_mul_of_nonneg_left a hc]

theorem w498021 (ρ : ℝ≥0) (φ : Γ → Θ) {y : w889322 w Γ} {S Λ e : ℝ} (hS : Real.log (Fintype.card Θ) ≤ S)
    (h : v974137 y S Λ e) : v974137 (w062687 ρ φ y) S (Λ + 2 * ρ) e := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o))
    (y.Y X' ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X' o)) ≤ _
  have hp : (v780494 fun o => φ (X o) ≠ φ (X' o)) ≤ τ := by
    refine le_trans (v724198.w344807 fun o ho => ?_) hτ
    intro hc
    exact ho (by rw [hc])
  have hN : ∀ Z : w131897 → Θ, (Set.range Z).ncard ≤ Fintype.card Θ := fun Z => by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have b : dist (w851296 w.A.tow058570 fun o => φ (X o)) (w851296 w.A.tow058570 fun o => φ (X' o)) ≤
      2 * w001460 τ (Real.log (Fintype.card Θ)) := w301022 w.A.tow058570 (Loc.comp hX.1 φ) (Loc.comp hX'.1 φ) (hN _) (hN _) h0 h1 hp
  have hk := w815182 (h := Real.log (Fintype.card Θ)) h0 hS
  refine (w903466.w933315 _ _ _ _).trans ?_
  rw [w903466.v039638]
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) hρ
  nlinarith

theorem w712419 (θ : ℝ≥0) {y : w889322 w Γ} {S Λ e : ℝ} (h : v974137 y S Λ e) : v974137 (w145985 θ y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  exact (w538842 ((y.fix X hX).w982659 hX.1) ((y.fix X' hX').w982659 hX'.1) θ).trans
    (h X X' hX hX' τ h0 h1 hτ)

private theorem w674676 {Γ₁ Γ₂ : Type} {Z₁ : w131897 → Γ₁} {Z₂ : w131897 → Γ₂} {u : w.A.M.F}
    (h : v050344 (v908891 Z₁ Z₂) u) : v050344 (v908891 Z₂ Z₁) u :=
  h.mono fun o o' he => by
    simp only [v908891, Prod.mk.injEq] at he ⊢
    exact ⟨he.2, he.1⟩

theorem w911124 [Nonempty Φ] {y : w889322 w (Γ × Φ)} {S Λ e : ℝ} (h : v974137 y S Λ e) : v974137 (push y) S Λ e := by
  intro X X' hX hX' τ w551961 hτ1 hpr
  obtain ⟨U, hU, hind⟩ := w264918 Φ (hX.1.v908891 hX'.1)
  have hiX : Indep X U := (hind.mono (w063112.w656511 U) (w063112.w918754 X X')).symm
  have w895167 : Indep X' U := (hind.mono (w063112.w656511 U) (w063112.w240671 X X')).symm
  have w651203 : w369767 (v908891 X U) := w250976.2 ⟨hX, hU, hiX⟩
  have w147485 : w369767 (v908891 X' U) := w250976.2 ⟨hX', hU, w895167⟩
  show dist ((push y).Y X) ((push y).Y X') ≤ e + Λ * w001460 τ S
  rw [w870069 y X U w651203, w870069 y X' U w147485]
  have hf : v050344 (v908891 U X) (y.Y (v908891 X U)) := w674676 (y.fix _ w651203)
  have hf' : v050344 (v908891 U X') (y.Y (v908891 X' U)) := w674676 (y.fix _ w147485)
  rw [← w849039.w507686 (W := w.A.tow058570) hind (w063112.w918754 X X') hf,
    ← w849039.w507686 (W := w.A.tow058570) hind (w063112.w240671 X X') hf']
  refine (w849039.w207485 _ _ _).trans (h _ _ w651203 w147485 τ w551961 hτ1 ?_)
  refine le_trans (v724198.w344807 fun o ho => ?_) hpr
  intro hx
  apply ho
  simp only [v908891, hx]

private theorem w970511 {u u' : w.A.M.F} (t : ℝ≥0) (R : ℕ) :
    dist (w904492.w381057 R (t • u)) (w904492.w381057 R (t • u')) ≤ t * dist u u' + 2 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have r1 : dist ((t • u).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • u)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • u).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have r2 : dist ((t • u').v311397 (R : ℝ≥0)) (w904492.w381057 R (t • u')) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • u').v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • u) (t • u')
  simp only [NNReal.coe_one, one_mul] at c
  rw [w357961.w903466.v039638] at c
  have h4 := dist_triangle4 (w904492.w381057 R (t • u)) ((t • u).v311397 (R : ℝ≥0)) ((t • u').v311397 (R : ℝ≥0))
    (w904492.w381057 R (t • u'))
  linarith [dist_comm (w904492.w381057 R (t • u)) ((t • u).v311397 (R : ℝ≥0))]

theorem w361056 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z : Fin k → w889322 w Γ} {S Λ e : ℝ} (h : ∀ v, v974137 (z v) S Λ e) :
    v974137 (w482450 hν pt t R z) S Λ (e + 2 / t) := by
  intro X X' hX hX' τ w551961 hτ1 hpr
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := w167635.1
    rw [e1, e2] at hg
    norm_num at hg
  set E := e + Λ * w001460 τ S with hE
  have hip : ∀ v, dist (w904492.w381057 R (t • (z v).Y X)) (w904492.w381057 R (t • (z v).Y X')) ≤ t * E + 2 := by
    intro v
    have h1 := w970511 (u := (z v).Y X) (u' := (z v).Y X') t R
    have h2 : (t : ℝ) * dist ((z v).Y X) ((z v).Y X') ≤ t * E :=
      mul_le_mul_of_nonneg_left (h v X X' hX hX' τ w551961 hτ1 hpr) t.2
    linarith
  have w423081 := w357961.w904492.w477901 (w143472 hν t R z X) (w143472 hν t R z X') rfl _ w190203
  have hsum : ∑ v, dist ((w143472 hν t R z X).z v) ((w143472 hν t R z X').z v) ≤ k * (t * E + 2) := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  show dist (w358466 hν pt t R z X) (w358466 hν pt t R z X') ≤ e + 2 / t + Λ * w001460 τ S
  unfold w358466
  rw [w357961.w903466.v039638]
  have hc := w560912.w473092 hm ((w143472 hν t R z X).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((w143472 hν t R z X').v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have w666504 : (0 : ℝ) ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  calc ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * dist ((w143472 hν t R z X).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048
        ((w143472 hν t R z X').v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048
      ≤ ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * (k * (t * E + 2)) :=
        mul_le_mul_of_nonneg_left (hc.trans (w423081.trans hsum)) w666504
    _ = e + 2 / t + Λ * w001460 τ S := by
        rw [hE]
        push_cast
        field_simp
        ring

end One

section w200342

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w576979 (ρ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) : v974137 (v243971 ρ q' y) S (2 * ρ) 0 := by
  intro X X' hX hX' τ w551961 hτ1 hpr
  obtain ⟨A₁, hA, hind⟩ := w264918 (∀ α, ZMod (q α)) (hX.1.v908891 hX'.1)
  let c : (∀ α, ZMod (q' α)) → ∀ α, ZMod (q α) := fun x α => ((x α).val : ZMod (q α))
  let B : w131897 → ∀ α, ZMod (q α) := fun o => A₁ o + c (X o)
  have hB : w369767 B ∧ Indep B (v908891 X X') :=
    Indep.w381272 hA hind fun p => Equiv.addRight (c p.1)
  let A₂ : w131897 → ∀ α, ZMod (q α) := fun o => B o - c (X' o)
  have hA₂ : w369767 A₂ ∧ Indep A₂ (v908891 X X') :=
    Indep.w381272 hB.1 hB.2 fun p => Equiv.subRight (c p.2)
  have w493827 : w369767 (v908891 X A₁) :=
    w250976.2 ⟨hX, hA, (hind.mono (w063112.w656511 _) (w063112.w918754 X X')).symm⟩
  have w118773 : w369767 (v908891 X' A₂) :=
    w250976.2 ⟨hX', hA₂.1,
      (hA₂.2.mono (w063112.w656511 _) (w063112.w240671 X X')).symm⟩
  show dist ((push (w690944 ρ q' y)).Y X) ((push (w690944 ρ q' y)).Y X') ≤ 0 + 2 * ρ * w001460 τ S
  rw [w870069 _ X A₁ w493827, w870069 _ X' A₂ w118773]
  have hf := w674676 ((w690944 ρ q' y).fix _ w493827)
  have hf' := w674676 ((w690944 ρ q' y).fix _ w118773)
  rw [← w849039.w507686 (W := w.A.tow058570) hind (w063112.w918754 X X') hf,
    ← w849039.w507686 (W := w.A.tow058570) hA₂.2 (w063112.w240671 X X') hf']
  refine (w849039.w207485 _ _ _).trans ?_
  have w754174 : (fun o => w961946 (A₂ o) (X' o)) = fun o => w961946 (A₁ o) (X o) := by
    funext o α
    simp only [w961946, A₂, B, c, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
  show dist (y.Y (fun o => w961946 (A₁ o) (X o)) ⊞₂ ρ • w851296 w.A.tow058570 fun o => A₁ o)
      (y.Y (fun o => w961946 (A₂ o) (X' o)) ⊞₂ ρ • w851296 w.A.tow058570 fun o => A₂ o) ≤ _
  rw [w754174]
  refine (w903466.w933315 _ _ _ _).trans ?_
  rw [dist_self, zero_add, w903466.v039638]
  have hcard : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  have hrange : ∀ Z : w131897 → ∀ α, ZMod (q α), (Set.range Z).ncard ≤ Fintype.card (∀ α, ZMod (q α)) := by
    intro Z
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have w975281 : (v780494 fun o => A₁ o ≠ A₂ o) ≤ τ := by
    refine le_trans (v724198.w344807 fun o ho => ?_) hpr
    intro hx
    apply ho
    simp only [A₂, B, hx, add_sub_cancel_right]
  have hF := w883580.w301022 w.A.tow058570 hA.1 hA₂.1.1 (hrange A₁) (hrange A₂) w551961 hτ1 w975281
  rw [hcard] at hF
  have hk := w815182 (h := Real.log (∏ α, (q α : ℝ))) w551961 hS
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  calc (ρ : ℝ) * dist (w851296 w.A.tow058570 fun o => A₁ o) (w851296 w.A.tow058570 fun o => A₂ o)
      ≤ ρ * (2 * w001460 τ (Real.log (∏ α, (q α : ℝ)))) := mul_le_mul_of_nonneg_left hF hρ
    _ ≤ ρ * (2 * w001460 τ S) := by gcongr
    _ = 0 + 2 * ρ * w001460 τ S := by ring

theorem w019955 (ρ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) (hS' : Real.log (∏ α, (q' α : ℝ)) ≤ S)
    (hq : ∑ α, (q'' α : ℝ) / q' α ≤ 1) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => w961946 a d) (v243971 ρ q' y)
      (w889322.v361912 fun α => (w889322.w780036 ρ : w889322 w (ZMod (q'' α))))
      (2 * ρ * w001460 (∑ α, (q'' α : ℝ) / q' α) S) :=
  w712561.w663962 ρ y hS

end w200342

end v477383

end w920300
