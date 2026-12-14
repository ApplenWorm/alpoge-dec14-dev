module

public import P.M10520
public import P.M26956
public import P.M13752
public import P.M51577
public import P.M26407
public import P.M47483
public import P.M23622
import P.M88122
import P.M26091
import P.M74183
import P.M26108
import P.M94734
import P.M44795
import P.M52114
import P.M33476
import P.M62551
import P.M68071
import P.M35644
import P.M71103
import P.M65838
public import P.M75482

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383


section w569116

def w004295 (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -a; 0, 1]

theorem w734484 (a : ℤ) : (w004295 a).det = 1 := by
  simp [w004295, Matrix.det_fin_two]

theorem w318072 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) :
    Pairwise fun v v' => w004295 (ν v) 0 0 * w004295 (ν v') 0 1 - w004295 (ν v) 0 1 * w004295 (ν v') 0 0 ≠ 0 := by
  intro v v' h
  have h' := hν.ne h
  simp [w004295]
  omega

def w318935 {k : ℕ} (ν : Fin k → ℤ) (pt : ℤ × ℤ) : Prop :=
  Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, pt.1 - ν v * pt.2 ≠ 0

variable {Γ : Type} [Fintype Γ] {k : ℕ}

def w143472 {ν : Fin k → ℤ} (hν : Function.Injective ν) (t : ℝ≥0) (R : ℕ) (z : Fin k → w889322 w Γ)
    (X : w131897 → Γ) : w904492.v999155 w.A.M k :=
  w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
    (fun v => w904492.w381057 R (t • (z v).Y X)) R (fun v => w904492.w179018 R _)

def w358466 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → w889322 w Γ) (X : w131897 → Γ) : w.A.M.F :=
  ((k : ℝ≥0) * t)⁻¹ • ((w143472 hν t R z X).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048

theorem w134955 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → w889322 w Γ) : Eqv (w358466 hν pt t R z) := by
  intro g X hX
  have h : ∀ v, t • (z v).Y (w205776 g X) = g • (t • (z v).Y X) := fun v => by
    rw [← (z v).eqv g X hX]
    exact (smul_comm g t _).symm
  simp only [w358466, w143472]
  rw [smul_comm g, w925054.w663108]
  simp only [h]

theorem w792831 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) : (w358466 hν pt t R z X).v463997 = 0 := by
  simp only [w358466]
  rw [w560912.w064075, w560912.w432460 (w280452 w.A), mul_zero]

theorem w461155 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) : v050344 X (w358466 hν pt t R z X) :=
  (w134955 hν pt t R z).v062926 hX

def w482450 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → w889322 w Γ) : w889322 w Γ where
  Y := w358466 hν pt t R z
  eqv := w134955 hν pt t R z
  mean := w792831 hν pt t R z
  fix := w461155 hν pt t R z

end w569116

section w171535

variable {Γ Θ w223361 : Type} [Fintype Γ] [Fintype Θ] [Fintype w223361]

def v815277 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → w223361) (y : w889322 w Γ) : w889322 w Γ :=
  w145985 ρ (w062687 ρ ψ (w062687 ρ φ y))

end w171535

section w200342

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

theorem w996527 :
    v527728 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => w961946 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // w961946 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [w961946]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [w961946] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w000126 :
    v527728 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w961946 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // w961946 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [w961946]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [w961946] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem w299958 (θ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) :
    Eqv fun V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) =>
      y.Y (fun o => w961946 (V o).1 (V o).2) ⊞₂ θ • w851296 w.A.tow058570 fun o => (V o).2 := by
  intro g V hV
  have hu : w369767 fun o => w961946 (V o).1 (V o).2 := hV.comp w996527
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [w497732, smul_comm, w700113 g hL, y.eqv g _ hu]
  rfl

theorem w363052 (θ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α)))
    (V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : w369767 V) :
    (y.Y (fun o => w961946 (V o).1 (V o).2) ⊞₂ θ • w851296 w.A.tow058570 fun o => (V o).2).v463997 = 0 := by
  have hu : w369767 fun o => w961946 (V o).1 (V o).2 := hV.comp w996527
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [w560912.w115079, w560912.w064075, y.mean _ hu, w521421 _ hL, mul_zero, add_zero]

theorem w170615 (θ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α)))
    (V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : w369767 V) :
    v050344 V (y.Y (fun o => w961946 (V o).1 (V o).2) ⊞₂ θ • w851296 w.A.tow058570 fun o => (V o).2) := by
  have hu : w369767 fun o => w961946 (V o).1 (V o).2 := hV.comp w996527
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : v050344 V (y.Y fun o => w961946 (V o).1 (V o).2) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : v050344 V (w851296 w.A.tow058570 fun o => (V o).2) :=
    (w866599 hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [w497732, smul_comm, h₁ g hg, h₂ g hg]

def w607383 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : w889322 w (∀ α, ZMod (q α))) :
    w889322 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  Y V := y.Y (fun o => w961946 (V o).1 (V o).2) ⊞₂ θ • w851296 w.A.tow058570 fun o => (V o).2
  eqv := w299958 θ y
  mean := w363052 θ y
  fix := w170615 θ y

def w792382 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : w889322 w (∀ α, ZMod (q α))) :
    w889322 w (∀ α, ZMod (q α)) :=
  push (v815277 2 Prod.fst Prod.snd (w607383 θ q' y))

theorem w623444 (ρ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) :
    Eqv fun V : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) =>
      y.Y (fun o => w961946 (V o).2 (V o).1) ⊞₂ ρ • w851296 w.A.tow058570 fun o => (V o).2 := by
  intro g V hV
  have hu : w369767 fun o => w961946 (V o).2 (V o).1 := hV.comp w000126
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [w497732, smul_comm, w700113 g hL, y.eqv g _ hu]
  rfl

theorem w561760 (ρ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α)))
    (V : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : w369767 V) :
    (y.Y (fun o => w961946 (V o).2 (V o).1) ⊞₂ ρ • w851296 w.A.tow058570 fun o => (V o).2).v463997 = 0 := by
  have hu : w369767 fun o => w961946 (V o).2 (V o).1 := hV.comp w000126
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [w560912.w115079, w560912.w064075, y.mean _ hu, w521421 _ hL, mul_zero, add_zero]

theorem w352883 (ρ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α)))
    (V : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : w369767 V) :
    v050344 V (y.Y (fun o => w961946 (V o).2 (V o).1) ⊞₂ ρ • w851296 w.A.tow058570 fun o => (V o).2) := by
  have hu : w369767 fun o => w961946 (V o).2 (V o).1 := hV.comp w000126
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : v050344 V (y.Y fun o => w961946 (V o).2 (V o).1) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : v050344 V (w851296 w.A.tow058570 fun o => (V o).2) :=
    (w866599 hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [w497732, smul_comm, h₁ g hg, h₂ g hg]

def w690944 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : w889322 w (∀ α, ZMod (q α))) :
    w889322 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y V := y.Y (fun o => w961946 (V o).2 (V o).1) ⊞₂ ρ • w851296 w.A.tow058570 fun o => (V o).2
  eqv := w623444 ρ y
  mean := w561760 ρ y
  fix := w352883 ρ y

def v243971 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : w889322 w (∀ α, ZMod (q α))) :
    w889322 w (∀ α, ZMod (q' α)) :=
  push (w690944 ρ q' y)

end w200342

section Relations

variable {Γ : Type} [Fintype Γ]

def w623087 (y y' : w889322 w Γ) (e : ℝ) : Prop := ∀ X : w131897 → Γ, w369767 X → dist (y.Y X) (y'.Y X) ≤ e

def v542217 (y : w889322 w Γ) (R D o : ℝ) : Prop := ∀ X : w131897 → Γ, w369767 X → w.v090508 (y.Y X) R D o

def w790130 (y : w889322 w Γ) (R o : ℝ) : Prop :=
  ∀ X : w131897 → Γ, w369767 X → ∃ u : w.A.M.F, w032032 u R ∧ dist u (y.Y X) ≤ o

def v974137 (y : w889322 w Γ) (S Λ e : ℝ) : Prop :=
  ∀ X X' : w131897 → Γ, w369767 X → w369767 X' → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → v780494 (fun o => X o ≠ X' o) ≤ τ →
    dist (y.Y X) (y.Y X') ≤ e + Λ * w001460 τ S

end Relations


section Laws

variable {Γ Γ' Φ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ]

theorem w546029 (e : Γ' ≃ Γ) : v527728 e := by
  intro c
  have h1 : Nat.card {a // e a = c} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨e.symm c, e.apply_symm_apply c⟩, fun x =>
      Subtype.ext ((e.symm_apply_apply x.1).symm.trans (congrArg e.symm x.2))⟩
  rw [h1, one_mul, Fintype.card_congr e]

theorem w650351 : v527728 (Prod.snd : Φ × Γ → Γ) := by
  intro c
  have e : {a : Φ × Γ // a.2 = c} ≃ Φ :=
    { toFun := fun a => a.1.1
      invFun := fun x => ⟨(x, c), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem w668252 : v527728 (Prod.fst : Γ × Φ → Γ) := by
  intro c
  have e : {a : Γ × Φ // a.1 = c} ≃ Φ :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w870069 (y : w889322 w (Γ × Φ)) (X : w131897 → Γ) (U : w131897 → Φ) (h : w369767 (v908891 X U)) :
    (push y).Y X = w831599 X (y.Y (v908891 X U)) :=
  w513686 y X U h

theorem w414997 (y : w889322 w Γ) (X X' : w131897 → Γ) (hX : w369767 X) (hX' : w369767 X') :
    w225675 (y.Y X) = w225675 (y.Y X') := by
  obtain ⟨g, hg⟩ := w565168.w515402 hX hX'
  rw [← hg, ← y.eqv g X hX]
  have hip : w530770 (g • y.Y X) (g • y.Y X) = w530770 (y.Y X) (y.Y X) := w446982 g _ _
  have hsq : ∀ x : w.A.M.F, w530770 x x = w225675 x ^ 2 := fun x => by
    simp only [w530770, dist_self]; ring
  rw [hsq, hsq] at hip
  exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hip).symm

open Classical in
def w117493 (y : w889322 w Γ) : ℝ := if h : ∃ X : w131897 → Γ, w369767 X then w225675 (y.Y h.choose) else 0

theorem w865476 (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) : w117493 y = w225675 (y.Y X) := by
  have hex : ∃ X : w131897 → Γ, w369767 X := ⟨X, hX⟩
  rw [w117493, dif_pos hex]
  exact w414997 y _ _ hex.choose_spec hX

end Laws

end v477383

end w920300
