module
public import P.M38405
public import Mathlib.FieldTheory.Fixed

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w174872
open Module

variable {g M : ℕ}

theorem w237770 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    w443008 τ (q + q') = w443008 τ q + w443008 τ q' := by
  simp only [w443008, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

def w854715 (a : v752461 g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem w955806 [NeZero (M ^ 2)] (a : v752461 g M) : (fun j => ((w854715 a j : ℤ) : ZMod (M ^ 2))) = a := by
  funext j
  simp [w854715]

section Group
variable {E H : Type} [Field E] [Algebra w687479 E] [AddCommGroup H] (Θ : w510663 E H)

theorem w635194 (y : E) : Θ.t 0 y = y := by
  have h := Θ.w476676 0 0 y
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem w002507 {a b : H} (h : ∀ y, Θ.t a y = Θ.t b y) : a = b := by
  have h0 : ∀ y, Θ.t (a - b) y = y := fun y => by
    have h1 := Θ.w476676 b (a - b) y
    rw [add_sub_cancel, h] at h1
    exact ((Θ.t b).injective h1).symm
  exact sub_eq_zero.1 (Θ.faithful _ h0)

end Group

public theorem w623687 : w814312 := by
  classical
  intro w204204 _ w403742 _ g M hM τ hEven hτ E _ _ x hx Θ Λ G z ev σ w hT hR hz w248070
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have w646646 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM2 : ((M : ZMod (M ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨-, w155384, -, -⟩ := w403742 g M hM τ hEven hτ E x hx z ev hz
  have hw : w078688 τ x w ((σ : ℂ →ₐ[w687479] ℂ).comp ev) := (w155384 σ w).1 w248070
  obtain ⟨w001404, -, w229796, -⟩ := w403742 g M hM τ hEven hτ E x hx w _ hw
  constructor
  · intro hfix
    obtain ⟨a, haG, ha⟩ : ∃ a ∈ G, (σ : ℂ →ₐ[w687479] ℂ).comp ev = ev.comp (Θ.t a : E →ₐ[w687479] E) := by
      obtain ⟨w763299, w102971⟩ := w204204 E (v752461 g M) Θ
      obtain ⟨Fg, hFg⟩ := w763299 G
      have w759487 : Θ.w306833 ⊥ (AlgHom.id w687479 E) := fun y => by simp [w635194]
      obtain ⟨_, hrank, -⟩ := w102971 Fg E ⊥ G (AlgHom.id w687479 E) Fg.val bot_le w759487 hFg (fun _ => rfl)
      rw [AddSubgroup.relIndex_bot_left] at hrank
      letI : Algebra Fg ℂ := ((ev : E →+* ℂ).comp (algebraMap Fg E)).toAlgebra
      let ι : E →ₐ[Fg] ℂ := { (ev : E →+* ℂ) with commutes' := fun _ => rfl }
      let ρ : E →ₐ[Fg] ℂ := { ((σ : ℂ →ₐ[w687479] ℂ).comp ev : E →+* ℂ) with
        commutes' := fun c => hfix _ ((hFg _).1 ⟨c, rfl⟩) }
      let w055576 : G → (E →ₐ[Fg] E) := fun a => { (Θ.t a : E →+* E) with
        commutes' := fun c => (hFg _).1 ⟨c, rfl⟩ a a.2 }
      by_contra w713276
      push_neg at w713276
      let f : Option G → (E →ₐ[Fg] ℂ) := fun o => o.elim ρ fun a => ι.comp (w055576 a)
      have key : ∀ a : G, ρ ≠ ι.comp (w055576 a) := fun a h => w713276 a a.2 (AlgHom.ext fun y => DFunLike.congr_fun h y)
      have hf : Function.Injective f := by
        rintro (_ | a) (_ | b) h
        · rfl
        · exact absurd h (key b)
        · exact absurd h.symm (key a)
        · congr 1
          exact Subtype.ext (w002507 Θ fun y => (ev : E →+* ℂ).injective (DFunLike.congr_fun h y))
      have hcard := ((linearIndependent_toLinearMap Fg E ℂ).comp f hf).fintype_card_le_finrank
      rw [Module.finrank_linearMap_self, hrank, Fintype.card_option, Nat.card_eq_fintype_card] at hcard
      omega
    have w573381 := hT.value (w854715 a) z ev hz
    rw [w955806, ← ha] at w573381
    obtain ⟨m, hm⟩ := (w229796 _).1 w573381
    refine (hR (w - z)).2 ⟨fun j => w854715 a j + (M : ℤ) ^ 2 * m j, ?_, ?_⟩
    · have e : w - z = w443008 τ (fun j => (w854715 a j : ℚ) / M) + w443008 τ (fun j => (M : ℚ) * m j) := by
        rw [← hm]; abel
      rw [e, ← w237770]
      congr 1
      funext j
      simp only [Pi.add_apply]
      push_cast
      field_simp
    · convert haG using 1
      funext j
      simp [w854715, hM2]
  · intro hΛ y hy
    obtain ⟨n, hn, w396298⟩ := (hR (w - z)).1 hΛ
    have w573381 := hT.value n z ev hz
    have hzw : z + w443008 τ (fun j => (n j : ℚ) / M) = w := by rw [← hn]; abel
    rw [hzw] at w573381
    have h := DFunLike.congr_fun (w001404 _ w573381) y
    simp only [AlgHom.comp_apply, AlgHom.coe_coe] at h
    rw [AlgEquiv.coe_algHom, hy _ w396298] at h
    exact h.symm

end w174872
end w439130.w611278.Dual
