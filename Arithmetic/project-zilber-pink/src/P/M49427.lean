import P.M98954
import P.M86607
import P.M23623
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix w063846 K
open w933418 (w940399 v159054 v083616 w467740 w605271 w289150)
section
variable {n l m : ℕ} {H : w692049.w555103 n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q P' Q' : w300491 e} {y y' : w295602 D.n ℝ}
  {a u η : w427199 D.n (w119390 p)} {c : w289150 e.w C e.s 3} {h : w427199 e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (h3 : 3 < p) (fn : w365847) (G : w161820 e τ τ')
include h3 fn G
omit h3 fn G
theorem w499152 (grp : w843167) (fn : w365847) : w507043 := fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, w792351, w172155, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := w995517 h3 fn w172155
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (w648601 h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨w637359 h3 fn G s s', w938022 h3 fn G s s', w075137 h3 fn G s s'⟩, fun η g => w231661 h3 fn G (w283741 w792351) s (G2 g),
    w984541 s _ (co f), fun P'' s' => by rw [pow_succ']; exact w072737 h3 fn G G' s s', fun h b => w296984 h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
end w581521.w380013.A
