module
public import P.M76217
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w374404
open w351061 NumberField MvPolynomial Module Matrix w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w214750

theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : w536890 e t) (he : e ≤ e') :
    w536890 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, w586498 hb he, hz⟩

theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x :=
  w211533 h hg

theorem w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : w739731 e r t) (he : e ≤ e') (hr : r ≤ r') : w739731 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem w247473 {τ K : Type} [Field K] {g g' : ℕ} {y : τ → K} {S : Finset K} (h : w133511 g y S) (hg : g ≤ g') :
    w133511 g' y S :=
  ⟨h.1.trans hg, fun x hx => w968506 (h.2 x hx) hg⟩

theorem w961805 {τ K F : Type} [Field K] [Field F] {e e' : ℕ} {y : τ → K} {z : v294081 K F}
    (h : w845992 e y z) (he : e' ≤ e) : w845992 e' y z :=
  fun f hf => h f (w968506 hf he)

namespace w289150
variable (X : w289150)

theorem w666759 {g g' : ℕ} (h : X.v074912 g) (hg : g ≤ g') : X.v074912 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg,
    ⟨fun j => w968506 (h.size.1 j) hg, fun l => w968506 (h.size.2.1 l) hg,
      fun i => w968506 (h.size.2.2 i) hg⟩⟩

theorem w119990 {N : ℕ} {J : ℝ} (h : X.v665907 N J) : 0 ≤ J :=
  (Nat.cast_nonneg N).trans h.1

theorem w582527 {g g' : ℕ} {J : ℝ} (h : X.w639170 g J) (hg : g ≤ g') (w513829 : 0 ≤ J) : X.w639170 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) w513829
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

theorem w121881 {N N' : ℕ} {J : ℝ} (h : X.v665907 N J) (hN : N' ≤ N) : X.v665907 N' J := by
  refine ⟨(Nat.cast_le.mpr hN).trans h.1, fun k => le_trans ?_ (h.2 k)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (w552000 _)

theorem w594278 {g g' e e' : ℕ} {J : ℝ} (h : X.w131981 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.w131981 g' e' J :=
  ⟨w666759 X h.1 hg, w582527 X h.2.1 hg (w119990 X h.2.2.1), w121881 X h.2.2.1 he,
    w961805 h.2.2.2 he⟩

theorem w129896 {g g' : ℕ} {Φ : Finset X.K} (h : X.w302273 g Φ) (hg : g ≤ g') : X.w302273 g' Φ :=
  ⟨w247473 h.1 hg, h.2⟩

theorem w522612 {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : X.w026923 g v) (hg : g ≤ g') :
    X.w026923 g' v :=
  ⟨h.1, h.2.1, fun a i => w968506 (h.2.2 a i) hg⟩

theorem w607068 {g g' r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (h : X.w901989 g v)
    (hg : g ≤ g') : X.w901989 g' v :=
  ⟨w522612 X h.1 hg, h.2⟩

theorem w420007 {e e' : ℕ} {r r' : ℝ} (h : X.w069332 e r) (he : e ≤ e') (hr : r ≤ r') : X.w069332 e' r' :=
  h.imp (fun h => w211533 h he) fun h => w652693 h he hr

theorem w214810 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w with
  | none => exact Real.exp_le_exp.mpr h
  | some q => exact le_rfl

theorem w675670 {E : Finset Nat.Primes} {Φ : Finset X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    {Λ Λ' : ℝ} (h : X.w794445 E Φ v Λ) (hΛ : Λ ≤ Λ') : X.w794445 E Φ v Λ' := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun w f hf ha a => (hb w f hf ha a).trans (w214810 hΛ w)⟩

theorem w534579 (mono : w625587) {G G' : ℕ → ℕ} (values : w189488 G) (hG : w767388 G) {g g₁ k : ℕ}
    {J : ℝ} (hg₁ : g ≤ g₁) (hk : g₁ ≤ G^[k] g) (hG' : ∀ b ≥ g, G^[k + 1 + 3] b ≤ G' b) (h : X.w262278 G' g J) :
    X.w131981 g₁ (G g₁) J := by
  have hle : g₁ ≤ G g₁ := (w767388.v269580 hG g₁).le
  have hk' : G g₁ ≤ G^[k + 1] g := by
    rw [Function.iterate_succ_apply']; exact hG.1 hk
  have hd := mono G G' X g (G g₁) (k + 1) J hG (hg₁.trans hle) hk' hG' h
  have hr := (values X (G g₁) J).1 hd
  exact ⟨w666759 X h.1 hg₁, w582527 X h.2.1 hg₁ (w119990 X hr.2.2.1), hr.2.2.1, hr.2.2.2⟩

def w328027 (hy : AlgebraicIndependent ℚ X.y) : w198150 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hy⟩

def w101874 {g : ℕ} (h : X.v074912 g) : w198150 := w328027 X h.indep

end w289150
end w439130.v262029.w374723.w374404
