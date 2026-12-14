module
public import P.M69161
public import P.M86804
public import P.M90683
public import P.M76872
public import P.M33814

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : v921748 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (w963359 : w005550 (h.A.pl p.1.P).T h.ω p.1.P p.1.v113605 u f)

theorem w958253 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    w322504.w553964 (M := (h.A.res p.1.P).M) (h.w858548 p.1.ι S) = w322504.w553964 S := by
  haveI : p.1.v113605.IsPrime := RingHom.ker_isPrime p.1.ι
  obtain ⟨d⟩ := w018710.v221347 h p.2 p.1.v113605 (w575112 p.1.ι)
  have e1 := w829381.w213513 h p d.w963359 d.ε d.hε d.w316566 d.hε0 d.hu d.hu' d.hcard
    (1 : Matrix κ κ (𝓞 L)) S
  rw [Matrix.map_one _ (map_zero _) (map_one _), v747052.Sub.v117787, v747052.Sub.v117787,
    OrderIso.apply_symm_apply] at e1
  rw [e1]
  exact (h.w817416 p d.w963359 d.ε d.hε d.w316566 d.hε0 d.hu d.hu' d.hcard S).2

theorem w545111 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    w322504.w553964 (M := (h.A.res p.1.P).M) ((h.w858548 p.1.ι S).map (t.map p.1.ι)) =
      w963359.T'.v857391 (w963359.iso κ' (((w963359.iso κ).symm (h.w112163 p w963359 S)).map t)) := by
  exact w829381.w213513 h p w963359 ε hε w316566 hε0 hu hu' hcard t S

theorem w552276 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.res p.1.P).M.rel (h.w858548 p.1.ι (S.map (toF t))) ((h.w858548 p.1.ι S).map (t.map p.1.ι)) ≤
      w963359.T'.rel (h.w112163 p w963359 (S.map (toF t))) (w963359.iso κ' (((w963359.iso κ).symm (h.w112163 p w963359 S)).map t)) := by
  set Y := h.w858548 p.1.ι (S.map (toF t)) with w850221
  set Z := (h.w858548 p.1.ι S).map (t.map p.1.ι) with w508491
  set B' := h.w112163 p w963359 (S.map (toF t)) with hB'
  set X := w963359.iso κ' (((w963359.iso κ).symm (h.w112163 p w963359 S)).map t) with w836095
  have w655231 : Z ≤ Y := h.w777229 p.1.ι p.2 t S
  have w081924 := (h.A.res p.1.P).M.rel_add (bot_le : (⊥ : (h.A.res p.1.P).M.tov747052.Sub κ') ≤ Z) w655231
  have w482099 : (h.A.res p.1.P).M.rel Y Z ≠ ⊤ := w322504.w306537 Y Z
  have w179284 : (h.A.res p.1.P).M.rel Z ⊥ ≠ ⊤ := w322504.w306537 Z ⊥
  have w106592 : w322504.w553964 (M := (h.A.res p.1.P).M) Y = ((h.A.res p.1.P).M.rel Y Z).toReal +
      w322504.w553964 (M := (h.A.res p.1.P).M) Z := by
    change ((h.A.res p.1.P).M.rel Y ⊥).toReal = _ + ((h.A.res p.1.P).M.rel Z ⊥).toReal
    rw [w081924, ENNReal.toReal_add w482099 w179284]
  have hY : w322504.w553964 (M := (h.A.res p.1.P).M) Y = w963359.T'.v857391 B' := by
    rw [w850221, h.w958253 p (S.map (toF t))]
    exact (h.w817416 p w963359 ε hε w316566 hε0 hu hu' hcard (S.map (toF t))).2.symm
  have w512847 : w322504.w553964 (M := (h.A.res p.1.P).M) Z = w963359.T'.v857391 X :=
    w829381.w213513 h p w963359 ε hε w316566 hε0 hu hu' hcard t S
  have hXC : X ∈ w963359.T'.C κ' := w963359.w859572 t _ (h.w817416 p w963359 ε hε w316566 hε0 hu hu' hcard S).1.1
  have hcf : w963359.T'.rel X (w963359.T'.w857491 1 (w963359.T'.o.pow κ')) ≠ ⊤ := w790957.w440189 hXC 1
  have w631905 := w924590.w668624 _ B' X (w963359.T'.w857491 1 (w963359.T'.o.pow κ'))
  by_cases hb : w963359.T'.rel B' X = ⊤
  · rw [hb]; exact le_top
  rw [← ENNReal.toReal_le_toReal w482099 hb]
  have h1 : w963359.T'.v857391 B' ≤ (w963359.T'.rel B' X).toReal + w963359.T'.v857391 X := by
    unfold v556251.v857391
    rw [← ENNReal.toReal_add hb hcf]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hcf⟩) w631905
  linarith

theorem w389798 {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P) {κ : Type} [Fintype κ] (i₁ i₂ : DecidableEq κ)
    (S : h.W.M.Sub κ) : (letI := i₁; h.w858548 ι S) = (letI := i₂; h.w858548 ι S) := by
  cases Subsingleton.elim i₁ i₂
  rfl

def w915798 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) : w507421 (h.w398937 p w963359 ε hε w316566 hε0 hu hu' hcard) p.1.ι (h.A.res p.1.P).M where
  ker := rfl
  w955167 := (h.A.res p.1.P).mass
  red {κ} _ := by
    classical
    exact ⟨h.w858548 p.1.ι, fun _ _ hS => h.w262759 p.1.ι hS⟩
  w884336 S := by
    classical
    exact h.w958253 p S
  w771813 := (h.w389798 p.1.ι _ _ ⊤).trans (h.w069482 p.1.ι)
  w099784 S S' := by
    classical
    exact (h.w389798 p.1.ι _ _ _).trans (h.w336354 p.1.ι p.2 S S')
  w738573 t S := by
    classical
    exact h.w777229 p.1.ι p.2 t S
  w817150 t S := by
    classical
    exact h.w552276 p w963359 ε hε w316566 hε0 hu hu' hcard t S
  w920861 t S := by
    classical
    exact h.w545111 p w963359 ε hε w316566 hε0 hu hu' hcard t S

end Ext

end w883580.Field
