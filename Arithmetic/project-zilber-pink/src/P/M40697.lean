module

public import P.M47483
import P.M95702
import P.M71103

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}

private theorem w304125 (x y : w775528 (w143928.v122109 K) M) (T : Finset K) :
    w775528.v201174 (x ⊔ y) + w775528.v201174 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (w775528.ev (s : OnePoint K) x ⊓ w775528.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤
      w775528.v201174 x + w775528.v201174 y := by
  have h := w775528.drop x y (T.map ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩)
  rw [Finset.sum_map] at h
  exact h

private def push (φ : M.tov747052.Hom M.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M) (φ.app Unit A) = w322504.w553964 A) :
    BoundedLatticeHom (w775528 (w143928.v122109 K) M) (w775528 (w143928.v122109 K) M) where
  toFun := w775528.hom φ hφ
  map_sup' := w775528.w645784 φ hφ
  map_inf' := w775528.w646605 φ hφ
  map_top' := w775528.w400185 φ hφ
  map_bot' := w694147.w974805 (by rw [w775528.w806261, w694147.val_bot])

private theorem w146008 (c : w569116 M) (s : K) (a : ℝ) :
    w775528.ev (s : OnePoint K) ((c.w034975 (w143928.v122109 K) 0).step a) = (c.v892529 (s, 1)).step a := rfl

private theorem w051985 (c : w569116 M) :
    ∫⁻ a, w775528.v201174 ((c.w034975 (w143928.v122109 K) 0).step a) ≤ ENNReal.ofReal c.v201174 := by
  obtain ⟨fin, le⟩ := c.w601979 (Λ := w143928.v122109 K) 0
  simp only [w143928.Q, pow_zero, Nat.cast_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem w263436 (s : OnePoint K) (U : M.Sub Unit) (x : w775528 (w143928.v122109 K) M) :
    w775528.v748064 s (w560912.v777704 U) x = val (U ⊓ w775528.ev s x) := by
  rw [w775528.w460896 s (a := 0) (w560912.w810909 U le_rfl)
    (fun b hb => w560912.w768250 U (by linarith)), w560912.w229852]
  exact congrArg val (inf_comm _ _)

private theorem w634111 {k : ℕ} (D : v999155 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = w560912.v777704 (U v)) (hg : ∀ v, D.g v = w004295 (c v : OnePoint K))
    {x : w775528 (w143928.v122109 K) M} (hx : w775528.v201174 x ≠ ∞) :
    ∑ v, val (U v ⊓ w775528.ev (c v : OnePoint K) x) - (w775528.v201174 x).toReal ≤
      w530770 (w560912.v777704 x) (D.v565840.w034975 (w143928.v122109 K) 0) := by
  classical
  set nd : Fin k → OnePoint K := fun v => c v
  have inj : nd.Injective := OnePoint.coe_injective.comp fun v w e => by
    by_contra w713276
    exact D.w560302 w713276 (by rw [hg, hg, e, mul_comm])
  have key : ∀ v, Function.extend nd D.z 0 (nd v) = w560912.v777704 (U v) :=
    fun v => (inj.extend_apply _ _ v).trans (hz v)
  have h := (D.w882868 (w143928.v122109 K) (Finset.univ.image nd) _ nd (by simp)
    (fun v => by rw [v999155.v957874, hg]; exact (w068609 _ _).2 rfl)
    fun v => (hz v).trans (key v).symm).v745285 hx
  rw [Finset.sum_image fun v _ w _ e => inj e] at h
  simpa only [key, w263436] using h

theorem w579453 {K : Type} [Field K] [Infinite K] (M : w322504.{0} K) (hM : M.v296260 = 1) :
    Nonempty (w326873 M hM) :=
  ⟨{ S := w775528 (w143928.v122109 K) M, w263693 := w775528.w948958.trans hM
     ev := fun s => w775528.ev (s : OnePoint K)
     w415611 := fun s => w775528.w415611 (s : OnePoint K)
     w450188 := fun s => w775528.w040380 (s : OnePoint K)
     w220534 := w775528.w871293 (w143928.v122109 K) M
     w688575 := fun _ _ => rfl
     dg := w775528.v201174
     w537502 := fun U => w775528.w537502 U
     w930467 := w775528.w930467
     drop := w304125
     push := fun φ hφ => ⟨push φ (hφ Unit), w775528.w806261 φ (hφ Unit), fun _ _ => rfl,
       w775528.w642733 φ (hφ Unit)⟩
     hn := fun D => ⟨D.v565840.w034975 (w143928.v122109 K) 0, fun s a => w146008 _ s a, w051985 _,
       fun U c hz hg _ hx => w634111 D U c hz hg hx⟩ }⟩

end w357961.w080701
