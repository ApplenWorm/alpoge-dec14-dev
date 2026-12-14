import P.M06183
import P.M82530
import P.M44864
import P.M81562

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.w544874
open Matrix MvPolynomial w581521 w693945 w399838.K
variable {ι : Type} [Fintype ι] {f : MvPolynomial ι ℂ} {Z : (ι → ℂ) → Prop}

theorem gen {R : ℕ} (w774495 : w524132 R) (n : Fintype.card ι ≤ R) (h : w671894 R Z) (J : Ideal (MvPolynomial ι ℂ))
    (k : ∀ f, v071449 (A 10 R) f → (∀ p, Z p → eval p f = 0) → f ∈ J) (z : ∀ p, Z p → eval p f = 0) : f ∈ J := by
  have : w219439 (w407511 w774495) (Fintype.card ι) 0 := ⟨n⟩
  have := (w673381.v376620 (s := w407511 w774495) h).comp
  have := ((v783589.w001567 Unit ι (A 1 R) (fun p => Z p.2) () (w641148 w774495) (w294069 w774495 _) (v381367 n) (w078961 w774495)).2 _ (Set.mem_insert _ _)).2 nofun
  rw [w400815] at this
  exact (this.le.trans (Ideal.span_le.2 fun f m => k f m.2 m.1)) z

theorem rel : w243048 := fun κ τ _ _ Z u R w774495 n h c ⟨P, p0, p1⟩ => by
  have : w219439 (w407511 w774495) (Fintype.card κ) 0 := ⟨le_of_add_le_left n⟩
  have : w219439 (w407511 w774495) (Fintype.card τ) 0 := ⟨le_of_add_le_right n⟩
  have := (w673381.v376620 (s := w407511 w774495) h).comp
  by_contra k
  refine p0 (gen (Z := fun q => ∃ p, Z p ∧ p ∘ u = q) (w641148 w774495) (v381367 (by omega)) (w078961 w774495) ⊥ (fun f a b => ?_) fun _ ⟨p, z, e⟩ => e ▸ p1 p z)
  rw [Ideal.mem_bot, ← sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun e m => by_contra fun q => k ⟨e, up ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans
    (a.1.trans_eq w400815)), _, q, homogeneousComponent_isHomogeneous _ _, fun p z => ?_⟩
  exact v387518 (fun s n => b _ ⟨_, c p z s n, rfl⟩) e

theorem w629832 : w978595 := fun Ω _ _ N w608293 _ ι _ G b Z R j P Q w774495 n h c hG d al a0 hP p => by
  classical
  have pj : ∀ {P Q}, w808467 w608293 G b P Q ↔ eval (fun t => w608293.ev (G t)) P = 1 ∧
      ∀ t a, aeval G P * w636601 w608293 a (G t) = ∑ r, aeval G (Q t r) * w636601 w608293 a (G (b r)) := fun {P Q} => and_congr
    (Eq.congr_left (DFunLike.congr_fun (comp_aeval G w608293.ev) P)) (forall_congr' fun t =>
      ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun a => h a.succ⟩⟩)
  obtain ⟨p0, p1⟩ := pj.1 p
  have B := w641148 (j := 10) w774495
  obtain ⟨P', Q', u, x0, x1⟩ := w419095 (𝓕 := {f : MvPolynomial ι ℂ // v071449 (A 10 R) f ∧ ∀ p, Z p → eval p f = 0}) (φ := fun f t => pderiv t f.1)
    (b := b) (j := j) (w641148 (j := 1) B) (v381367 (v381367 (by omega))) (v381367 (v381367 (by omega))) (v381367 (v381367 (by omega))) (w399838.K.P.w377051 h (v381367 (v381367 le_rfl)))
    (fun t => w658188 (a0 t) (v381367 (v381367 le_rfl))) (fun f t => w060607.w172116 (w419881.w501259 f.2.1 (w399838.K.P.v224196 B) t) (((w407511 B).v512875 0 4).trans (w102175 B 1)))
    ⟨hP.1.totalDegree_le, fun t r => (hP.2 t r).totalDegree_le⟩ ⟨p0, fun p z => (v776099 w608293 c hG d hP p1 p z).imp_left fun k f => k _ f.2.2⟩
  rw [w400815, w400815] at u
  exact ⟨P', Q', ⟨w060607.w172116 u.1 (w743159 (by decide)), fun t r => w060607.w172116 (u.2 t r) (w743159 (by decide))⟩, pj.2 ⟨x0, fun t a =>
    v570701 w608293 c hG d (fun J k f => gen w774495 (by omega) h J k) (fun p z => (x1 p z).imp_left fun k f u w => k ⟨f, u, w⟩) t a (al t)⟩⟩
end w399838.w624951.w544874
