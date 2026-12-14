import P.M02876
import P.M35356

set_option autoImplicit false
noncomputable section
open MvPolynomial IsLocalRing

namespace w675311.W

theorem w447439.w053718 {N c : ℕ} {A k J : Type} [CommRing A] [CommRing k] (φ : A →+* k) (x : Fin N → k) (G : J → v288669 N A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (v015178 G ι κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))).det := (eval₂Hom φ x).map_det _

theorem w324904 : v119115 → w341306.w618655.w087046 → v602443 → w850430 → w640844 := by
  rintro o - lw ⟨c, cc, h⟩
  refine ⟨c, cc, fun σ => ⟨(h σ).1, fun N n d a b K _ _ O I s m w942729 q G _ hG => ?_⟩⟩
  have key : ∀ (k : Type) [Field k] (φ : O →+* k) x, w662836 (gen G) φ x → w662836 (I.comap (map O.subtype)) φ x ∧
      ∃ (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), eval₂ φ x (v015178 G ι κ) ≠ 0 := by
    intro k _ φ x hx
    obtain ⟨L, _, w809109, _, O', f, y, hf, hy⟩ := w447439.v485645 O φ x
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    have w237090 : v609327 I = I := by
      have e : I = v609327 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
      exact ((congrArg v609327 e).trans (o.sat N K _).2.1).trans e.symm
    have m' : w887255 n d a b (I.map (map (algebraMap K L))) := by
      have := ((o.sat N K I).2.2.2.2.2.2 L (algebraMap K L)).2.2.2.2 n d a b m
      rwa [(o.field N K L I).2.1, w237090] at this
    have cl := (o.closure N K L O O' f I hf).2
    have r := (h σ).2 N n d a b L O' _ s m' (by rw [cl]; exact ((lw N n O _).2 w942729).2.1 O' f) w809109 y
    rw [cl] at r
    have ev : ∀ g, eval₂ (residue O') y (map f g) = 0 ↔ eval₂ φ x g = 0 := fun g => by rw [eval₂_map]; exact hy g
    have w357546 : ∀ g ∈ (I.comap (map O.subtype)).map (map f), g.IsHomogeneous (c σ) → ∃ u : Fin q → O', ∑ j, u j • map f (G j) = g := fun g hg d' =>
      w447439.w382262 f (fun p hp => (hG _).2 ⟨by
        rw [Ideal.mem_comap, ← w447439.w440814]
        exact ((lw N n K I).1 d a b m).2.1 _ hp _, homogeneousComponent_isHomogeneous ..⟩) hg d'
    have w253539 : y ≠ 0 := fun e => hx.1 (funext fun i => by
      have := hy (X i)
      rw [eval₂_X, eval₂_X, e] at this
      exact this.1 rfl)
    obtain ⟨on, G', κ, hG', w544947⟩ := r w253539 fun g hg d' => by
      obtain ⟨u, rfl⟩ := w357546 g hg d'
      rw [eval₂_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_eq_C_mul, eval₂_mul, (ev _).2 (hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)), mul_zero]
    refine ⟨⟨hx.1, fun g hg => (ev g).1 (on.2 _ (Ideal.mem_map_of_mem _ hg))⟩, ?_⟩
    choose u hu using fun j => w357546 _ (hG' j).1 (hG' j).2
    obtain ⟨ι, hι⟩ := w447439.w581994 (fun i l => residue O' (u i l)) (fun l j => eval₂ ((residue O').comp f) y (pderiv (κ j) (G l))) fun e => w544947 (by
      refine (w447439.w053718 (residue O') y G' id κ).trans (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) e)
      rw [Matrix.of_apply, Matrix.of_apply, id, ← hu i]
      exact w447439.v493246 f (residue O') y (u i) G (κ j))
    exact ⟨ι, κ, fun e => hι ((w447439.w053718 ((residue O').comp f) y G ι κ).symm.trans ((hy (v015178 G ι κ)).2 e))⟩
  exact ⟨fun k _ φ x hx => (key k φ x hx).2, fun k _ φ x hx => (key k φ x hx).1⟩

end w675311.W
