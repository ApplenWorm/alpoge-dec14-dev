import P.M32477
set_option autoImplicit false

namespace w675311.D
open MvPolynomial IsLocalRing
theorem w879315.on {N : ℕ} {A B k : Type} [CommRing A] [CommRing B] [Field k] (ψ : A →+* B) (J : Ideal (v288669 N A)) (φ : B →+* k) (x : Fin N → k) : w662836 (J.map (map ψ)) φ x ↔ w662836 J (φ.comp ψ) x :=
  and_congr_right fun _ => (Ideal.map_le_iff_le_comap (f := map ψ) (I := J) (K := RingHom.ker (eval₂Hom φ x))).trans (forall₂_congr fun f _ => Eq.congr_left (eval₂_map ψ x φ f))
theorem w488446 : w591775 → w992467 → w533473 → w930752 → w255632 → w187943 → w264219 := by
  rintro o w592866 ⟨c, -, hc⟩ w249014 cut ge N d
  replace hc := hc (N + d)
  generalize c (N + d) = D at hc
  have w577489 : d ≤ D := (Nat.le_add_left d N).trans hc.1
  refine ⟨D, fun n a b K _ _ I m => ⟨((o.w727006 N n K I).1 d a b m).2.2 _ w577489, fun O ⟨g, w942729⟩ => ⟨g, ?_⟩⟩⟩
  have m' : w887255 n d a b (move g I) := (o.w298628 N n a b K I g).2 d m
  obtain ⟨G, e⟩ := (w592866 N D K O (move g I)).1
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ (move g I).comap (map O.subtype) ∧ f.IsHomogeneous D} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  obtain ⟨rk, on⟩ := hc.2 N n d a b K O _ le_rfl m' w942729 _ G e
  obtain ⟨w747348, -, w583709, -⟩ := (o.gen N O _ G).2.2.2 _ (residue O)
  have st := cut N n d a b K O _ m' w942729 _ D G g1 (w249014 N n _ _ _ (w910061 (residue O) G) (((o.w727006 N n O _).2 w942729).2.1 _ (residue O)) (fun j => Ideal.mem_map_of_mem _ (g1 j).1) ((w583709 _).1 rk)
    fun k _ φ x h => (w879315.on _ _ φ x).2 (on k φ x ((w879315.on _ _ φ x).1 (w747348 ▸ h)))).2
  refine ⟨fun f => ?_, w942729.integral, ge N n D a b K O _ (((o.w727006 N n K _).1 d a b m').2.2 _ w577489) w942729 _ G (fun j => (g1 j).2) rk st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm
end w675311.D
