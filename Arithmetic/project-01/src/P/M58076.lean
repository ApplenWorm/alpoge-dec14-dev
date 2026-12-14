import P.M93984
import P.M72272
import P.M26928
import P.M82185
import P.M50604
set_option autoImplicit false
noncomputable section
namespace w675311.B
open MvPolynomial w341306 w811975
theorem w811975.w290733 {N : ℕ} {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra L F] {O : ValuationSubring Ω} {π : O.comap (algebraMap L Ω)}
    [IsDiscreteValuationRing (O.comap (algebraMap L Ω))] (ir : Irreducible π) {J : Ideal (v288669 N (O.comap (algebraMap L Ω)))} {y : Fin N → F} {V : ValuationSubring F} (g : w549286 π J y V)
    {l : Fin N} (one : y l = 1) {σ : Ω → Ω} (i : w827422 O σ) {A : F ≃+* F} (hy : ∀ i, A (y i) = y i)
    (h : ∀ c, ∃ c', σ (algebraMap L Ω c) = algebraMap L Ω c' ∧ A (algebraMap L F c) = algebraMap L F c') : (∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V) ∧ w827422 V A := by
  have m : ∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V := fun c hc => by simpa using (g.2.2.1 (C ⟨c, hc⟩) 0 l (isHomogeneous_C _ _)).1
  refine ⟨m, w967193 hy (fun c hc => ?_) (fun f r hf => by simpa only [one, one_pow, div_one] using g.2.2.1 f r l hf) g.2.2.2⟩
  obtain ⟨c', a, b⟩ := h c
  rw [b, ← map_sub]
  exact v277543 ir g.2.1.2.1 m (by rw [map_sub, ← a]; exact i _ hc)
theorem w699912 : w639336 → w737261 → w744221 → w599392 → w520513 → w976624 → w361752 := by
  intro o w733344 _ ge w884060 tt N n d K Ω R _ _ _ _ _ _ _ _ S I I' x x' O σ α β w113447 w726247 f f' u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [Nat.cast_mul, map_mul] at u
  have n1 := fun a : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O a)
  replace u := And.intro ((v791575 O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_right' (n1 _))))) ((v791575 O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_left' (n1 _)))))
  rcases (o.w927024.2 K).1 (O.comap (algebraMap K Ω)) with e | ⟨v, e⟩
  · have s : ∀ c, σ c = c := fun c => (O.mem_or_inv_mem c).elim (fun a => sub_eq_zero.1 (triv e (i c a))) fun a => inv_injective ((map_inv₀ σ c).symm.trans (sub_eq_zero.1 (triv e (i _ a))))
    exact (w811975.ext (β := .refl R) f.2 (fun c => (h c).1.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).1)).trans
      (w811975.ext (β := .refl R) f'.2 (fun c => (h c).2.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).2)).symm
  have w573381 : v ∉ S := fun m => (o.w927024.2 K).2 S v m ((v791575 _).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.2.1), natCast_mem _ _, by
    rw [← e, ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.2.2.2⟩)
  obtain ⟨J, z, l, m, w942729, w068183, one, fx, t, hz⟩ := w043498 o.move o.w298628 o.w727006 (fun _ _ a => w778720.w443571 a) w113447 w573381 f (α := α) (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', w710186, -, one', fx', t', hz'⟩ := w043498 o.move o.w298628 o.w727006 (fun _ _ a => w778720.w443571 a) w726247 w573381 f' (α := β) (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  rw [← e] at w942729 w710186
  obtain ⟨L, F, _, _, _, _, _, _, _, j, y, y', A, B, hj, ⟨rfl, ty, hA⟩, ⟨rfl, ty', hB⟩, hc, w857491, fin⟩ := v467982 t t' h fx fx'
  have : NumberField L := NumberField.of_module_finite K L
  replace one : y l = 1 := j.injective (one.trans (map_one j).symm)
  replace one' : y' l' = 1 := j.injective (one'.trans (map_one j).symm)
  have w269440 : IsDiscreteValuationRing (O.comap (algebraMap L Ω)) := by
    obtain ⟨w, q⟩ := ((o.w927024.2 L).1 (O.comap (algebraMap L Ω))).resolve_left fun q => (w630540 v).2 (by
      rw [← e, IsScalarTower.algebraMap_eq K L Ω, ← ValuationSubring.comap_comap, q]; rfl)
    rw [q]
    exact (w630540 w).1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible (O.comap (algebraMap L Ω))
  obtain ⟨a1, a2, a3⟩ := v105279 o.sat o.field o.closure o.w727006 hj O m w942729 one ty hz
  obtain ⟨w747348, w583709, w462446⟩ := v105279 o.sat o.field o.closure o.w727006 hj O m' w710186 one' ty' hz'
  obtain ⟨w627172, w362351⟩ := w811975.v924429 o.gen o.field (w348774 o.tov119115 o.tow005902 o.w747954) (w494840 o.tov119115 o.tow005902) w733344 m w068183 (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨V, g⟩ := ge N n d L F _ π _ y w269440 ir a1 a2 a3
  obtain ⟨V', g'⟩ := ge N n d L F _ π _ y' w269440 ir w747348 w583709 w462446
  obtain rfl := w884060 N n d L F _ π _ y w269440 ir a1 a2 a3 d _ y' V V' w747348 w583709 w462446 w627172 w362351 g g'
  obtain ⟨w575652, iA⟩ := w811975.w290733 ir g one i hA fun c => (hc c).imp fun _ a => ⟨a.1, a.2.1⟩
  obtain ⟨-, w571457⟩ := w811975.w290733 ir g' one' i hB fun c => (hc c).imp fun _ a => ⟨a.1, a.2.2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  refine fin (tt F V _ _ _ g.1 g.2.1 ((hc π).elim fun c a => A.symm_apply_eq.2 (a.2.2.trans a.2.1.symm)) (w972899 iA w571457) w857491
    ((v791575 V).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.1.1), natCast_mem _ _, ?_⟩))
  rw [← map_natCast (algebraMap L F), ← map_inv₀]
  exact w575652 _ (by rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.1.2.2)
end w675311.B
