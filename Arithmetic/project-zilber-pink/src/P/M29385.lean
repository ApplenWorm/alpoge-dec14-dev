import P.M59887
import P.M79938

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w472507
open Matrix w581521.L
open w581521.w234091.w475849 hiding v468098

theorem w581994 {n : ℕ} (T : Set (w295602 n ℤ)) (h : ∀ b : w295602 n ℚ, (∀ t ∈ T, b ⬝ᵥ w684624 t = 0) → b = 0) : ∃ A : w427199 n ℤ, (∀ i, A i ∈ T) ∧ A.det ≠ 0 := by
  obtain ⟨s, a, e, i⟩ := exists_linearIndependent ℚ (w684624 '' T)
  have t : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) := top_le_iff.2 (by_contra fun n => by
    obtain ⟨f, w085608, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    rw [Subtype.range_val, e] at l
    refine w085608 ((Pi.basisFun ℚ _).ext (congrFun (h _ fun t m => Eq.trans ?_ (l (Submodule.subset_span ⟨t, m, rfl⟩)))))
    rw [← congrArg f ((Pi.basisFun ℚ _).sum_repr (w684624 t)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl)
  let ε := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk i t)
  choose A m k using fun j => a (ε j).2
  have u : IsUnit ((Int.castRingHom ℚ).mapMatrix (of A)) := linearIndependent_rows_iff_isUnit.1
    ((funext k : (fun j => w684624 (A j)) = _) ▸ i.comp ε ε.injective : LinearIndependent ℚ fun j => w684624 (A j))
  exact ⟨of A, m, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← RingHom.map_det, z, map_zero])⟩
open Polynomial in
theorem w279251 : w447751 := fun D D' E e _ => by
  obtain ⟨a, ha⟩ := v036057 E.n
  obtain ⟨b, hb⟩ := v569334 D'.n
  obtain ⟨κ, hk⟩ := Finite.exists_le fun p : _ × _ => (w825663 D'.L ℤ p.1 p.2).natAbs
  obtain ⟨c, hc⟩ := v024928 (C D'.n.factorial * ((X + C 2) ^ a + C D'.n * (C κ * ((X + C 2) ^ a + C 2) ^ b)) ^ D'.n)
  refine ⟨c, fun G x s n => ?_⟩
  obtain ⟨S, s1, s2⟩ := ha G x s
  have dt : ∀ u v t, w234091.v780494 e u v ⬝ᵥ w684624 t = u ⬝ᵥ w684624 (t ∘ e ∘ .inl) + v ⬝ᵥ w684624 (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  let K : w508236 D'.n := ⨅ t ∈ S, LinearMap.ker ((dotProductBilin ℚ ℚ).flip (w684624 (t ∘ e ∘ .inr)))
  have w450000 : ∀ z, z ∈ K ↔ ∀ t ∈ S, z ⬝ᵥ w684624 (t ∘ e ∘ .inr) = 0 := fun z => by simp only [K, Submodule.mem_iInf]; rfl
  have w456038 : ∀ z, w234091.v780494 e 0 z ∈ G ↔ z ∈ K := fun z => by simp only [s2, w450000, dt, zero_dotProduct, zero_add]
  have w475049 := hb K _ ⟨(· ∘ e ∘ .inr) '' S, Set.forall_mem_image.2 fun t m i => s1 t m _, fun z => (w450000 z).trans
    ⟨fun h => Set.forall_mem_image.2 h, fun h t m => h _ ⟨t, m, rfl⟩⟩⟩
  have w776711 : ∀ v z, v ⬝ᵥ w684624 (w825663 D'.L ℤ *ᵥ z) = w234091.v027078 D' v (w684624 z) := fun v z =>
    congrArg _ (funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i)
  obtain ⟨A, a1, a2⟩ := w581994 ((· ∘ e ∘ .inr) '' S ∪ (w825663 D'.L ℤ *ᵥ ·) '' {z | w684624 z ∈ K ∧ ∀ i, |z i| ≤ (((x + 2) ^ a + 2) ^ b : ℕ)}) fun v h =>
    have m := (w450000 v).2 fun t m => h _ (.inl ⟨t, m, rfl⟩)
    n v ((w456038 v).2 m) (v777704 (W := (v580090 v).comap (w825663 D'.L ℚ).mulVecLin) w475049 (fun z p q => (w776711 v z).symm.trans (h _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))) m)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, le_trans ?_ (hc x), fun u v m o => ?_⟩
  · have := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a + D'.n * (κ * ((x + 2) ^ a + 2) ^ b) : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ | ⟨z, m, r⟩ := a1 i <;> rw [← r]
      · exact (s1 t m _).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
      · exact (w236842 (fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hk (j, l)))) m.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ w684624 (A i) = r by
    obtain ⟨t, p, r⟩ | ⟨z, p, r⟩ := a1 i <;> rw [← r]
    · exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, w684624])⟩
    · exact ⟨0, (w776711 v z).trans (o _ ((w456038 _).2 p.1))⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = w684624 r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [w684624, mulVec, dotProduct]

end w581521.v405338.w472507
