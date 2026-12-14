import P.M64508
import P.M99025
import P.M69091
import P.M23688
import P.M50212

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w971503
open Matrix w581521.L w581521.LT w581521.LT.A.K w581521.w209888.R w581521.w608183 Polynomial
open Algebra (adjoin)
open w926680 (w871141)
open w209888.w543396 (v505362)
theorem w661744 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w525304 : w813492) (D : w063846) (hn : D.n ≤ w608293) (hk : (w825663 D.L ℤ).det.natAbs ≤ w608293) : ∃ c ≤ w399838.A 9 w608293, w399838.w693945.w742290 D c := by
  classical
  obtain ⟨-, E, e1, e2, w694113, w033666⟩ := w525304 D
  have hc : ∀ T, (w825663 D.L ℤ).det.natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ ((w825663 D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n)) := fun T => by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _))
  refine ⟨(w825663 D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n), by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := w282760 hx h k u
  obtain ⟨f, f1, f2, w207706, w816711, w337210⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := w566004 f1 f2 w816711 w337210
  refine ⟨(w940439 dg).1, (w825663 D.L ℤ).det.natAbs * (N ^ D.n * d), mul_pos (w399838.w693945.w171302 D)
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine v660036 _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, w871141 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [w690420 (show Commute (w871141 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (w871141 η))
            (LinearMap.mulRight ℂ (w871141 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg w871141 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (w694113.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((w033666 _ r').2 ε r k).symm ▸ zero_mem _) (w694113.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := w732004 ((N' : ℂ) • w871141 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine v858588 (fun i j => ?_) (w384421 (dg.v376620 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 w816711 (by
    rw [← w493908]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ w207706).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · exact w265827 (w399838.w693945.w218951 ((e1 ε).1 r) i j)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • w871141 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [w692049.w277309, map_apply, Matrix.smul_apply, smul_eq_mul, w871141] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := w174531 (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this
end w581521.w248003.w971503
namespace w581521.w248003.w971503
open Matrix w581521.L w581521.LT w581521.LT.A.K w581521.w209888.R w581521.w608183
open Algebra (adjoin commute_of_mem_adjoin_self)
open w209888 (w579530 v657442)
theorem w714008 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w485162 : F.w814132) (D : w063846) (hn : D.n ≤ w608293) (hk : (w825663 D.L ℤ).det.natAbs ≤ w608293) : ∃ c ≤ w399838.A 9 w608293, w399838.w693945.w146363 D c := by
  refine ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (w825663 D.L ℤ).det.natAbs, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => w084195 (R := ℚ) D.mem ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P w109547 w093127 w510753 id p => ?_⟩
  obtain ⟨w617143, w020316⟩ := w141985 w485162 D U y a w109547 w093127 w510753
  have σ := w082310 w109547.1 ((w485162 D _ y).2 w109547).2.1.ge
  obtain ⟨e, w855738 : w071842 D.L e _⟩ := proj (M := v015092 (v657442 D U)) fun w => σ.w258507
  obtain ⟨T, t1, t2⟩ := w094945 D.mem (w210344 w510753.2.1)
  obtain ⟨R⟩ := w767095 _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := w569646 R σ w855738 (fun b h => sup_le_sup inf_le_left w370057.le (w020316 b fun s m => h s ⟨m.1, t2 (w344644.2 fun t q =>
    Set.mem_of_eq_of_mem (w617143 t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (w510753.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, v027078 D.L (w512442 _ a) (w512442 _ b) = (a ⬝ᵥ w825663 D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [w512442, w825663, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.w258507 (sub_mem (Submodule.smul_mem _ (N : ℂ) (w855738.le (w512442 _ (w684624 (Pi.single j 1))))) (w451526 p1))
      ((w121806 (S := LinearMap.ker (w496529 D.L _))).2 fun x m => show v027078 D.L _ _ = 0 by
        rw [← w855738.v509008.1 (w451526 p1), ← mulVec_smul, ← mulVec_sub, w855738.2.1, w855738.v509008.1 (w451526 m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [w512442, w684624, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))
end w581521.w248003.w971503
namespace w581521.w248003.w116567
open Matrix Polynomial w581521.L
open w692049 (w277309 w962158)
open w926680 (w871141)
open w608183 (Val w779333)
theorem w779517 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (D : w063846) (sz : w399838.w693945.w117227 D w608293) (R : ∃ C ≤ w608293, w399838.w693945.w051129 D C) : ∃ c ≤ w399838.A 12 w608293, w399838.w693945.w561236 D c := by
  obtain ⟨C, _, R⟩ := R
  obtain ⟨_, hK⟩ := sz
  obtain ⟨K, _, hK⟩ : ∃ K ≤ w608293, ∀ i j k, (D.L.c i j k).natAbs ≤ K := ⟨_, le_rfl, hK⟩
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize w512847 : 2 * (D.n ^ 7 * K * C + 1) = Z
  refine ⟨(Z + 4 * m) * m, by subst hm w512847; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun 𝔱 x δ N o ce h w807418 fx => ?_⟩
  obtain ⟨d₁, b₁, w396367⟩ := den o h w807418 fx
  obtain ⟨γ, hγ, r⟩ := R x o.1
  have w109143 := ((w229411 D 3).1 γ).1 hγ |>.1
  have w962180 := (v286093.v159054 w229411 w748808 w109143 (w115923 o)).1
  obtain ⟨v, pj, bv⟩ := r _ _ w962180 (v286093.w497516 w109143 w396367)
  have w085426 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => w860166.1 (ce.ge q) a p
  have gi : ∀ y, w430843 γ⁻¹ *ᵥ w430843 γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (w619373 γ).2).trans (one_mulVec y)
  have tm : ∀ w, w684624 (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [v286093.w680328, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : w295602 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (w684624 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s w887069 ih =>
      obtain ⟨w, w202979, w661122⟩ := ih
      obtain ⟨k, w601501, w075445⟩ := v418731 (sub_eq_zero.1 (by rw [← w343292, w085426 _ (tm w) _ (tm (Pi.single j 1)), w611040])) (w833695 o ce (tm w))
        (w833695 o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem w887069, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (w202979 i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast w601501) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show w684624 (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = w684624 (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • w684624 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [w684624, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          w512220, w758509]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨w075445, fun i p => Algebra.adjoin_singleton_le ?_ (w661122 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ w075445 (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, w202979, w661122⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga w661122
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)} := fun b p => gi b ▸ w234091.w006108.w487574 pj w962180
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)}).toSubmodule.comap (w447472 D.L ℚ ∘ₗ (w430843 γ⁻¹).mulVecLin))
    (fun j => by have := w661122 j (Finset.mem_univ j); rwa [v286093.w680328] at this) ⟨b, p, rfl⟩
  have zc : w629949 (ad D.L ℤ a) = ad D.L ℚ (w684624 a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, w684624, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := w296223 (R := D.n ^ 7 * K * (C * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map w629949) (w833695 o ce ta) fun z u ne e => by
    rw [show w871141 (ad D.L ℚ (w684624 a)) = ad D.L ℂ fun i => a i by ext i j; simp [w871141, ad, w684624, Matrix.sum_apply]] at e
    have e' : w656176 ℂ γ *ᵥ _ = w656176 ℂ γ *ᵥ _ := congrArg (w656176 ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, w787498 w109143, ← mulVec_mulVec, mulVec_smul, show w656176 ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (w605760 (Y := D.n * (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using w202979 k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK k i j
    · rw [← one_mulVec u, ← (w619373 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.v485831 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.w739387 (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (le_refl C))
    have w560602 := Nat.pow_pos (n := 2) w396367.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← w512847]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨w085426 _ ta b, fun z => ce.le (w860166.2 fun y p => ?_)⟩, al b⟩, ⟨F.w097175, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (w684624 a)) q = ad D.L ℚ y := e
    have a1 := ev ((w085426 _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (w567354 y))
    · rw [a2, h0, zero_smul]
    · rw [w611040, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply w629949 _ _).symm.trans (Eq.trans ?_ (map_zero w629949).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.w022064 z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end w581521.w248003.w116567
namespace w581521.w248003
open Matrix
open Polynomial w209888.w543396 w581521.L
open w692049 (w277309 w962158)
theorem w460292 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (D : w063846) (hn : D.n ≤ w608293) (w450325 : ∃ c ≤ w608293, w399838.w693945.w694372 (1 + D.n + D.n) c) : ∃ c ≤ w399838.A 12 w608293, w399838.w693945.w465622 D c := by
  obtain ⟨c, _, w450325⟩ := w450325
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, w441559⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, by subst w441559 he1; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun 𝔱 x B a f d w057948 hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set w849624 := ad D.L ℤ a
  set w751243 := w849624.map ι
  have w087246 : ad D.L ℚ (w684624 a) = w277309 w849624 := (w240050.w769822.w600122 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (w684624 a)).map (Rat.cast : ℚ → ℂ) = w751243 := w087246 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := w057948.1
  have H : w234091.w776185 D x (w684624 a) := by
    show ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ w729349 (w684624 a) = 0) ?_ ?_ ?_ ?_ w057948.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [w605519, w691207, w506176, show ad D.L ℚ (w684624 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [w729349]
    · rw [w611040, zero_mulVec]
    · intro y z _ _ hy hz; rw [w512220, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [w758509, smul_mulVec, hy, smul_zero]
  have w647299 := @ex D x hx (w684624 a) H w751243 hA
  have ex' : ∀ w064955 M2 : w427199 D.n ℂ, (∀ μ ∈ w467740 w751243, ∀ v, w751243 *ᵥ v = μ • v → w064955 *ᵥ v = M2 *ᵥ v) → w064955 = M2 :=
    fun w064955 M2 hh => w647299 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, w624511⟩ := v657442 w849624
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → w751243 *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := w376445 e (f.map ι)
    rw [← w179757, hT.w455305.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.w455305.2.2.2.2 μ (mem_rootSet.2 ⟨hT.w455305.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have w773264 : ∀ μ ∈ w467740 w751243, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := w450325 (w467740 w751243) B s1 s2 fun μ hμ => ⟨(w624511 μ hμ).1, w773264 μ hμ, (w624511 μ hμ).2⟩
  obtain ⟨w513159, hPc, hqs, hm0, hz₀, w190203, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ w467740 w751243, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [w316891, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, w401770, w432643, w571516, w833284⟩ := w978979 w849624 (w467740 w751243) s1 ex' _ hy0
  obtain ⟨C1, w351613⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := w351613 ▸ w180846 hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => w351613 ▸ w180846 (hPc k).1 (hPc k).2 hz₀
  have w590547 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans w513159) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨w488775, w652742⟩ : ∃ w488775 : ℕ, w488775 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have w274547 : 0 < C1 := by rw [w351613]; positivity
  have w322710 : 0 < w488775 := by rw [w652742]; positivity
  have w974173 : ρ.natAbs ≤ w488775 ^ D.n := by
    have t := w833284 w488775 (by exact_mod_cast w322710) fun μ hμ => (w246998 w590547 hyc (w773264 μ hμ)).trans_eq (by rw [w652742]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (w488775 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero w190203 hqz) w401770), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have w583709 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have w821773 : C1 ≤ (B + 2) ^ e1 := by
      rw [w351613, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (w257202 _ _) le_rfl) (Nat.pow_le_pow_left (w257202 _ _) _)
    have w259668 : w488775 ≤ (B + 2) ^ e2 := by
      calc w488775 = (c + 1) * (2 * C1) * (B + 1) ^ c := w652742
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (w257202 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact w583709) w821773)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [w441559, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans w821773)) (w974173.trans (Nat.pow_le_pow_left w259668 _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN w238911
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have w991969 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have w360162 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have w546357 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have w321784 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 w238911)
    have fN : (N : ZMod l) ≠ 0 := fun h => w321784 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have w250335 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ w360162
    have w193604 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => w250335 (by rw [h, map_zero])
    obtain ⟨w219224, w058584⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have w396826 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * w219224) := by linear_combination w058584
    have hu0 : (1 + N * w * w219224 : ℤ) ≠ 0 := fun h => w193604 (by rw [w396826, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [w020206]; exact Int.cast_ne_zero.2 w193604
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have w450000 : aeval (0 : ℂ) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(w809962 P q _ 0).1, u.zero (.inl rfl), ← (w809962 P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := v939934 hx H hA w450000 fun μ m ν m' w667311 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' w667311)
      rw [eval_mul, eval_mul, ← (w809962 P q _ 0).2] at this
      rw [(w809962 P q _ _).1, (w809962 P q _ _).1, (w809962 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have w513829 : ∀ (A' : w427199 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, w751243 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ w467740 w751243, -μ ∈ w467740 w751243 → sg μ ∈ w467740 w751243) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg w791086 w376330 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (w647299 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : w427199 D.n ℤ)).map ι) fun μ m m' v k => (w511571 P 0 (w791086 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.w324956 _ (w376330 μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have w979360 := w513829 w849624 id (fun μ v k => k) fun μ m _ => m
    have G2 := w513829 (-w849624) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, w119855⟩ := w277931 _ _ w979360 N w q _ w396826 hu0 w190203
    obtain ⟨H2, w775326⟩ := w277931 _ _ G2 N w q _ w396826 hu0 w190203
    have hs : s = ((1 + N * w * w219224 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • w277309 H1) := by
      rw [← w119855, ← w020206, ← w672347, ← w087246]
    have hs' : aeval (-ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * w219224 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • w277309 H2) := by
      rw [← w775326, ← w020206, ← w672347, w087246, w277309, w277309, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (w849624.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (w684624 a)) _ = _
      rw [w087246]; exact w672347 P q _ w849624
    generalize hu : (1 + N * w * w219224 : ℤ) = u at hs hs' w396826 hu0
    obtain ⟨ε, w316566, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have w354415 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, w316566, Int.cast_mul]
    have w145165 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - w219224 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => w250335 ?_)
        rw [w396826, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) w219224)
          rwa [show u - ↑N * w * w219224 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, w354415]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, w354415]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, w354415]
      have hu' : (u : ℚ) = 1 + N * w * w219224 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro w139685 _
      set w752523 := aeval w849624 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set w182391 := aeval w849624 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set w299855 : w427199 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • w277309 (V * w752523)
      have w450716 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 w401770
      have w677812 : ∀ A X : w427199 D.n ℤ, w277309 A * w277309 X = w277309 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have w261986 : w277309 w849624 * w299855 = 0 := by
        have e : w299855 = (ρ : ℚ)⁻¹ • w277309 (ρ • 1 - V * w752523) := Matrix.ext fun i j => by
          simp only [w299855, w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, w677812, w571516]
        ext i j; simp [w277309]
      have hcol : ∀ j, ad D.L ℚ (w684624 a) *ᵥ (fun k => w299855 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun w261986 i) j
        rw [w087246]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * w299855 = w299855 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.v734540 w299855 : w427199 D.n ℚ_[l]) *ᵥ w139685 ∈ w076561 l 𝔱 := by
        have e : (E.v734540 w299855 : w427199 D.n ℚ_[l]) *ᵥ w139685 = ∑ j, w139685 j • w209888.w827376 (fun k => w299855 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.v734540, w209888.w827376, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have w272961 : w277309 w182391 = (aeval (w849624.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have w791086 := w179757 (evalRingHom (q.eval 0 * N * w)) (w849624.map C) P
        rw [show (w849624.map C).map (evalRingHom (q.eval 0 * N * w)) = w849624 from Matrix.ext fun i j => by simp] at w791086
        ext i j
        simp only [w182391, map_sub, aeval_C, ← w791086, Algebra.algebraMap_eq_smul_one, w277309, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, w020206, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have w641307 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = w277309 w182391 := by
        rw [w272961, hs0, w020206, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 w193604), one_smul]
      have hS := w355488 (l := l) w641307
      rw [w624871] at hS
      have w158248 : ((ρ : ℤ) : ℚ) • (1 - w299855) = w277309 (V * w752523) := by
        simp only [w299855, sub_sub_cancel, smul_smul, mul_inv_cancel₀ w450716, one_smul]
      have hP := w355488 (l := l) w158248
      rw [w624871] at hP
      have hK : V * w182391 * (V * w752523) = (ρ • 1 + V * (w182391 - w752523)) * (V * w752523) := by
        calc V * w182391 * (V * w752523) = V * w752523 * (V * w752523) + V * (w182391 - w752523) * (V * w752523) := by noncomm_ring
          _ = _ := by rw [w432643, add_mul, smul_mul, one_mul]
      have w435328 : w182391.map φ = w752523.map φ := by
        simp only [w182391, w752523]
        rw [w179757, w179757, w790081, w790081, hφt]
      have w691230 : φ.mapMatrix (ρ • 1 + V * (w182391 - w752523)) = φ ρ • (1 : w427199 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ w182391, RingHom.mapMatrix_apply φ w752523, w435328, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have w557112 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (w182391 - w752523)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, w691230, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ w546357 e
      have hSP : (E.v734540 s : w427199 D.n ℚ_[l]) * E.v734540 w299855 = E.v734540 w299855 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.v734540 w299855 *ᵥ w139685, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact w536662 _ _ _ V w182391 (V * w752523) _ ρ w193604 w401770 hS hP hK w557112 hSP w139685
end w581521.w248003
