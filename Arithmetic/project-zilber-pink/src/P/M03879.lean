import P.M88716
import P.M86607
import P.M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846 w581521.L
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F]
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p}
omit [Fact p.Prime] in
theorem w138562 (w857745 : w156485) (w008642 : w074782) (w526872 : w868536) (w349996 : w113618) : w881538 := fun D C g w996693 => by
  obtain ⟨c2, -, w857745⟩ := w857745 D C g w996693
  refine ⟨c2 + 3, by omega, fun p _ e eg hc Z c x h η j q a1 a2 w305028 w630743 ⟨d, cd, α, hk, e1, e2, w694113⟩ w510753 => ?_⟩
  obtain ⟨w596686, w800731⟩ := w857745 p e eg (by omega)
  have w042049 : 3 < p := by omega
  have w470140 := a1.2.1.2
  have w617143 := K.w282462 w042049 w470140
  have w020316 := K.w994853 w042049 w470140
  have w151872 : ∀ g ∈ e.w611110, ∀ q, w294958 D.L (w122193 q (w391106 w617143 w020316 g)) := fun g m q => by
    rw [show w391106 w617143 w020316 g = _ * _ * _ from rfl, map_mul, map_mul]
    exact (w596686 g m q).w391106 (w642197 (w800731 _ w470140).1 q).2 (by rw [← map_mul, w617143, map_one])
  have f1 : w342685 p α⁻¹ * Z.a = Z.a * η := (congrArg (w342685 p α⁻¹ * ·) e2).trans (by
    rw [← Matrix.mul_assoc, K.w753809 hk, Matrix.one_mul]; rfl)
  have f2 : e.C j * Z.E = Z.E * w933418.v083616 α⁻¹ := by
    rw [← Matrix.mul_one (e.C j * Z.E), ← w501138, ← K.w518282 hk, w728465, ← Matrix.mul_assoc]
    exact congrArg (fun E : w387038 e => E * w933418.v083616 α⁻¹) w694113
  have w207706 : w933418.v159054 α⁻¹ Z.y = Z.y := (congrArg (w933418.v159054 α⁻¹) e1).trans (by rw [← w354353, K.w840396 hk, w221738]; rfl)
  have hδ := K.w991288 hk
  generalize α⁻¹ = δ at f1 f2 w207706 hδ
  have w816711 : w342685 p δ = w391106 w617143 w020316 η := w346123 w617143 f1
  obtain ⟨_, hy, -⟩ := a1.2.1.1
  obtain ⟨𝔱, mt, w785716⟩ := w526872 D _ hy d δ ℚ_[q.1.1] hδ w207706 (w816711 ▸ w151872 η w305028 q : w294958 D.L (w122193 q (w342685 p δ))) fun m m0 a b k k' => by
    have t : ∀ a, δ ^ m *ᵥ a = a → w122193 q (η ^ m) *ᵥ w122193 q Z.a⁻¹ *ᵥ v516306 _ a = w122193 q Z.a⁻¹ *ᵥ v516306 _ a := fun a k => by
      rw [mulVec_mulVec, ← map_mul, show η ^ m * Z.a⁻¹ = Z.a⁻¹ * w342685 p (δ ^ m) by
        rw [w904070, w816711, ← map_pow, show w391106 w617143 w020316 _ = _ * _ * _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w020316, Matrix.one_mul],
        map_mul, ← mulVec_mulVec, show w122193 q (w342685 p (δ ^ m)) *ᵥ v516306 _ a = _ from w638779 _ a, k]
    have u := w642197 (w800731 _ (K.w690378 w042049 w470140).2).1 q
    have := w510753 m m0 _ _ (t a k) (t b k')
    rw [← w954675.w059037 u.2, ← mulVec_zero (w122193 q Z.a⁻¹), (mulVec_injective_iff_isUnit.2 u.1).eq_iff, w549722, w638779, ← w980255] at this
    exact w333926 this
  have w337210 := w785716 1 one_pos
  rw [pow_one] at w337210
  have i0 : w036862 D 𝔱 δ := ⟨hδ.2.1, (w739145 hδ).2.1, fun a m => (w337210.1 a).2 m⟩
  refine ⟨𝔱, δ, d, mt, i0, cd, hδ, f1, f2, fun a => (w337210.1 a).1, ?_, fun g m k a m' => ?_, fun ϱ t1 t2 => ?_⟩
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (w769829 ℚ_[q.1.1] 𝔱)
      (LinearMap.range ((δ - 1).map Rat.cast : w427199 D.n ℚ_[q.1.1]).mulVecLin)
    rw [show _ ⊔ _ = ⊤ from eq_top_iff.2 fun x _ => w200355 w337210.2 x, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (w122193 q (w342685 p (δ - 1))).rank ≤ (w122193 q (η - 1)).rank := by
      rw [w391579, w410623, w816711, w709807, show w391106 w617143 w020316 _ = _ * _ * _ from rfl, map_mul, map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact h1.trans ((Nat.add_le_add (w245417 𝔱) h2).trans_eq (add_comm _ _))
  · rw [mulVec_mulVec]
    exact w852767.2 fun q' => (w008642 D 𝔱 _ mt).1 δ i0 (fun m m0 a => ((w785716 m m0).1 a).1) _ _ (w151872 g m q')
      (Commute.map (w816711 ▸ Commute.map k (w391106 w617143 w020316) : Commute _ (w342685 p δ)) (w122193 q')) a m'
  · have σ := e.hH.1
    obtain ⟨w191245, w092563, w437895⟩ := w790433 σ t1.1
    have w408590 : ∀ i, e.H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → (ϱ⁻¹ * e.C j * ϱ) i i ^ m ≠ 1 := fun i hi m m0 k => by
      obtain ⟨s, hs⟩ := w476069.w358790 t2.2
      have h1 : ∀ m : ℕ, diagonal (s ^ m) * (ϱ⁻¹ * Z.E) = ϱ⁻¹ * Z.E * w933418.v083616 (δ ^ m) := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, w501138, Matrix.mul_one]; exact Matrix.one_mul _
        | succ m ih => rw [← diagonal_pow, pow_succ, diagonal_pow, Matrix.mul_assoc, ← hs, Matrix.mul_assoc _ ϱ, ← Matrix.mul_assoc ϱ,
            w092563, Matrix.one_mul, Matrix.mul_assoc ϱ⁻¹, f2, ← Matrix.mul_assoc ϱ⁻¹, ← Matrix.mul_assoc, ih, pow_succ, w728465,
            Matrix.mul_assoc]
      have h2 : ∀ i, (s ^ m) i = 1 → ∃ a ∈ w769829 ℂ 𝔱, ϱ⁻¹ *ᵥ Z.E *ᵥ a = Pi.single i 1 := fun i k => by
        obtain ⟨y, hy⟩ := a1.v403300 a2.1 (ϱ *ᵥ Pi.single i 1)
        obtain ⟨a, m1, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (w200355 (w785716 m m0).2 y)
        have h3 : w933418.v083616 (δ ^ m) *ᵥ a - a = 0 := by
          have := w068516 (W := ⊥) (w933418.v083616 (δ ^ m) - 1) (fun x k => show _ = 0 by
            rw [sub_mulVec, one_mulVec, w638779, ((w785716 m m0).1 x).2 k, sub_self]) a m1
          rwa [sub_mulVec, one_mulVec] at this
        have h4 : ∀ x l, (ϱ⁻¹ *ᵥ Z.E *ᵥ (w933418.v083616 (δ ^ m) *ᵥ x - x)) l = ((s ^ m) l - 1) * (ϱ⁻¹ *ᵥ Z.E *ᵥ x) l := fun x l => by
          rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← h1, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_mulVec _ ϱ⁻¹,
            sub_one_mul]
        refine ⟨a, m1, funext fun l => ?_⟩
        have h5 := congrFun (congrArg (ϱ⁻¹ *ᵥ ·) hy) l
        have w911673 := h4 a l
        simp only [mulVec_add, mulVecLin_apply, Pi.add_apply] at h5
        rw [show ((δ ^ m - 1).map Rat.cast : w427199 D.n ℂ) = w933418.v083616 (δ ^ m) - w933418.v083616 1 from map_sub (Rat.castHom ℂ).mapMatrix _ _, w501138,
          sub_mulVec, one_mulVec, h4, mulVec_mulVec _ ϱ⁻¹ ϱ, w437895, one_mulVec] at h5
        rw [h3, mulVec_zero, mulVec_zero, Pi.zero_apply, zero_eq_mul] at w911673
        by_cases o : (s ^ m) l - 1 = 0
        · rwa [o, zero_mul, add_zero] at h5
        · rw [w911673.resolve_left o, Pi.single_eq_of_ne fun f => o (by rw [f, k, sub_self])]
      rw [hs, diagonal_apply_eq] at k
      obtain ⟨i', k', w059037⟩ := w470606 σ (pow_mem t2.2 m) hi (by rwa [hs, diagonal_pow, diagonal_apply_eq])
      rw [hs, diagonal_pow, diagonal_apply_eq] at k'
      obtain ⟨a, m1, h3⟩ := h2 i k
      obtain ⟨b, w066881, h4⟩ := h2 i' k'
      refine w059037 ?_
      rw [← h3, ← h4, ← w954675.w059037 ((w951185 σ ℂ).w667625 w191245).2, ← a1.v056009 a2, w165998 (fun a m b m' => (mt.2 b).1 m' a m) a m1 b w066881,
        mulVec_zero, mulVec_zero]
    exact ⟨fun i hi f => w408590 i hi 1 one_pos ((pow_one _).trans f), fun j' m s k => ⟨s, w349996 _ _ _ σ ℂ _ t2.2 w408590 _ (mul_mem (mul_mem w191245
      (w303071 two_ne_zero.isUnit e.K.subtype (fun _ _ => Subring.mem_top _) m)) t1.1)
      (Commute.map k ((w391106 w437895 w092563).comp e.K.subtype.mapMatrix))⟩⟩
end w581521.w380013
