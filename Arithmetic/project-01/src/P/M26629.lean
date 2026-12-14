import P.M20782
import P.M05034
set_option autoImplicit false

noncomputable section

open MvPolynomial w341306

namespace w675311
namespace w753698

theorem v392561 (w091031 : w566127) {s N c d : ℕ} {L : Type} [Field L] {F : w572068 s N L} (h : w802996 c (w553143 d F)) (t : ∃ I, (w141780 I F).det ≠ 0) :
    w966096 c d ⊤ F := by
  let e : L →+* (⊤ : ValuationSubring L) := (RingHom.id L).codRestrict _ fun _ => ValuationSubring.mem_top _
  have e1 : (⊤ : ValuationSubring L).subtype.comp e = RingHom.id L := RingHom.ext fun _ => rfl
  obtain ⟨j, -, hj⟩ := (w091031.w553143 s N d).1
  have e2 : w553143 d (map e F) = w910061 e (w553143 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [hj, w910061, coeff_map, coeff_map, hj]
  have r : v589840 c (w553143 d F) := fun k _ φ x o => by
    obtain ⟨ι, κ, u, -, z⟩ := h k φ x o
    exact ⟨ι, κ, right_ne_zero_of_mul (by rwa [eval₂_mul] at z)⟩
  obtain ⟨I, hI⟩ := t
  refine ⟨map e F, by rw [map_map, e1, map_id], e2 ▸ (((w091031.gen N L _ (w553143 d F)).2.2.2 _ e).2.2.1 c).1 r, I, ?_⟩
  rw [((w091031.w547636 s N L F).2.2.2.2.2.1 _ e).2.2.1 I]
  have u := (Ne.isUnit hI).map e
  rw [RingHom.map_det] at u
  exact u

end w753698
open w341306.w000506

theorem w587827 : w566127 → w341306.w752521 → w962545 → Base → w341306.w227496 → w341306.w212575 → w514240 → w283895 → w101886 := by
  intro w091031 w015032 sl w925231 nd ld ci w833695 s' N n d a' b' c₀ θ 𝒞 w470490 k K _ _ _ _ F 𝒯 w567507 fin mod
  have w582664 := w091031.w547636 s' N
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have w066048 := (𝒞.field K _ (algebraMap K (AlgebraicClosure K)) F).2 w567507
  obtain ⟨p, τ, g1, w774279, ind, s1, hD⟩ := w925231 s' N (N - (n + 1)) d k K F (w753698.v392561 w091031 (𝒞.basic _ _ w066048).2.1.2.1 (𝒞.basic _ _ w066048).2.2)
  obtain ⟨q, g, hs, hO⟩ := w833695 s' N (N - (n + 1)) d k K F 𝒯 (𝒞.basic K F w567507).1 fin mod
  generalize map (algebraMap K (AlgebraicClosure K)) F = w326116 at s1 hD hs hO w066048 ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((w547636 g1.val w326116).coeff α) := fun α => ((w015032 k _).1 _ _).2 fun D h => by
    rw [← ((w582664 _ (w547636 g1.val w326116)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : v122109 τ i = 1 := Fin.cases (motive := fun i => v122109 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, w547636 (g1⁻¹ * g j).val (w547636 g1.val w326116) = w547636 (g j).val w326116 := fun j => by
    rw [(w582664 _ w326116).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci s' N n d a' b' c₀ θ 𝒞 w470490 p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (w547636 g1.val w326116)
    (fun j => g1⁻¹ * g j) p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    (𝒞.move _ w326116 g1 w066048)
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ w326116 g1 w774279 s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : v107955 k ⊤ (w547636 g1.val w326116) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, w292640] at core
  obtain ⟨r, f, w085608, hn⟩ := nd k K p m τ s m0 s0 ind.ne_zero
  refine ⟨p, r, τ, f, g1, ind, w085608, alg, fun O w628036 => hn O _ ?_⟩
  rintro O' rfl i
  have w370869 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact w628036 a
  obtain ⟨⟨y, M, v1, v2⟩, c2⟩ := core O' w370869 i
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' w370869 hT
    obtain ⟨α, M', w247127, w187560⟩ := c2 j good
    choose c c1 w915672 using hc
    refine w069828 z (fun b => c (α b)) M' (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (w187560 D b).trans (w915672 (α b) D)) w247127
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 w915672 using fun b => ld k K O' (y b) w370869
    refine w069828 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (w915672 b D)).trans (w654244 c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

end w675311
