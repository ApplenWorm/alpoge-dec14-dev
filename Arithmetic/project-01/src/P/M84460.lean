import P.M15366
import P.M70956
import P.M35693
import P.M62341
import P.M16839
import P.M57288

namespace w595962

open w242173.K w439130.w611278 MvPolynomial w277889

private theorem w087962 {g M : ℕ} (h : w493923 g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold w493923; positivity) h).ne'

private theorem w583770 {K L σ ι : Type} [CommRing K] [CommRing L] (i : K →+* L)
    (a : ι → MvPowerSeries σ K) (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

theorem w744081 : w266929 := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ := w501563 w814561 w359012 (w087962 hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [w360781 hτ.1]
    exact mul_ne_zero (w561525.w714227 _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, w729444, proper, -⟩ := w831122 hL h₄
    rw [← cone] at h ⊢
    exact X.w933115 w729444 (proper χ hχ) h₀ h

theorem w768852 : w876732 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := w831122 hL h₄
  rw [← cone]
  refine X.w738919 ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact w398678 (w087962 hL) b

theorem w352384 : w947654 := by
  rintro g M hL h₄ K _ i s ⟨ζ, hζ⟩
  have hM := w087962 hL
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := w444849 hM
  obtain ⟨n, -, hn⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hn
  obtain ⟨σ, ε, hε, w537560, twist⟩ := w967292 hM h₄ prim
    (((hn ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  refine ⟨σ, ε, hε, fun y hy => ⟨fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c)), ?_, fun c => by simp [ε₀]⟩⟩
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (w744081 g M hL h₄ _).1 hy
  refine (w744081 g M hL h₄ _).2 ⟨⟨σ ∘ χ, w537560 χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (w742928 (w090824 g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := w850556 s (a := w270997 M (ζ ^ n)) (y := y)
    (n := w090824 g M ^ 3 * w742928 (w090824 g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (w768852 g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hn, ← funext (w917168 i _), w583770, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (w768852 g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, w917168, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

private theorem w015873 {α : Type} [Primcodable α] {g M : α → ℕ} (hg : Computable g)
    (hM : Computable M) : Computable fun x => w090824 (g x) (M x) := by
  unfold w090824
  fun_prop

theorem w039601 : Computable₂ w090824 :=
  w015873 Computable.fst Computable.snd

end w595962
