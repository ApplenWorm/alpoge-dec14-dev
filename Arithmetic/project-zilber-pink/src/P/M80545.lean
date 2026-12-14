import P.M06950
import P.M86607
import P.M68712
import P.M98796
import P.M46221
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing Polynomial
variable {Λ : v574918 l} {p : ℕ}
variable {k : Type} [Field k] (γ : w753623 H k) (δ : w112899 H k) (μ : w141995 H k) {g g' t t' u : w427199 n k}
include γ δ μ
omit γ δ μ
theorem w409533 (w644784 : w380013.w460388) (reg : w604362) : w438664.w248811 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.w125124
  obtain ⟨c', -, hr⟩ := w595630 reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, w456038, rfl⟩ ⟨t1, -, w823203⟩ ⟨-, w583709⟩ ⟨w630743, w367541⟩ w030712 w437510 w908106
  have w := w433164 w644784 e
  obtain ⟨w183223, w986260, -⟩ := hc e.W (w.v791575 (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨w457498, r1, r2, w080042⟩ := γ.w086024 t1
  obtain rfl := inv_eq_right_inv r2
  have w391106 : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have w729944 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← w391106]; exact mul_mem (mul_mem t1 (w202949 w367541)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.w285451 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', w585370, w153466, w710860⟩ := γ.w086024 (pow_mem w729944 m)
  have p1 : J' ∈ w646443 e.H ℂ Λ := fun y a i f => by_contra fun z => f (w908106 _ (by
    rw [mulVec_mulVec, w153466, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ w646443 e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.w667625 w585370).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, w153466, one_mulVec]
  obtain ⟨r, w575353, hG⟩ := γ.w553621 δ μ (γ.w484050 (pow_mem w729944 m)).1 w153466 p1 (γ.w065835 (γ.w484050 w585370).1 w710860 (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨w889344, w320359, w510753⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : w427199 _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ w630743 a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := w889344.w089991 w320359 (w510753 Λ) (w413174.w541907 ⟨w889344, w320359⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', w911673, h7, -⟩ := w889344.w086024 h1
  have a1 := w558780 (algebraMap Ω ℂ) w889344.two h1
  have a2 := w558780 (algebraMap Ω ℂ) w889344.two w911673
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have w560602 : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (w359530 le_top a1) t1
  obtain ⟨ω, w838305⟩ := γ.w643162 δ μ (pow_mem w367541 (m * r)) (fun i hi z => w030712 i hi (by
      obtain ⟨d, hd⟩ := w358790 w367541
      obtain ⟨a, ha⟩ := v011509.w463425 r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have w573381 : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← v011509.w665387, mulVec_mulVec, ← hd, w391106]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := w543964 e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (w437510 a b)) v0 w573381 (Nat.mul_pos m0 w575353).ne' z
      rw [hd, diagonal_apply_eq, w758679 w e.K.subtype (by omega) v0 w573381 q hq])) (w517156 (algebraMap Ω ℂ) h2) (v011509.w378753 (P := (· ∈ w938593 e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => v011509.w747137 trivial a.2 trivial)
      (fun _ _ => mul_mem) (w785547 (algebraMap Ω ℂ) w889344.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (w391106 _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 w560602 x1 w838305
  have w862646 := v011509.w962140 a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := w847576 (Λ := ⊥) (Λ' := ⊥) δ (γ.w484050 x1).1 w862646 w838305 (w467540 w838305 w862646) (by simp) (w202949 a)
    rw [mul_assoc h, w391106, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (w185369 fun i p q => (p q).elim) this
  refine ⟨⟨k, v011509.w112899.int (O := e.W) w986260 ?_ (w740360 (A := e.W.toSubring) w986260.two w456038), rfl⟩, h', ⟨a2, w560602, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← v011509.w082909 (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (w413174.w541907 ⟨w183223.map e.W.subtype, w986260.map e.W.subtype⟩ e.K.subtype ?_) (w202949 (v011509.w821735 _ _))
    have := mul_mem (mul_mem a2 (w202949 (it _ w583709))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.w049119 (w823203 τ o)
  have w223984 := mul_mem a1 (w558780 τ.toRingHom γ.two a2)
  have y2 := (w838305.mul v1).mul (w026570 τ.toRingHom (w838305.v308409 w862646))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨w223984, fun a b => let ⟨i, q, _⟩ := y2.ex γ.tow161820 w223984 a; ⟨i, y2.v345744 b q⟩⟩
end w581521.w476069
