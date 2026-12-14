import P.M92172
import P.M86607
import P.M82113
import P.M98796
import P.M31920
import P.M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w806956
open Matrix w581521.w380013 w581521.w380013.w990750 w581521.w380013.w559729 w581521.w380013.K Filter
open w581521.w380013.A hiding w569586
open w933418 (w940399 v159054 v083616)
variable {D : w063846} {C : D.v410370} {n p d : ℕ} {α : w427199 D.n ℚ}
section
variable [Fact p.Prime] {e : w579524 D C p} {P : w300491 e} {b : w427199 e.s.N e.K} {γ : w427199 D.n (w119390 p)}
end
variable (ty : w372996) (nat : w123242) (w656176 : w186554) (fb : w010274) (w109143 : w476069.w271660) (w644784 : w460388) (red : w380013.w450873)
include ty nat w656176 fb w109143 w644784 red in
theorem w071868 (w230358 : w673385) (w857745 : w156485) (rat : w982080) (pos : w273784) : w040738 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w138531 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c, cp, h2⟩ := w857745 D C g s
  obtain ⟨w915672, -, h3⟩ := rat D C g s
  obtain ⟨w905775, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + w915672 + w905775, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (w052674 E bs).1).1 _ _ _ _ (w052674 E bs).2
  rw [inv_one, Matrix.one_mul, w106151] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := w230358 D p v387606 P.y f.1 t hd
  have gi := w904070 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (w803180 hk)).2
  replace hk := w285142 hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := v236714 (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := v236714 (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : v159054 θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (w684624 t)) = _ from
      (L.w691207 _).symm, L.w605519, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (w684624 t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.w600122 _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.w404988 (L.w084195 D.mem) e.hH.1.w825663 f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have w624511 : S * P.E * v083616 θ = v083616 θ * (S * P.E) := w863670 (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (v083616 θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * v083616 θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show v083616 θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : v083616 θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w624511, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : w380013.Eq (⟨P.y, P.a, P.E * v083616 θ * S * P.E⟩ : w300491 e) (P.v475459 (w342685 p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * v083616 θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w624511, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := w506488 u
    w374367 (w583579 (Q := ⟨P.y, P.a, P.E * v083616 θ * S * P.E⟩) (w623584 w) (w623584 w :) k (w669257.v419109 (w238020 o))) q)
  have z := E.w432474 st.2.2 (w400288 (w851189 u _) q) (w990750.w353656 u j') (.v419109 E.v (E.K ⊤) (v014755 u.1) _)
  rw [map_one, mul_one] at z
  have cm : w292559 e j * w292559 e j' = w292559 e j' * w292559 e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (w863670 (w626589 p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (w121368 pp.1.1)).1.2 (w929975 p (w684624 t))
      rwa [fx, show ad D.L (w119390 p) (w929975 p (w684624 t)) = _ from (B.w600122 (w626589 p) _).symm] at this))]
  rw [key, key, (hu.map (w292559 e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.v905798 e.W.subtype pp.1.2.1).1.1.1.map (w292559 e))).eq_iff.symm
end w581521.w438664.w806956
