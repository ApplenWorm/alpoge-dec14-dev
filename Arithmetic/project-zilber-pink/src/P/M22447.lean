import P.M70342
import P.M81385
import P.M64283

set_option autoImplicit false
namespace w581521.LT.R
open Matrix w581521.Lie LieAlgebra Finset

theorem w407835 : w260135.w710689 := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, ⟨m, z, a, p⟩, m0⟩ n => by
  obtain ⟨κ, _, B, w, W⟩ := w117333 b
  obtain ⟨R, rfl, va⟩ := w103184 b B W.w648953 W.tor W.inj (fun i => W.ex (w093693 i)) (w009577 b) fun _ => W.v584265
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → w189047 M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → ∃ g d, w213904 R.ω g d := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, w530770⟩ := w399549 (w322225 b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨_, _, w647299 (ρ := v375591 b.A) t e (by rw [← q']; exact ⟨w530770.w133764.two, w530770.pos, ⟨w530770.w607493, w530770.w156056⟩⟩)
      (by rw [← q']; exact fun P a c v => w749411 a c) W.w022064 (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c⟩
  obtain ⟨g, d, E⟩ := ty.elim (is · (by decide) w924355.1 (.inl ⟨rfl, rfl, by rw [w924355.2]⟩))
    (is · (by decide) w177578.1 (.inr ⟨rfl, rfl, by rw [w177578.2]⟩))
  exact w816339.w641148 red.1 (fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]) E
    ⟨show R.w337609 μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1,
      (w775124 W.w022064 fun _ => W.ex).2 m, m0⟩ n

end w581521.LT.R
