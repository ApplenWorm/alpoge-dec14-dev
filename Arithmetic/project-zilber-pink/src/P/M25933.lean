import P.M87782
import P.M78579
import P.M81385
import P.M13842
import P.M88115

set_option autoImplicit false
namespace w581521.LT.R
open Matrix w581521.Lie LieAlgebra Finset

theorem w695512 : w142417 fun {_ _ _ H r} b => Is b.A CartanMatrix.E₆ ∨ Is b.A CartanMatrix.E₇ → ∃ (κ : Type) (_ : Fintype κ)
    (R : w816339 H (Fin r) κ) (g d : ℤ), w213904 R.ω g d ∧ (r = 6 ∧ g = 24 ∧ d = 16 ∨ r = 7 ∧ g = 36 ∧ d = 27) ∧
      ∀ 𝔲, ∀ μ ∈ v259673 b 𝔲, μ ∈ R.T 𝔲 ∧ w988684 R.ω μ := fun 𝔤 _ _ _ _ H r b ty => by
  obtain ⟨κ, _, B, w, W⟩ := w117333 b
  obtain ⟨R, rfl, va⟩ := w103184 b B W.w648953 W.tor W.inj (fun i => W.ex (w093693 i)) (w009577 b) fun _ => W.v584265
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → w189047 M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → w213904 R.ω g d ∧ r = n := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, w530770⟩ := w399549 (w322225 b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨w647299 (ρ := v375591 b.A) t e (by rw [← q']; exact ⟨w530770.w133764.two, w530770.pos, ⟨w530770.w607493, w530770.w156056⟩⟩)
      (by rw [← q']; exact fun P a c v => w749411 a c) W.w022064 (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c, Fin.equiv_iff_eq.1 ⟨e⟩⟩
  have w905124 : ∀ 𝔲, ∀ μ ∈ v259673 b 𝔲, μ ∈ R.T 𝔲 ∧ w988684 R.ω μ := fun 𝔲 μ ⟨m, z, a, p⟩ =>
    ⟨show R.w337609 μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1, (w775124 W.w022064 fun _ => W.ex).2 m⟩
  rcases ty with q | q
  · have := is q (by decide) w924355.1 (.inl ⟨rfl, rfl, by rw [w924355.2]⟩)
    exact ⟨κ, _, R, _, _, this.1, .inl ⟨this.2, rfl, rfl⟩, w905124⟩
  have := is q (by decide) w177578.1 (.inr ⟨rfl, rfl, by rw [w177578.2]⟩)
  exact ⟨κ, _, R, _, _, this.1, .inr ⟨this.2, rfl, rfl⟩, w905124⟩
theorem w612995 : w260135.w280151 := fun 𝔤 _ _ _ _ H r b ty _ a _ c =>
  let ⟨_, _, _, _, _, E, _⟩ := w695512 𝔤 H r b ty; w358304 E a c
theorem w304814 : w260135.w672629 := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, m, m0⟩ nm => by
  obtain ⟨κ, _, R, g, d, E, num, w905124⟩ := w695512 𝔤 H r b ty
  have sc : ∀ z ∈ 𝔲, (∀ x ∈ 𝔲 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H := fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]
  obtain ⟨n, ⟨b'⟩⟩ := v072991 (R := R) red.1 sc
  obtain ⟨s, l⟩ := sym red.1 sc E nm b'
  refine (lt_or_ge _ _).imp (w843997 red.1 sc E nm b') fun l' => ?_
  simp only [Fintype.card_fin] at l l'
  have k : ∀ {j} {X : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ}, Is b'.A X → (n = j + 1 → Xᵀ = X → w457959 X g d) → _ := fun ⟨e, q⟩ t =>
    w616045 red.1 sc E nm (w744049 b' e.symm) (q ▸ t (Fin.equiv_iff_eq.1 ⟨e⟩) (q ▸ congrArg (submatrix · e.symm e.symm) s) :)
      ⟨(w905124 𝔲 μ m).1, (w905124 𝔲 μ m).2, m0⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : j = 4 ∧ g = 24 ∧ d = 16 ∨ j = 5 ∧ g = 24 ∧ d = 16 ∨
    j = 5 ∧ g = 36 ∧ d = 27 ∨ j = 6 ∧ g = 36 ∧ d = 27 := by omega
  all_goals
    rcases w144260 _ b'.A (w322225 b') with q | q | q | ⟨-, q⟩ | q | q | q | q | q <;> refine k q fun o s => ?_ <;>
      first | omega | exact absurd s (by decide) | skip
  exacts [w206391, w320317, w006946.1, w835162.1, w392028.1, w006946.2, w835162.2, w392028.2, w132819, w503542, w662982]

end w581521.LT.R
