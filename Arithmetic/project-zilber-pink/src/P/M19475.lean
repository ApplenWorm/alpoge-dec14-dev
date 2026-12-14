module
public import P.M03944
public import P.M02695

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w711586

theorem w905797 {R : Type} [CommRing R] {M : v747052 R} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (t : Matrix κ ι R) (u : Matrix κ' ι' R) (A : M.Sub ι) (B : M.Sub ι') :
    (A.w530411 B).map (Matrix.fromBlocks t 0 0 u) = (A.map t).w530411 (B.map u) := by
  ext y
  simp only [v747052.Sub.v501117, v747052.Sub.w509559]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨_, hx1, ?_⟩, ⟨_, hx2, ?_⟩⟩
    · funext k
      rw [w458368]
      simp only [Sum.elim_inl, w237600, Pi.add_apply, Pi.zero_apply, add_zero]
    · funext k
      rw [w458368]
      simp only [Sum.elim_inr, w237600, Pi.add_apply, Pi.zero_apply, zero_add]
  · rintro ⟨⟨a, ha, hay⟩, ⟨c, hc, w924030⟩⟩
    refine ⟨Sum.elim a c, ⟨ha, hc⟩, ?_⟩
    funext k
    cases k with
    | inl k =>
      rw [w458368]
      simp only [Sum.elim_inl, w237600, Pi.add_apply, Pi.zero_apply, add_zero]
      exact congrFun hay k
    | inr k =>
      rw [w458368]
      simp only [Sum.elim_inr, w237600, Pi.add_apply, Pi.zero_apply, zero_add]
      exact congrFun w924030 k

theorem w361061 (K : Type) [CommRing K] {κ ι : Type} (f : κ → ι) : w837720 K (w996693 ℤ f) = w996693 K f := by
  ext k i
  simp only [w837720, w996693, Matrix.map_apply]
  split_ifs <;> simp

theorem w305285 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : v675756 b (w996693 L f) = w996693 ℚ (Prod.map f id) := by
  ext p q
  simp only [v675756, w996693]
  by_cases h1 : q.1 = f p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [h1, h2, Prod.ext_iff, Finsupp.single_apply]

theorem w789187 (A : v746865) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) (Z : A.M.Sub ι) :
    A.red P (Z.map (w996693 ℚ f)) = (A.red P Z).map (w996693 _ f) := by
  have h1 := (A.w738573 P (w996693 ℤ f) Z).1
  have h2 := (A.w738573 P (w996693 ℤ f.symm) (Z.map (w996693 ℚ f))).1
  simp only [w361061] at h1 h2
  rw [v747052.Sub.v708928, w970506, Equiv.self_comp_symm, w382120, v747052.Sub.v117787] at h2
  refine le_antisymm ?_ h1
  have h3 := v747052.Sub.v146988 (w996693 _ f) h2
  rwa [v747052.Sub.v708928, w970506, Equiv.symm_comp_self, w382120, v747052.Sub.v117787] at h3

end w711586

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P)

theorem w416033 {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : w613781.W.M.Sub κ) (S' : w613781.W.M.Sub κ') :
    w613781.e (κ ⊕ κ') (S.w530411 S') =
      ((w613781.e κ S).w530411 (w613781.e κ' S')).map (w996693 ℚ (Equiv.sumProdDistrib κ κ' D)) := by
  rw [v747052.Sub.w922803 (s := w996693 ℚ (Equiv.sumProdDistrib κ κ' D).symm)
    (by rw [w970506, Equiv.symm_comp_self, w382120])
    (by rw [w970506, Equiv.self_comp_symm, w382120])]
  rw [v747052.Sub.w747032, map_inf, w613781.w578560, w613781.w578560, w711586.w305285, w711586.w305285]
  ext x
  simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.w336600, v747052.Sub.w509559]
  exact Iff.rfl

theorem w911060 {κ' : Type} [Fintype κ'] [DecidableEq κ'] :
    w264314 ω ι (κ ⊕ κ') * w996693 (w637941 P) (Equiv.sumProdDistrib κ κ' D) =
      Matrix.fromBlocks (w264314 ω ι κ) 0 0 (w264314 ω ι κ') := by
  ext i q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Equiv.sumProdDistrib κ κ' D).symm q)]
  · simp only [w996693, Equiv.apply_symm_apply, if_true, mul_one]
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [w264314, Matrix.fromBlocks]
  · intro p _ hp
    simp only [w996693]
    rw [if_neg, mul_zero]
    intro h
    exact hp (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem w996730 (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : w613781.W.M.Sub κ) (S' : w613781.W.M.Sub κ') :
    w613781.w858548 ω ι (S.w530411 S') = (w613781.w858548 ω ι S).w530411 (w613781.w858548 ω ι S') := by
  simp only [w493996.w858548]
  rw [w613781.w416033 S S', w711586.w789187, A.w099784, v747052.Sub.v708928, w911060 ω ι,
    w711586.w905797]

end w493996

end w883580.Field
