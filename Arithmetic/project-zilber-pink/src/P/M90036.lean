import P.M41989
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v463352
open Matrix w977758
open L (w954675 w447472 w605519 w101330 w084195 w891079 w307637)
open w209888 (v657442 w525304 w107230 w570455)
open w926680 (w871141)
section
variable {n m : ℕ} {U : w508236 n}
end
section
variable {D : w063846} {U : w508236 D.n} {e : w427199 D.n ℂ}
end
theorem w396266 [w399838.T.Sc] [w399838.T.v686540 w063846] [w094225] : w581521.w608183.T.w518069 := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (w427199 D.n ℂ)).factorial *
    (Module.finrank ℂ (w427199 D'.n ℂ)).factorial), fun i q s τ l hl Γ _ ρ ρ' ϱ w670872 h => by
  obtain ⟨-, -, -, w575353, -, -, N, -, w156992⟩ := τ.pl l hl
  intro Γ₁
  have w614498 : ∀ g, (∀ a ∈ v015092 (w525304 D i.U i.t), (w320304 (τ.v l) (ϱ g)).1 *ᵥ a = a) →
      w320304 (τ.v l) (ϱ g) ∈ ⨅ a ∈ v015092 (w525304 D i.U i.t), v817048 a := fun g f =>
    Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.2 fun m => w282474.2 (f a m)
  have tor : ∀ (𝔱 : w508236 D.n) (R : w288919 D.L (v015092 𝔱)) w, R.w812906 i.e → w525304 D i.U i.t ≤ 𝔱 → w ∈ v015092 𝔱 → (∀ j,
      w623087 (τ.v l).toVal (τ.r l) (lo D.L w j) (lo D.L τ.h j) ∧ w623087 (τ.v l).toVal (τ.r l) (lo D.L τ.h j) (lo D.L w j)) →
      (∀ g, w570455 𝔱 (ρ g)) → Γ₁.index = 1 := fun 𝔱 R w sl le m N f => Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => by
    have a := w595371 h (τ.v l) g
    have t := v062926 h (τ.v l) g (f g)
    refine ⟨⟨⟨a.1, w163699.2 ?_⟩, w614498 g fun a m => t a (w121806.2 (fun a m => w121806.1 le_rfl a (le m)) m)⟩,
      w374330 w575353.le N a (w282474.2 (t w m))⟩
    rintro _ ⟨σ, rfl⟩
    refine v473848 R (fun x u => ?_) (w306240.1 a.1).1 t
    rw [← w487923 σ x, w397021, w096359, w096359, sl.1 _ (w400170 _ _ u)])
  have one : Γ₁.index = 1 → Γ₁.index ≠ 0 ∧ Γ₁.index ≤ (2 * c + 1) ^ D.n * ((Module.finrank ℂ (w427199 D.n ℂ)).factorial *
      (Module.finrank ℂ (w427199 D'.n ℂ)).factorial) := fun e => by
    rw [e]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨w451517, le', w603763, sl, sl', -⟩ := s.w451517
  obtain f | f | ⟨rep, f⟩ := w670872.2
  · exact one (tor _ s.R τ.h sl w451517.mu.2.2.2.2.2 τ.w504903.mem.1 (fun _ => ⟨w305471 w575353.le _, w305471 w575353.le _⟩) f)
  · exact one (tor _ s.R' τ.hw sl' le' τ.w504903.w.1 N f)
  obtain ⟨w457498, h'⟩ := ex l rep
  have w731930 := s.hy.2.2.1
  have d : (w825663 D.L ℂ).det ≠ 0 := w084195 D.mem
  have w032096 := fun g => w133764 h (τ.v l) g (f g).1
  have w265582 := fun g => w265582 h (τ.v l) g h' (f g).2.2
  have ca' : ∀ g, ∀ a ∈ v015092 i.U', (w320304 (τ.v l) (w457498 g)).1 *ᵥ a ∈ v015092 i.U' := fun g =>
    (w121806 (P := (v015092 i.U').comap (w320304 (τ.v l) (w457498 g)).1.mulVecLin)).2 fun a m => by
      obtain ⟨b, u, rfl⟩ := w731930.iso.1.ge m
      have u' := w121806.1 le_rfl b u
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← w778369, w265582 g _ u']
      exact w231549 (fun a m => w731930.iso.1.le ⟨a, m, rfl⟩) _ (w032096 g _ u')
  obtain ⟨A, w160042, A1, A2⟩ := w006465 d ((Units.coeHom _).comp ((w320304 (τ.v l)).comp ϱ)) (fun g => (w306240.1 (w595371 h _ g).1).1)
    fun g => w666946 (w595371 h _ g).1 (w032096 g)
  obtain ⟨B, w858269, w971503, w643057⟩ := w006465 (w084195 D'.mem) ((Units.coeHom _).comp ((w320304 (τ.v l)).comp w457498)) (fun g => (w306240.1 (w595371 h' _ g).1).1)
    fun g => w666946 (w595371 h' _ g).1 (ca' g)
  have w470490 := w702364 w603763.1 (w788783 w731930.fac.1)
  have ce : ∀ g ∈ A, i.e * (w320304 (τ.v l) (ϱ g)).1 = (w320304 (τ.v l) (ϱ g)).1 * i.e := fun g m => A2 g m _ w470490
  have w889717 : ∀ g ∈ B, i.e' * (w320304 (τ.v l) (w457498 g)).1 = (w320304 (τ.v l) (w457498 g)).1 * i.e' := fun g m =>
    w643057 g m _ (w702364 w603763.2.1 (w788783 w731930.fac.2))
  have w221971 : i.ψ * s.ε = i.ψ := by
    rw [← w731930.psi.1, Matrix.mul_assoc, swap d w603763.1.2.1 (w180654 w451517.fa.2.2.1) w451517.fa.2.1]
  have eq : ∀ g ∈ A ⊓ B, ∀ y, i.ψ *ᵥ (w320304 (τ.v l) (ϱ g)).1 *ᵥ y = (w320304 (τ.v l) (w457498 g)).1 *ᵥ i.ψ *ᵥ y := fun g m y => by
    have := (w225901 (P := (i.ψ.mulVecLin ∘ₗ (w320304 (τ.v l) (ϱ g)).1.mulVecLin).eqLocus
      ((w320304 (τ.v l) (w457498 g)).1.mulVecLin ∘ₗ i.ψ.mulVecLin))).2 (fun ω u a v => ?_) (w470490.1.2.2.1 y)
    · replace this : i.ψ *ᵥ (w320304 (τ.v l) (ϱ g)).1 *ᵥ i.e *ᵥ y = (w320304 (τ.v l) (w457498 g)).1 *ᵥ i.ψ *ᵥ i.e *ᵥ y := this
      rwa [mulVec_mulVec y, ← ce g m.1, ← mulVec_mulVec, mulVec_mulVec _ i.ψ i.e, mulVec_mulVec _ i.ψ i.e, w731930.psi.1] at this
    · obtain ⟨z, hz⟩ := w451517.fa.2.2.2 _ (w364232 u)
      have k : ∀ b, i.ψ *ᵥ w871141 ω *ᵥ b = z • i.ψ *ᵥ b := fun b => by
        rw [mulVec_mulVec, ← w221971, Matrix.mul_assoc, hz, Matrix.mul_smul, smul_mulVec]
      show i.ψ *ᵥ (w320304 (τ.v l) (ϱ g)).1 *ᵥ w871141 ω *ᵥ a = (w320304 (τ.v l) (w457498 g)).1 *ᵥ i.ψ *ᵥ w871141 ω *ᵥ a
      rw [mulVec_mulVec a, ← (w306240.1 (w595371 h _ g).1).2 _ (w364232 u), ← mulVec_mulVec, k, k, mulVec_smul, w731930.psi.2 _ (w032096 g a v),
        w731930.psi.2 a v, ← w265582 g a v, mulVec_mulVec _ i.e', w889717 g m.2, ← mulVec_mulVec]
  obtain ⟨w648101, w774279⟩ := w156992 ((A ⊓ B).map ((w320304 (τ.v l)).comp ϱ)) ⟨by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨w595371 h _ g, w163699.2 fun z u => u ▸ ce g m.1⟩, by
    rintro _ ⟨g, m, rfl⟩ y r b j
    have := (int h' (τ.v l) g).v821038 b one_pos.le (((τ.v l).ν.nonneg _).trans (b j)) j
    rwa [one_mul, ← eq g m] at this⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right] at w648101 w774279
  have w269440 := Subgroup.index_dvd_of_le (K := Γ₁) (H := (w646443 D.L (τ.v l).toVal τ.h (τ.r l)).comap ((w320304 (τ.v l)).comp ϱ) ⊓ (A ⊓ B))
    fun g m => ⟨⟨⟨(w595371 h _ g).1, w163699.2 (by
      rintro _ ⟨σ, rfl⟩
      exact A2 g m.2.1 _ (w470490.map σ w400170))⟩, w614498 g (v062926 h _ g (f g).2.1)⟩, m.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right] at w269440
  have ne := mul_ne_zero w648101 (Subgroup.index_inf_ne_zero w160042 w858269)
  exact ⟨ne_zero_of_dvd_ne_zero ne w269440, (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) w269440).trans
    (Nat.mul_le_mul w774279 (Subgroup.index_inf_le.trans (Nat.mul_le_mul A1 w971503)))⟩⟩⟩
end w581521.w608183.v463352
