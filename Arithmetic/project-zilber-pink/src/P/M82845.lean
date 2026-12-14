import P.M96930
import P.M32523
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G

theorem v452230 (w367541 : w468798.w153466) (w285968 : w129794) (w924829 : w311857) (w811016 : w753698) (w393090 : w645496.w167404) (w823203 : w527224.w422326) (w941228 : w527224.w368684) (w436702 : w527224.w811967) : v739701 := by
  intro g r
  obtain ⟨κ, hκ⟩ := w393090 g 1 one_pos
  obtain ⟨C, hC, hT⟩ := w823203 g
  obtain ⟨cF, hF⟩ := w941228 g
  obtain ⟨c₂, h₂⟩ := w436702 g
  obtain ⟨e, he⟩ := w021302 C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), ?_⟩
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS w217862 hq h0 hm hb hact w684590 hε w387345
  have w831843 : ∀ τ, w810138.w668408 𝔥 τ → w810138.w496948 𝔥 τ := fun τ h => ((w811016 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (w831843 _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (w217862 hx)
  obtain ⟨v, w573381⟩ := ((w924829 g 𝔥 _ (w831843 _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w462446 : w488775 (B ^ (e + 1)) v := by
    refine w006661 ((hT 𝔥 _ N' v (w831843 _ a0) w573381).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at w387345
  generalize B ^ (e + 1) = X at x1 w462446 w387345
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, w533180⟩ := hF (w527224.w678029 v)
  have hw : ∀ T ∈ w982834 g r, w468798.w074208 (v918804 T) ∈ w624951 g ∧ w990159 (w468798.w074208 (v918804 T)) = w040329 (v918804 T) := fun T hT => by
    have e1 := (w367541 g).1 (v918804 T) hT.2
    exact ⟨by change sym _ ∈ w499241 g; rw [e1]; exact hT.2, congrArg w040329 e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨w006661 (hS γ hγ).1 x1, w006661 (hS γ hγ).2 x1⟩) w462446 _ hm (w006661 hb.2.2.1 x1)
    (hT 𝔥 _ N' v (w831843 _ a0) w573381).1 (le_trans (le_of_eq (by ring)) w387345) fun γ ⟨L, w247127, w187560⟩ => by
      obtain ⟨w747348, w583709⟩ := w684590 γ ⟨L, w247127.trans (by nlinarith), w187560⟩
      rw [← hact, ← (hw _ w747348.1).2]
      refine ((w533180 _ (hw _ w747348.1).1).2 X _ hX (by rw [(hw _ w747348.1).2]; exact w006661 w747348.2.2.1 x1)).2 fun p q => ?_
      refine w583709 (fun T => Φ (w468798.w074208 (v918804 T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((w533180 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact w006661 hT.2.2.1 x1)).1
          (w001993.2 w462446) p q) fun T h => ?_
      rw [(w533180 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (w831843 _ (hq T h)) w573381).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (w811016 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((w285968 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (w831843 _ a0) w573381).2.2.2.1 _ (key τ hτ))⟩)

theorem w343873 {G : ℕ} (γ : w467740 G) {𝔩 w431854 : Lie G} (h : w810138.w773707 (v886128 γ.1) 𝔩 w431854) (hle : w431854 ≤ 𝔩) : w431854 = 𝔩 := by
  have e : ∀ A : v460876 G ℚ, w919917 ℚ γ A = v886128 γ.1 * A * (v886128 γ.1)⁻¹ := fun A => by rw [← w973586]; rfl
  let φ : 𝔩.toSubmodule →ₗ[ℚ] 𝔩.toSubmodule :=
    { toFun := fun A => ⟨v886128 γ.1 * A.1 * (v886128 γ.1)⁻¹, hle ((h A.1).1 A.2)⟩
      map_add' := fun A B => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A => Subtype.ext (by simp) }
  have hi : Function.Injective φ := fun A B hAB => Subtype.ext (by
    rw [← w195912 γ A.1, ← w195912 γ B.1, e A.1, e B.1]
    exact congrArg (fun x : 𝔩.toSubmodule => w919917 ℚ γ⁻¹ x.1) hAB)
  refine le_antisymm hle fun A hA => ?_
  obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hi ⟨A, hA⟩
  have : v886128 γ.1 * B.1 * (v886128 γ.1)⁻¹ = A := congrArg Subtype.val hB
  exact this ▸ (h B.1).1 B.2

theorem w226472 (w079641 : v972529) (w066881 : w867821) (w743280 : w008834) (w399601 : w573018) (w194719 : w583561) : w806851 := by
  intro g r c₀ Γ _ ρ π 𝒯 A a lam Y D T hT h P hP
  obtain ⟨n1, w570428, w074350, w809400⟩ := w194719 g r T (D.mem hT)
  have hb : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  have h1 : ∀ γ ∈ A, ∀ x ∈ w902915 ⊥ T, w919917 ℚ (ρ γ) x ∈ w902915 ⊥ T := fun γ hγ x hx => by
    have a1 := (((w743280 g r).2.2 T (D.mem hT)).2.2.2.2.2 ⊥ hb).1
    have a2 := a1.w784722.1 (w570428 (n1.w784722.2 (h γ hγ)))
    have a3 := (w399601 g r _ ((w066881 g r).2.2.1 _ (D.w462907 γ).1).1).2.2.1 ⊥ T (D.mem hT)
    rw [← (w079641 (g + r)).1] at a3
    have w560602 := w343873 _ a3 (sup_le (((w743280 g r).2.2 _ a2.1).2.1 _ a2.2.2) le_sup_right)
    have w531508 := (w809400 _ (D.w462907 γ).1 x).1 hx
    rw [w902915, w560602, ← w973586] at w531508
    exact w531508
  have h2 : ∀ γ, ∀ x ∈ w902915 ⊥ T, w919917 ℚ (ρ γ) x ∈ w902915 ⊥ T := fun γ => by
    have : γ ∈ Submonoid.closure A := D.gen ▸ Submonoid.mem_top γ
    induction this using Submonoid.closure_induction with
    | mem γ hγ => exact h1 γ hγ
    | one => intro x hx; rwa [map_one, w903492]
    | mul γ δ _ _ a b => intro x hx; rw [map_mul, w238173]; exact a _ (b x hx)
  obtain ⟨p1, -, -, p2, -⟩ := (w743280 g r).2.2 P (D.mem hP)
  refine p1.up (fun x hx => w074350 x (p1.2.1 x hx) ((p2 _ n1.2.1).1 ⟨D.mem hP, n1.2.1, fun y hy => ?_⟩ hx)) n1.2.1
  have a1 : _ ∈ v015092 (w902915 ⊥ T) := D.mon (w902915 ⊥ T).toSubmodule (fun x hx => ⟨n1.2.1 x hx, fun γ => h2 γ x hx⟩) P hP T hT y hy
  have a2 := ((((w743280 g r).2.2 T (D.mem hT)).2.2.1 _ n1).1).2.2 y hy
  convert add_mem a1 a2 using 1
  noncomm_ring

end w228282.w642562.w641763
