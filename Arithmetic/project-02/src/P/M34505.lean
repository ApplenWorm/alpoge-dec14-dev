import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w608238 : w149045 := by
  intro hC hS w775492 hK L _ S G e ζ lam D
  obtain ⟨-, hcu, -, -, -, w114966, -⟩ := hS L S
  obtain ⟨-, -, -, w475049, -, -, -, -⟩ := hK L S G e ζ lam D
  have w032096 := fun i => w775492 L _ _ (S.X i) (S.X (G.I.π i)) (G.I.φ i)
  have hT : ∀ q i, G.T q (G.I.π i) = G.I.φ i (q i) * (S.X (G.I.π i)).D (G.I.φ i (S.X i).x) ^ 2 := fun q i => by
    change G.Φ q _ * (S.X _).D (G.Φ _ _) ^ 2 = _
    rw [G.map, G.map]
  have mem : ∀ (m : ℤ) i y, y ∈ (S.X i).R 2 (m • S.w426872 i) ↔
      ∀ P : w877358 L (S.K i), P.v494659 (-(2 * (S.X i).K P + m * S.w426872 i P)) y := fun m i y => by
    simp [Frame.R, hC.w335429 L _ _ y]
  have carry : ∀ (m : ℤ) i y, y ∈ (S.X i).R 2 (m • S.w426872 i) →
      G.I.φ i y * (S.X (G.I.π i)).D (G.I.φ i (S.X i).x) ^ 2 ∈ (S.X (G.I.π i)).R 2 (m • S.w426872 (G.I.π i)) := by
    intro m i y hy
    rcases eq_or_ne y 0 with rfl | h0
    · simp
    refine (mem _ _ _).2 fun P' => .inr ?_
    obtain ⟨P, rfl⟩ := (w877358.w455234 ⟨(G.I.φ i).toRingEquiv, .refl L, (G.I.φ i).commutes⟩).2 P'
    have h1 := ((w032096 i).2.2 P _ rfl).1 y h0
    have h2 := (P.w428718 h0).1 ((mem _ _ _).1 hy P)
    have h3 := (w475049 ⟨i, P⟩).1
    rw [G.w059037] at h3
    rw [((hcu _ _).trans (if_congr h3 rfl rfl)).trans (hcu i P).symm]
    omega
  have sec := fun q => w114966 2 0 q fun _ _ => rfl
  simp only [Pi.zero_apply, add_zero] at sec
  have res : ∀ q ∈ S.w380327 2 0, ∀ β ∈ S.v259673,
      (G.π β).2.val (G.T q (G.π β).1 * S.gen (G.π β) ^ (2 : ℤ)) = β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) := by
    intro q hq β hβ
    have h1 := (mem _ _ _).1 (((sec q).1 hq).1 β.1) β.2
    rw [hcu, if_pos hβ, mul_one] at h1
    have h2 := ((w032096 β.1).2.2 β.2 _ rfl).2 _ h1
    rw [← hT] at h2
    rw [w753444.gen, w753444.gen, if_pos hβ, if_pos ((w475049 β).1.2 hβ), zpow_ofNat, zpow_ofNat, ← h2, G.w059037]
    rfl
  have chain : ∀ f : ∀ i, S.K i, (fun i => (S.X i).D (G.Φ f i)) =
      G.Φ (fun i => (S.X i).D (f i)) * fun i => (S.X i).D (G.Φ (fun j => (S.X j).x) i) := fun f => funext fun i => by
    obtain ⟨i, rfl⟩ := G.I.π.surjective i
    rw [Pi.mul_apply, G.map, G.map, G.map, (w032096 i).2.1]
  have w857491 : ∀ (k : ℕ) q, (G.T ^ k) q =
      (G.Φ ^ k) q * (fun i => (S.X i).D ((G.Φ ^ k) (fun j => (S.X j).x) i)) ^ 2 := fun k q => by
    induction k with
    | zero => exact funext fun i => by simp [(S.X i).hD]
    | succ k ih =>
      rw [pow_succ', pow_succ', End.mul_apply, ih, AlgEquiv.mul_apply, AlgEquiv.mul_apply, chain, mul_pow,
        ← mul_assoc, ← map_pow, ← map_mul]
      rfl
  have one : G.T ^ e = 1 := LinearMap.ext fun q => by
    rw [w857491, D.pow]
    exact funext fun i => by simp [(S.X i).hD]
  have w939442 : ∀ i y, G.T (Pi.single i y) = Pi.single (G.I.π i) (G.T (Pi.single i y) (G.I.π i)) := fun i y => by
    funext j
    obtain ⟨j, rfl⟩ := G.I.π.surjective j
    rcases eq_or_ne j i with rfl | h
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (G.I.π.injective.ne h), hT, Pi.single_eq_of_ne h, map_zero, zero_mul]
  refine ⟨⟨D.pos, D.prim, ?_, fun q hq => (sec _).2 ⟨fun i => ?_, fun β hβ => ?_⟩, fun q _ => by rw [one]; rfl⟩, one,
    ?_, fun i φ h y => ?_, res⟩
  · have : ∀ i, Module.Finite L ((S.X i).R 2 ((2 : ℤ) • S.w426872 i)) := fun i => hC.w581873 L _ _
    refine Module.Finite.of_injective (LinearMap.pi fun i => ((LinearMap.proj i).domRestrict (S.w380327 2 0)).codRestrict
      ((S.X i).R 2 ((2 : ℤ) • S.w426872 i)) fun q => ((sec _).1 q.2).1 i) fun q q' h => ?_
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  · obtain ⟨i, rfl⟩ := G.I.π.surjective i
    rw [hT]
    exact carry 2 i _ (((sec q).1 hq).1 i)
  · obtain ⟨β, rfl⟩ := G.π.surjective β
    have h := (w475049 β).1.1 hβ
    rw [← G.w224517, res q hq β h, res q hq _ (S.w093545.2 h)]
    exact ((sec q).1 hq).2 β h
  · rintro i _ ⟨y, hy, rfl⟩
    refine ⟨_, ?_, (w939442 i y).symm⟩
    have := carry 1 i y (by rwa [one_smul])
    rw [one_smul] at this
    rw [hT, Pi.single_eq_same]
    exact this
  · have h1 : G.I.π i = i := h.1
    have h2 := w939442 i y
    rw [h1] at h2
    rw [h2]
    congr 1
    change G.Φ _ i * (S.X i).D (G.Φ _ i) ^ 2 = φ y * (S.X i).D (φ (S.X i).x) ^ 2
    rw [show ∀ f, G.Φ f i = φ (f i) from h.2.1, show ∀ f, G.Φ f i = φ (f i) from h.2.1, Pi.single_eq_same]

end w439130.w902588.w526801
