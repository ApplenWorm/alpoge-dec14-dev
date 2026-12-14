import Mathlib
import P.M51919
import P.M98769
import P.M74996
import P.M49573
import P.M98714
import P.M49829
import P.M92409
import P.M73507
import P.M36727

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open v648205.w507089.w413431

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma w447683 {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((v648205.w507089.w836705.v502187.w095299 ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((v648205.w507089.w836705.v502187.w095299 ψ H h) ^ m)
      (v648205.w507089.w836705.v502187.w095299 ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl

theorem w257290 (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (w455493 : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (w547309 : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ w186004 M Q 0)
    (w284395 : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), w186004 M Q k) ≤ W) :
    w878995 (w272462 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => w455493 w hw))
        (orderOf σ) ∧
      w020314 (w272462 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => w455493 w hw))
        (orderOf σ) = ((orderOf σ / w308719 K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, w428071, w592256, hfin, w453817, w030029⟩ := w938644.w693346 σ hσ p hp
  obtain ⟨φ, w398641, w157691, w483415⟩ := w938644.w585352 σ p hp π hπ
  obtain ⟨k, hk⟩ := w284395
  set n := orderOf σ with w910356
  have hn : 0 < n := orderOf_pos σ
  set w538684 : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => w455493 w hw
    with w117710
  have w242213 : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, w157691]
    intro Q
    exact w547309 Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ w242213 with hL
  let w889255 : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, w889255 (Additive.ofMul (QuotientGroup.mk x)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have w553526 : ∀ x : Mˣ, w272462 w538684 (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x)) := fun x => rfl
  have w453135 : ∀ (m : ℕ) (x : Mˣ), ((w272462 w538684) ^ m) (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x)) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((w272462 w538684) ^ m) (w272462 w538684 (Additive.ofMul (QuotientGroup.mk x))) = _
      rw [w553526, ih]
      congr 2
  have hB : (w272462 w538684) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((w272462 w538684) ^ n) (Additive.ofMul (QuotientGroup.mk x)) = Additive.ofMul (QuotientGroup.mk x)
      rw [w453135]
      congr 2
      ext
      simp [w910356, pow_orderOf_eq_one]
  have w496416 : ∀ b, w889255 (w272462 w538684 b) = v648205.w507089.w836705.v502187.w177461 π (w889255 b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show w889255 (w272462 w538684 (Additive.ofMul (QuotientGroup.mk x))) =
        v648205.w507089.w836705.v502187.w177461 π (w889255 (Additive.ofMul (QuotientGroup.mk x)))
      rw [w553526, hgB, hgB, w483415]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := w889255.ker with w880115
  have w117268 : ∀ a ∈ A, w272462 w538684 a ∈ A := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [w496416, ha, map_zero]
  set σA := v648205.w507089.w836705.v502187.w095299 (w272462 w538684) A w117268 with w492202
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have h := w447683 (w272462 w538684) A w117268 n a
    rw [hB] at h
    exact h
  have w546687 : Finite A := by
    have := w938644.w942455 (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), w186004 M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), w186004 M Q k
    let w155750 : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ w155750.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let w997924 := QuotientGroup.lift (V.subgroupOf U) w155750 hV
    have hrange : (Additive.ofMul '' Set.range w997924).Finite := (Set.finite_range w997924).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range w997924 := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : w889255 (Additive.ofMul (QuotientGroup.mk x)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (w157691 x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := w546687
  have := hfin
  have w713276 : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp w453817).1
  have w052411 := v648205.w507089.w413431.w513753 σA n hA
  have w063764 := v648205.w507089.w836705.v502187.w668869 π n hn w428071 (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨w713276.some, rfl⟩) (fun x y _ => w592256 x y)
  have hgsurj : Function.Surjective w889255 := by
    intro v
    obtain ⟨x, hx⟩ := w398641 (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x), by rw [hgB, hx]; rfl⟩
  have w886878 : Function.Exact A.subtype w889255 := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have hex := (v648205.w507089.w413431.w443331 σA (w272462 w538684) (v648205.w507089.w836705.v502187.w177461 π)
    n A.subtype w889255 Subtype.val_injective hgsurj w886878 (fun a => rfl) w496416 hA hB w063764.1).1
    w052411.1 w063764.2.1
  refine ⟨hex.1, ?_⟩
  rw [hex.2, w052411.2, w063764.2.2, one_mul, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = w308719 K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div w030029 (by exact_mod_cast w453817.ne')]

end v349236

end w836705

end w507089

end v648205
