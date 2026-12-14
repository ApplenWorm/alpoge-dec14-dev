module

public import P.M53678

public import P.M16058

public import P.M49629

namespace w357961.w534253.w357961.w080701.w052702
export _root_.w357961.w080701.w052702 (w158826 w084757 w224517)
end w357961.w534253.w357961.w080701.w052702
namespace w357961.w534253.w357961.w080701.w910652
export _root_.w357961.w080701.w910652 (w355524 w541476 w242266 w518993)
end w357961.w534253.w357961.w080701.w910652
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w049190 w689043 w645499 w404810 w331788)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w910652
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w910652

open w903466

variable {p : ℕ} [Fact p.Prime]

private theorem w433584 {M₀ N : w322504 (w702044 p)} (φ : M₀.Hom N.tov747052)
    (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (φ.app Unit S) = w322504.w553964 S) {J : Type} {x x' : J → M₀.F}
    (h : w560912.w469112 (fun j => w322504.w842033 φ hφ (x j)) fun j => w322504.w842033 φ hφ (x' j)) :
    w560912.w469112 x x' := by
  refine ⟨fun j => (w322504.w699730 φ hφ).1 (h.w224517 j), fun i j => ?_⟩
  have o := (w322504.w699730 φ hφ).1 (h.w224517 i)
  obtain ⟨k, k'⟩ := h.w990904 i j
  rw [(h.w224517 i).w584887, w322504.w314965, w322504.w314965] at k k'
  exact ⟨(o.w584887 _).2 k, (o.w584887 _).2 k'⟩

private theorem w564226 {W : w630197 p} (D : v873289 W) {γ : ℝ → NNReal} (hγ : w485894 p γ)
    (n : ℕ) : (D.B w910652.all).F γ (e p n) = D.w173384 γ (v724479 p n) := by
  rw [D.link _ _ _ hγ (by simp [e])]
  congr 1
  funext ω
  simp [v489398, e, Finsupp.sum_single_index]

theorem w740561 {M M' : w322504.{0} (w702044 p)} (B : w052702 p M) (B' : w052702 p M')
    {𝒦 : Set (M.F × M'.F)} (w209780 : w123835 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦)
    (hH : ∀ φ, w736061 p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦) {γ} (hγ : w485894 p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (w864331 p 0), B'.H γ (w864331 p 0)) ∈ 𝒦 := by
  have key := w052702.w158826 B B' w209780 1 0 (fun d hd => hF d fun h0 => hd (by simp [w509259, h0]))
    (fun φ hφ _ => by convert hH φ hφ using 3; rfl) hγ
  refine ⟨by simpa using key.1 (e p 0) (by simp [e]), ?_⟩
  convert key.2 (w864331 p 0) (w689043 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) using 3
  rfl

theorem w479580 {M : w322504.{0} (w702044 p)} (B : w052702 p M) {σ : Type} [Fintype σ] [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) :
    w560912.w469112 (fun j : σ × {γ : ℝ → ℝ≥0 // w485894 p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (w864331 p (n j.1)) := by
  obtain ⟨C, -, hmem, w028350⟩ := w052702.w084757 B (fun α => e p (n α)) (fun α => w864331 p (n α))
    (fun α => w689043 _) (fun α β => by simp [w049190, hn.eq_iff])
  exact ⟨fun j => w052702.w224517 B j.2.2 (w689043 _) (by simp [w049190]), fun i j =>
    ⟨w028350 _ _ i.2.2 _ (hmem _ _ j.2.2).1, w028350 _ _ i.2.2 _ (hmem _ _ j.2.2).2⟩⟩

theorem w783092 (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, w355524 t := by
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨fun l => ⟨fun m => Nat.pair (f l) m, fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩,
    fun a b hab => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', h⟩
  exact hab (f.injective (Fin.val_injective (Nat.pair_eq_pair.1 h).1.symm))

theorem w355524.v109856 {L : Type} {t : L → ℕ ↪ ℕ} (h : w355524 t) :
    Function.Injective fun l => t l 0 := fun a b e =>
  by_contra fun hab => Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : w630197 p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : w355524 s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : w355524 t)

include hq hs ht

theorem w038987 : ∃ (M₀ : w322504.{0} (w702044 p)) (φ ψ : M₀.tov747052.Hom W.M.tov747052)
    (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (φ.app Unit S) = w322504.w553964 S)
    (hψ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (ψ.app Unit S) = w322504.w553964 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, w834178 i y) → ∃ x, w322504.w842033 φ hφ x = y (s α) ∧
      w322504.w842033 ψ hψ x = (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun l => y (t ⟨α, l⟩) := by
  let R : Set (W.M.F × W.M.F) := {z | ∀ᶠ i in Filter.atTop, z = (0, 0) ∨
    ∃ (α : σ) (y : (ℕ ↪ ℕ) → W.M.F), w910652.w834178 i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun l => y (t ⟨α, l⟩))}
  obtain ⟨M₀, φ, ψ, hφ, hψ, hR⟩ := w910652.w578896 R
    (Filter.Eventually.of_forall fun _ => Or.inl rfl) fun {ρ κ} _ _ v z a hz => by
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 fun k => hz k).exists
    refine w910652.w441989 (I := fun α => w490805 p (s α) i)
      (fun α β h => w910652.w689074 (hs h)) hq
      (g := fun α k => w910652.w876644 ((w910652.v743419.v221347 i (s α) (t ⟨α, k⟩)).some.w733344 p))
      (I' := fun α k => w490805 p (t ⟨α, k⟩) i) (fun α k => w910652.v743419.move _)
      (fun a b h => w910652.w689074 (ht h))
      v z a fun k => ?_
    rcases hi k with h0 | ⟨α, y, hy, hk⟩
    · exact Or.inl h0
    obtain ⟨x, hx, hxy⟩ := w910652.w834178.w404701 hy (s α)
    refine Or.inr ⟨α, x, hx, ?_⟩
    rw [hk, hxy]
    congr 2
    exact congrArg (w381257 Finset.univ) (funext fun l => (hy.carry _ _ _).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => hR _ (hy.mono fun i hi => Or.inr ⟨α, y, hi, rfl⟩)⟩

theorem w829666 [DecidableEq σ] (D : v873289 W) :
    ∃ (M₀ : w322504.{0} (w702044 p)) (φ ψ : M₀.tov747052.Hom W.M.tov747052)
    (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (φ.app Unit S) = w322504.w553964 S)
    (hψ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (ψ.app Unit S) = w322504.w553964 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // w485894 p γ} → M₀.F), w560912.w469112 x x' ∧ ∀ α γ,
      w322504.w842033 φ hφ (x (α, γ)) = D.w173384 γ.1 (v724479 p (s α 0)) ∧ w322504.w842033 ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun l =>
          D.w173384 (γ.1 ∘ w645499 p √(q α)) (v724479 p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, w462571⟩ := w038987 (W := W) hq hs ht
  set B := D.B w910652.all
  have key : ∀ j : σ × {γ // w485894 p γ}, ∃ z : M₀.F × M₀.F,
      w322504.w842033 φ hφ z.1 = B.F j.2 (e p (s j.1 0)) ∧
      w322504.w842033 ψ hψ z.1 = (NNReal.sqrt (q j.1))⁻¹ •
        w381257 Finset.univ (fun l => D.w173384 (j.2 ∘ w645499 p √(q j.1)) (v724479 p (t ⟨j.1, l⟩ 0))) ∧
      w322504.w842033 φ hφ z.2 = B.H j.2 (w864331 p (s j.1 0)) := by
    rintro ⟨α, γ, hγ⟩
    obtain ⟨B₁, hB₁⟩ := w910652.w242266 B (s α)
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    obtain ⟨B₂, hB₂⟩ := w910652.w541476 B (t := fun l : Fin (q α) => t ⟨α, l⟩)
      (fun a b hab => ht (by simpa using hab)) (NNReal.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))
    have hcast : ((NNReal.sqrt (q α) : NNReal) : ℝ) = √(q α : ℝ) := by simp
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := w740561 B₁ B₂ (w910652.w943272 φ ψ hφ hψ)
      (fun d hd => by
        rw [(hB₁ 1 (w485894.const 1)).1 d, (hB₂ 1 (w485894.const 1)).1 d hd]
        exact (w462571 α _ (w910652.w632164 D hd)).imp fun x h => Prod.ext h.1 h.2)
      (fun φ' hφ' => by
        rw [(hB₁ 1 (w485894.const 1)).2 φ', (hB₂ 1 (w485894.const 1)).2 φ' hφ']
        exact (w462571 α _ (w910652.w341684 D hφ')).imp fun x h => Prod.ext h.1 h.2) hγ
    simp only [Prod.mk.injEq] at hx hx'
    refine ⟨(x, x'), by rw [hx.1, (hB₁ γ hγ).1, w331788], ?_, by rw [hx'.1, (hB₁ γ hγ).2, w404810]⟩
    rw [hx.2, (hB₂ γ hγ).1 _ (by simp [e])]
    congr 2
    funext l
    rw [w331788, ← hcast, w564226 D (hcast ▸ w518993 hγ (by simpa using hq α))]
  choose z hz using key
  refine ⟨M₀, φ, ψ, hφ, hψ, fun j => (z j).1, fun j => (z j).2, w433584 φ hφ ?_,
    fun α γ => ⟨(hz (α, γ)).1.trans (w564226 D γ.2 _), (hz (α, γ)).2.1⟩⟩
  rw [show (fun j => w322504.w842033 φ hφ (z j).1) = _ from funext fun j => (hz j).1,
    show (fun j => w322504.w842033 φ hφ (z j).2) = _ from funext fun j => (hz j).2.2]
  exact w479580 B (n := fun α => s α 0) (w910652.w355524.v109856 hs)

end w357961.w534253.w357961.w080701.w910652
