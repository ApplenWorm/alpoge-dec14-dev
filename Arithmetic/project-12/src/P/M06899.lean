module

public import P.M53678
public import P.M57083
public import P.M88062

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w910652
open w903466
variable {p : ℕ} [Fact p.Prime]

theorem w740561 {M M' : w322504.{0} (w702044 p)} (B : w052702 p M) (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)}
    (w209780 : w123835 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, w736061 p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : w485894 p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (w864331 p 0), B'.H γ (w864331 p 0)) ∈ 𝒦 :=
  have h := B.w158826 B' w209780 1 0 (fun d hd => hF d fun e => hd (by simp [e, w509259])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (v107074 0), h.2 _ (w689043 0) (by simp [w910661])⟩

theorem w479580 {M : w322504.{0} (w702044 p)} (B : w052702 p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : w560912.w469112 (fun j : σ × {γ : ℝ → ℝ≥0 // w485894 p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (w864331 p (n j.1)) := by
  obtain ⟨𝒦, -, mem, w990904⟩ := B.w084757 (fun α => e p (n α)) (fun α => w864331 p (n α))
    (fun _ => w689043 _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.w224517 j.2.2 (w689043 _) (by simp),
    fun i j => ⟨w990904 _ _ i.2.2 _ (mem _ _ j.2.2).1, w990904 _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem w783092 (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, w355524 t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem w355524.v109856 {L : Type} {t : L → ℕ ↪ ℕ} (h : w355524 t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : w630197 p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : w355524 s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : w355524 t)
include hq hs ht

theorem w038987 : ∃ (M₀ : w322504.{0} (w702044 p)) (φ ψ : M₀.tov747052.Hom W.M.tov747052)
    (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (φ.app Unit S) = w322504.w553964 S)
    (hψ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (ψ.app Unit S) = w322504.w553964 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, w834178 i y) → ∃ x, w322504.w842033 φ hφ x = y (s α) ∧
      w322504.w842033 ψ hψ x = (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := w578896 (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, w834178 i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, v743419 i (s α) (t ⟨α, l⟩) := fun α l => (v743419.v221347 ..).some
      refine w441989 (I := fun α => w490805 p (s α) i) (fun _ _ ne => w689074 (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => w689074 (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.w404701 (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem w829666 [DecidableEq σ] (D : v873289 W) : ∃ (M₀ : w322504.{0} (w702044 p)) (φ ψ : M₀.tov747052.Hom W.M.tov747052)
    (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (φ.app Unit S) = w322504.w553964 S)
    (hψ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (ψ.app Unit S) = w322504.w553964 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // w485894 p γ} → M₀.F), w560912.w469112 x x' ∧ ∀ α γ,
      w322504.w842033 φ hφ (x (α, γ)) = D.w173384 γ.1 (v724479 p (s α 0)) ∧ w322504.w842033 ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun l => D.w173384 (γ.1 ∘ w645499 p √(q α)) (v724479 p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := w038987 (W := W) hq hs ht
  have link : ∀ γ, w485894 p γ → ∀ n, (D.B all).F γ (e p n) = D.w173384 γ (v724479 p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (v107074 n), e, w037283]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // w485894 p γ}, ∃ x x', w322504.w842033 φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      w322504.w842033 φ hφ x' = (D.B all).H j.2.1 (w864331 p (s j.1 0)) ∧ w322504.w842033 ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        w381257 Finset.univ fun l => D.w173384 (j.2.1 ∘ w645499 p √(q j.1)) (v724479 p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := w242266 (D.B all) (s α)
    obtain ⟨B', hB'⟩ := w541476 (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : w485894 p 1 := w485894.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := w740561 B B' (w943272 φ ψ hφ hψ)
      (fun d hd => (h α _ (w632164 D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (w341684 D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (v107074 0), w331788, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, w404810, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [w331788, link _ (w518993 hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' w727385 using key
  have comm := w479580 (D.B all) hs.v109856
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (w253856 φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), w727385 _⟩⟩
  · rw [hx, hx']; exact comm.w224517 j
  · rw [← w391645 φ hφ, ← w391645 φ hφ, hx, hx', hx, hx']; exact comm.w990904 i j

end w357961.w080701.w910652
