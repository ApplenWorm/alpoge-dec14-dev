module

public import P.M25886
public import P.M02656
public import P.M76592

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace w357961.v174784.w807322
open v747052.Sub

variable {r₀ : w879198 (w142571 w656522) (w142571 w656522)} {I : Finset w656522} (F : w448677 r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def w619618 (u : F.C) : Prop := u = F.pc w142571.v665726 ∨ ∃ x b, w338030 I x ∧ 0 < w894781 I x ∧ u = F.w592866 x b
def w013775 (τ : F.R) : Prop := τ = F.pr w142571.v665726 ∨ ∃ x b, w338030 I x ∧ 0 < w894781 I x ∧ τ = F.sτ x b

theorem w150322 (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (w499190 0 fun _ => F.pr w142571.v665726) (w499190 0 fun _ => F.pc w142571.v665726) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.w088060 (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.v182645 _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem w088060 [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, w619618 F (a i)) (v : Matrix μ ι ℚ) :
    w911103 F.r (F.pc w142571.v665726) (F.pr w142571.v665726) a v := fun c hc => F.w088060 a v c hc ha

theorem w185196 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, w013775 F (b k)) (v : Matrix κ μ ℚ) :
    w557975 F.r (F.pc w142571.v665726) (F.pr w142571.v665726) b v := fun c hc => F.w185196 b v c hc hb

structure v200799 {C R : Type} (r : w879198 C R) (w249014 : F.C → C) (fr : F.R → R) : Prop where
  w017790 : r.w633124
  w747782 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map w249014 ∘ a) m = F.r.N b a m
  w341740 : ∀ u, w619618 F u → r.w170130 (w249014 u) (w249014 (F.pc w142571.v665726))
  w821800 : ∀ τ, w013775 F τ → r.w173425 (fr τ) (fr (F.pr w142571.v665726))

variable {F} {C R : Type} {r : w879198 C R} {w249014 : F.C → C} {fr : F.R → R} {ρ : w256928 r}

def w008376 (w249014 : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : w875043 ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, w619618 F u ∧ w013775 F τ ∧ U = w373349 W (w249014 u) ∧ U = v569334 W (fr τ)

theorem w305332 (b : ℝ) : w051151 0 b = 0 ∨ w051151 0 b = 1 := by
  unfold w051151
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace v200799
variable (E : v200799 F r w249014 fr) (W : w875043 ρ (w249014 (F.pc w142571.v665726)) (fr (F.pr w142571.v665726)))
include E

theorem v433296 (b : Tag F.R) (a : Tag F.C) : r.v122109 (b.map fr) (a.map w249014) = F.r.v122109 b a :=
  congrArg NNReal.toReal (E.w747782 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem w227849 {a : ι → F.C} (ha : ∀ i, w619618 F (a i)) (q : Matrix μ ι ℚ) :
    w322504.w553964 (M := W.N) (w270753 q fun i => w373349 W (w249014 (a i))) = F.r.N (w499190 0 fun _ => F.pr w142571.v665726) (w499190 0 a) q := by
  rw [w807322.w227849 (fun i => E.w341740 _ (ha i)), ← E.w747782]
  rfl

theorem w524602 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, w013775 F (b k)) (p : Matrix κ μ ℚ) :
    w322504.w553964 (M := W.N) (w581994 p fun k => v569334 W (fr (b k))) =
      Fintype.card μ - F.r.N (w499190 0 b) (w499190 0 fun _ => F.pc w142571.v665726) p := by
  rw [w807322.w524602 (fun k => E.w821800 _ (hb k)), ← w150322 F μ, ← E.w747782, ← E.w747782]
  rfl

theorem w038050 : w322504.w553964 (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.w524602 W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [w041185, F.r.zero] using h

theorem w586601 (h : w333854 r₀) {x : w142571 w656522} (hx : w338030 I x) :
    w180619 r (fun (_ : Bool) y => w249014 (F.pc (w745815 x y))) (fun _ y => fr (F.pr (w745815 x y)))
      fun _ _ => w142571.w401833 I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.w047643
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.w745815 _) fun _ => hx.w745815 _, ← E.w747782]
  rfl

theorem w778545 (h : w333854 r₀) {x : w142571 w656522} (hx : w338030 I x) (b : ℝ) :
    w008376 w249014 fr W (W.read Unit (ρ.v036057 ⟨fr (F.pr w142571.v665726), 0⟩ (fun y => w249014 (F.pc (w745815 x y))) 0 b)) := by
  have h0 : w745815 x 0 = w142571.v665726 := ite_eq_left le_rfl
  have hF := E.w586601 h hx
  have hc : ∀ _ : Bool, w249014 (F.pc (w745815 x 0)) = w249014 (F.pc w142571.v665726) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (w745815 x 0)) = fr (F.pr w142571.v665726) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (w142571.w401833 I x x)).eq_or_lt with hσ | hσ
  · have hb := w443997 ρ ⟨fr (F.pr w142571.v665726), 0⟩ (fun y => w249014 (F.pc (w745815 x y))) 0 b
    rw [h0] at hb
    have hl := w542929 W le_sup_right ((w972527 _).le.trans hb.1) (hb.2.trans (w972527 _).ge)
    rw [w972527, hF.w072923 hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases w305332 b with e | e <;> rw [e] at hl
    · exact .inl (w322504.w481802 bot_le (by simp [hl, w322504.w629957])).symm
    · exact .inr (.inl (w322504.w481802 le_top (by simp [hl, E.w038050 W])))
  · have hu : w619618 F (F.w592866 x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : w013775 F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.w071578 hc hr ρ E.w017790 true (Real.sqrt_pos.1 hσ)
        ⟨E.w341740 _ hu, fun y hy => (E.v433296 ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.v433296 ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.w943966 hc hr ρ E.w017790 true (Real.sqrt_pos.1 hσ)
        ⟨E.w821800 _ hτ, fun y hy => (E.v433296 ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.v433296 ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end v200799

variable {W : w875043 ρ (w249014 (F.pc w142571.v665726)) (fr (F.pr w142571.v665726))}

theorem w666964 {U : ι → W.N.Sub Unit} (hU : ∀ i, w008376 w249014 fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, w619618 F (a i)) ∧ w270753 q U = w270753 q' fun i => w373349 W (w249014 (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), w619618 F u ∧ v345744 (fun m => q m i) (U i) = v345744 v (w373349 W (w249014 u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (v747052.Sub.v985778 _).trans (le_bot_iff.1 (v750146.2 (le_top.trans (v306500 _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, w182222]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha w573381 using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => w573381 i⟩

theorem w755997 {K : κ → W.N.Sub Unit} (hK : ∀ k, w008376 w249014 fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, w013775 F (b k)) ∧ w581994 p K = w581994 p' fun k => v569334 W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), w013775 F τ ∧
      (K k).v663963 (fun _ m => p k m) = (v569334 W (fr τ)).v663963 fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, w001818]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (v726718 _).trans (v306500 _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb w573381 using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => w573381 k⟩

end w357961.v174784.w807322
