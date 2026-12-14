import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
namespace v183703
open Polynomial NumberField Finset
open Polynomial.Bivariate (swap)
open scoped Classical

variable {L : Type}

def w003193 (w733626 : L → Finset L) (w839332 : Finset L) (x : L) (i : ℕ) : Finset L :=
  Nat.rec (motive := fun _ => Finset L) {x} (fun _ R => R ∪ (R \ w839332).biUnion w733626) i

variable (w733626 : L → Finset L) (w839332 : Finset L) (x : L)

theorem w872953 : Monotone (w003193 w733626 w839332 x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem w347049 (I : ℕ → L → Prop) (m : ℕ) (h0 : I 0 x)
    (hs : ∀ i v v', i < m → I i v → v ∉ w839332 → v' ∈ w733626 v → I (i + 1) v') :
    ∀ i ≤ m, ∀ v ∈ w003193 w733626 w839332 x i, ∃ j ≤ i, I j v := by
  intro i
  induction i with
  | zero => intro _ v w573381; exact ⟨0, le_rfl, by rw [mem_singleton.1 w573381]; exact h0⟩
  | succ i ih =>
    intro hi v w573381
    rcases mem_union.1 w573381 with w573381 | w573381
    · obtain ⟨j, hj, h⟩ := ih (by omega) v w573381
      exact ⟨j, by omega, h⟩
    · obtain ⟨u, hu, w573381⟩ := mem_biUnion.1 w573381
      obtain ⟨j, hj, h⟩ := ih (by omega) u (mem_sdiff.1 hu).1
      exact ⟨j + 1, by omega, hs j u v (by omega) h (mem_sdiff.1 hu).2 w573381⟩

theorem w986700 (m : ℕ) (hc : (w003193 w733626 w839332 x m).card ≤ m) :
    ∃ i < m, w003193 w733626 w839332 x (i + 1) = w003193 w733626 w839332 x i := by
  by_contra h
  push Not at h
  have : ∀ i ≤ m, i + 1 ≤ (w003193 w733626 w839332 x i).card := by
    intro i
    induction i with
    | zero => intro _; simp [w003193]
    | succ i ih =>
      intro hi
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨w872953 w733626 w839332 x (Nat.le_succ i), (h i (by omega)).symm⟩)
      have := ih (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
  have := this m le_rfl
  omega

theorem w801876 (i : ℕ) (hs : w003193 w733626 w839332 x (i + 1) = w003193 w733626 w839332 x i)
    (hB : ∀ v ∈ w003193 w733626 w839332 x i, v ∉ w839332) (v : L) :
    v ∈ w003193 w733626 w839332 x i ↔ Relation.ReflTransGen (fun a b => b ∈ w733626 a) x v := by
  constructor
  · intro w573381
    obtain ⟨_, _, h⟩ := w347049 w733626 w839332 x (fun _ v => Relation.ReflTransGen (fun a b => b ∈ w733626 a) x v) i .refl
      (fun _ _ _ _ h _ h' => h.tail h') i le_rfl v w573381
    exact h
  · intro h
    induction h with
    | refl => exact w872953 w733626 w839332 x (Nat.zero_le i) (mem_singleton_self x)
    | tail _ h' ih =>
      rw [← hs]
      exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2 ⟨ih, hB _ ih⟩, h'⟩)

end v183703

open v183703 Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

theorem w033666 : w844380 → v297605 → w209888 → w608183 := by
  intro w523972 e2 w694113 K L _ _ _ _ S w385834 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD hC
  obtain ⟨w839332, hB, w926297⟩ := e2 K L S w385834 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨w243587, -, -, r₁, r₂, r₁₂, -, -⟩ := hD
  set w733626 : L → Finset L := fun v => (w715738 O₁ v).biUnion fun y => w715738 (swap O₂) y with hnx
  have w424931 : v155653 O₁ O₂ = fun a b => b ∈ w733626 a := by
    funext a b; simp [v155653, hnx]
  have dist := w523972 K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have hwt : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => ((dist 0 0 0).1 w hw).le
  have hm := S.P.w078760
  have hM : 1 ≤ S.P.M := by have := S.P.hM; omega
  have hM' : 1 ≤ S.P.M' := le_trans (by have := S.P.hQ; have := S.P.hD; exact Nat.succ_le_of_lt (by positivity)) S.P.hM'
  have hT : 16 * S.P.m ≤ S.P.T := by
    refine le_trans ?_ S.P.hT
    calc 16 * S.P.m = 16 * 1 * S.P.m ^ 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  have hs₀ : 1 ≤ S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  have hE : 1 ≤ S.P.E := le_trans (by have := S.P.hs₁; exact Nat.succ_le_of_lt (by
    have : 0 < S.P.s₁ := by omega
    positivity)) S.P.hE
  have hG : (1 : ℝ) ≤ 12 * S.P.m * S.P.w950745 := by
    have : 1 ≤ 12 * S.P.m * S.P.w950745 := Nat.succ_le_of_lt (by unfold w478944.w950745; positivity)
    exact_mod_cast this
  let I : L → ℕ → L → Prop := fun x i v => (∃ n, n + 2 * i = 2 * S.P.m + 2 ∧ w262278 w385834 n v) ∧
    S.P.E * S.A.hh v ≤ (i + 1) * (12 * S.P.m * S.P.w950745) * S.U ∧ S.P.s₀ * S.A.hh v ≤ S.U ∧
    S.P.T * S.w283051 τ₁ x v ≤ 2 * i * S.Λ.wt ∧ S.P.T * S.w283051 τ₂ x v ≤ 2 * i * S.Λ.wt
  have hI0 : ∀ x ∈ S.X, I (S.s x) 0 (S.s x) := by
    intro x hx
    have h := (S.w117456 x hx).2.2
    have h0 := S.A.nonneg (S.s x)
    have a : (1 : ℝ) ≤ S.P.s₀ := by exact_mod_cast hs₀
    have b : (1 : ℝ) ≤ S.P.E := by exact_mod_cast hE
    refine ⟨⟨_, rfl, (w243587.2 x hx).1⟩, ?_, ?_, ?_, ?_⟩
    · have : S.P.E * S.A.hh (S.s x) ≤ S.U := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.E) h0]
      push_cast; nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.s₀) h0]
    · simp [v232698.w283051, (dist _ 0 0).2.2.2.1 S.P.hD]
    · simp [v232698.w283051, (dist _ 0 0).2.2.2.1 S.P.hD]
  have w536135 : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  have hI : ∀ x ∈ S.X, ∀ i ≤ S.P.m, ∀ v ∈ w003193 w733626 w839332 (S.s x) i, ∃ j ≤ i, I (S.s x) j v := by
    intro x hx
    refine w347049 w733626 w839332 _ (I (S.s x)) S.P.m (hI0 x hx) ?_
    rintro i v v' hi ⟨⟨n, hn, hd⟩, h₁, -, h₃, h₄⟩ w573381 hv'
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    obtain ⟨y, hy, hv'⟩ := mem_biUnion.1 hv'
    obtain ⟨g₁, g₂⟩ := (w926297 v w573381 n hd).2.2 y hy
    obtain ⟨g₂, hd'⟩ := g₂ v' hv'
    obtain ⟨k₁, k₂, k₃, k₄⟩ := w694113 K L S ρ₁ ρ₂ τ₁ τ₂ v y v' i r₁.1 r₁₂ r₂.2.1 hi.le g₁ g₂ h₁
    have t₁ : S.w283051 τ₁ (S.s x) v' ≤ S.w283051 τ₁ (S.s x) v + S.w283051 τ₁ v v' := (dist _ _ _).2.2.1
    have t₂ : S.w283051 τ₂ (S.s x) v' ≤ S.w283051 τ₂ (S.s x) v + S.w283051 τ₂ v v' := (dist _ _ _).2.2.1
    refine ⟨⟨n, by omega, hd'⟩, ?_, k₂, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₁ w536135]
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₂ w536135]
  have w305471 : ∀ (b : ℝ) (j : ℕ), j ≤ S.P.m → S.P.T * b ≤ 2 * j * S.Λ.wt → 8 * b ≤ S.Λ.wt := by
    intro b j hj h
    have a : (16 : ℝ) * S.P.m ≤ S.P.T := by exact_mod_cast hT
    have a' : (j : ℝ) ≤ S.P.m := by exact_mod_cast hj
    have a'' : (3 : ℝ) ≤ S.P.m := by exact_mod_cast hm
    by_contra hb
    push Not at hb
    nlinarith [mul_le_mul_of_nonneg_right a' hwt, mul_le_mul_of_nonneg_right a hwt]
  refine ⟨w839332.biUnion fun b => S.X.filter fun x => b ∈ w003193 w733626 w839332 (S.s x) S.P.m, ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ S.P.m fun b _ => ?_).trans ?_
    · rw [← card_image_of_injective _ S.s.injective]
      refine hC (τ₁.u S.s b) _ fun v w573381 => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 w573381
      obtain ⟨hx, hb⟩ := mem_filter.1 hx
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl b hb
      exact ⟨(hI0 x hx).2.2.1, w305471 _ j hj h.2.2.2.1⟩
    · calc _ ≤ 3 * S.P.m * S.P.w370372 * S.P.m := Nat.mul_le_mul_right _ hB
        _ = _ := by unfold w478944.fail; ring
  · intro x hx hF
    have hoff : ∀ v ∈ w003193 w733626 w839332 (S.s x) S.P.m, v ∉ w839332 := fun v w573381 hb =>
      hF (mem_biUnion.2 ⟨v, hb, mem_filter.2 ⟨hx, w573381⟩⟩)
    have hcard : (w003193 w733626 w839332 (S.s x) S.P.m).card ≤ S.P.m := by
      refine hC (τ₁.u S.s (S.s x)) _ fun v w573381 => ?_
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl v w573381
      refine ⟨h.2.2.1, ?_⟩
      rw [(dist _ _ 0).2.1]
      exact w305471 _ j hj h.2.2.2.1
    obtain ⟨i, hi, hs⟩ := w986700 w733626 w839332 (S.s x) _ hcard
    have hsub := w872953 w733626 w839332 (S.s x) hi.le
    refine ⟨w003193 w733626 w839332 (S.s x) i, fun v => ?_, (card_le_card hsub).trans hcard, fun v w573381 => ?_⟩
    · rw [w424931]; exact w801876 w733626 w839332 _ i hs (fun v w573381 => hoff v (hsub w573381)) v
    · obtain ⟨j, hj, ⟨n, hn, hd⟩, -, -, -, h⟩ := hI x hx i hi.le v w573381
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have g := w926297 v (hoff v (hsub w573381)) n hd
      refine ⟨g.1, g.2.1, h.trans ?_⟩
      have : (j : ℝ) ≤ S.P.m := by exact_mod_cast (by omega : j ≤ S.P.m)
      gcongr

end w018216.v568754
