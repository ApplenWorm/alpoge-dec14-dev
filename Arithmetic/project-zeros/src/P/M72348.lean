module

public import P.M98809
public import P.M28576

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w707759

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w496391 (S : w911996 D) {n r : ℕ} {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
    (rk : ι → Fin (r + 1)) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, w883580.w849085 n (A x)) {ϱ : ℝ≥0}
    (w041845 : ∀ x, ∀ μ ∈ v383305 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → w036615) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, w131897 → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, w131897 → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (w851296 W (G l)) (w851296 W (G' l)) ≤ η₁ l)
    {V : w131897 → Θ} {E : w131897 → ι → ZMod (p ^ n)} (w736808 : w369767 (v908891 E V))
    (w800715 : ∀ l, w704569 (fun ω (x : {x : ι // rk x < l}) => E ω x) (G' l))
    (hU : ∀ l, w369767 (v908891 (fun ω (x : {x : ι // l ≤ rk x}) => E ω x) (G' l)))
    (u : ι → (ZMod (p ^ n))ˣ) (φ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → φ x t X = φ x t X')
    (hV : ∀ l x, rk x ≤ l → w704569 (fun ω => φ x (V ω) (E ω)) (G' l))
    (w310462 : ∀ l, ∃ y₀ : W.M.F, (B l).w662836 y₀ ∧
      dist (w883580.Cone.v896483 S n (fun x : {x : ι // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) y₀ ≤ η₂ l)
    (w374189 : ∀ l, ∃ z₀ : W.M.F, (B l).w932892 W z₀ ∧
      dist (w883580.Cone.v896483 S n (fun x : {x : ι // l ≤ rk x} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (w444045 W B ϱ (w883580.Cone.v896483 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)))
      (w883580.Cone.v896483 S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  classical
  have w237077 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (v815277 W (B l) ϱ a) (v815277 W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold v815277
    have h1 := w933315 (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).v480196 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).v480196 W)
    have h2 := w933315 a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set M : ℕ → w131897 → ι → ZMod (p ^ n) := fun k ω x =>
    if (rk x : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) else E ω x with hM
  have w344452 : ∀ k, w369767 (M k) := by
    intro k
    have h := w114802.w573425 rk w736808 (fun x => if (rk x : ℕ) < k then u x else 1)
      (fun x t X => if (rk x : ℕ) < k then φ x t X else 0) (fun x t X X' h => by
        split_ifs
        · exact hφ x t X X' h
        · rfl)
    convert h using 1
    funext ω x
    simp only [hM]
    split_ifs <;> simp
  have w575570 : w369767 fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) :=
    w114802.w573425 rk w736808 u φ hφ
  set Z : ℕ → W.M.F := fun k => w883580.Cone.v896483 S n A (M k) with w512847
  have w424931 : ∀ l : Fin (r + 1), dist (v815277 W (B l) ϱ (Z ((l : ℕ) + 1))) (Z l) ≤ 2 * ϱ * η₁ l + 4 * η₂ l := by
    intro l
    have hPQ : ∀ x, l ≤ rk x ↔ ¬ rk x < l := fun x => not_lt.symm
    have sp := fun k => w114802.w924303 S (fun x => rk x < l) (fun x => l ≤ rk x) hPQ hA (w344452 k)
    have w675566 : ∀ k, (l : ℕ) ≤ k → (fun ω (x : {x // rk x < l}) => M k ω x) =
        fun ω (x : {x // rk x < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
      intro k hk
      funext ω x
      have : ((rk x : Fin (r + 1)) : ℕ) < k := lt_of_lt_of_le (Fin.lt_def.1 x.2) hk
      simp only [hM, if_pos this]
    have w001146 : (fun ω (x : {x // l ≤ rk x}) => M l ω x) = fun ω (x : {x // l ≤ rk x}) => E ω x := by
      funext ω x
      have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l := not_lt.2 (Fin.le_def.1 x.2)
      simp only [hM, if_neg this]
    let f : ι → Γ' l → ZMod (p ^ n) := fun x g =>
      if h : ∃ ω, G' l ω = g then φ x (V h.choose) (E h.choose) else 0
    have hf : ∀ x, rk x ≤ l → ∀ ω, f x (G' l ω) = φ x (V ω) (E ω) := by
      intro x hx ω
      have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
      simp only [f, dif_pos h]
      exact hV l x hx _ _ h.choose_spec
    have w651375 : (fun ω (x : {x // l ≤ rk x}) => M ((l : ℕ) + 1) ω x) =
        fun ω (x : {x // l ≤ rk x}) => ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
          (if rk x = l then f x (G' l ω) else 0) := by
      funext ω x
      by_cases hx : rk x = l
      · have : ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by rw [hx]; exact Nat.lt_succ_self _
        simp only [hM, if_pos this, if_pos hx, hf x hx.le ω]
      · have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by
          intro h
          exact hx (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 h) (Fin.le_def.1 x.2)))
        simp only [hM, if_neg this, if_neg hx, Units.val_one, one_mul, add_zero]
    have w043907 : v050344 (G' l) (w883580.Cone.v896483 S n (fun x : {x // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) := by
      refine v050344.mono (w883580.Cone.w320221 S (fun x => hA x)
        (w114802.w051669 (fun x => rk x < l) w575570)) ?_
      intro ω ω' h
      funext x
      have h1 := congrFun (w800715 l ω ω' h) x
      have h2 := hV l x (le_of_lt x.2) ω ω' h
      simp only at h1 h2 ⊢
      rw [h1, h2]
    have key := w873488 S (σ := {x // l ≤ rk x}) (fun x => hA x) (fun x => w041845 x) (hG l) (h₁ l)
      (F := fun ω x => E ω x) (hU l) (η₃ := 0) ⟨_, w043907, by rw [dist_self]⟩ (w310462 l) (w374189 l)
      (fun x => if rk x = l then u x else 1) (fun x g => if rk x = l then f x g else 0)
    have e1 : Z ((l : ℕ) + 1) = w883580.Cone.v896483 S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        w883580.Cone.v896483 S n (fun x : {x // l ≤ rk x} => A x) (fun ω x =>
          ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
            (if rk x = l then f x (G' l ω) else 0)) := by
      simp only [w512847]
      rw [sp, w675566 _ (Nat.le_succ _), w651375]
    have e0 : Z l = w883580.Cone.v896483 S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        w883580.Cone.v896483 S n (fun x : {x // l ≤ rk x} => A x) (fun ω x => E ω x) := by
      simp only [w512847]
      rw [sp, w675566 _ le_rfl, w001146]
    rw [e1, e0]
    refine key.trans (le_of_eq ?_)
    ring
  have key := w114802.w352593 (r + 1) (fun l => v815277 W (B l) ϱ) w237077 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l) w424931 (Z (r + 1))
  have w509380 : Z (r + 1) = w883580.Cone.v896483 S n A fun ω x =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
    simp only [w512847, hM]
    congr 1
    funext ω x
    rw [if_pos (rk x).isLt]
  have w019127 : Z 0 = w883580.Cone.v896483 S n A E := by
    simp only [w512847, hM, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, w509380, w019127] at key
  exact key

end w920300.v493898.w707759
