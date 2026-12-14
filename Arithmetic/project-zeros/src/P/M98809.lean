module

public import P.M38940
public import P.M49664

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466

def w444045 {K : Type} [Field K] (W : w058570 K) {r : ℕ} (B : Fin (r + 1) → w036615) (ϱ : ℝ≥0)
    (y : W.M.F) : W.M.F :=
  (List.finRange (r + 1)).reverse.foldl (fun x l => v815277 W (B l) ϱ x) y

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w679076.w352593 {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, w424931, a => by simp
  | m + 1, f, hf, Z, e, w424931, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := w679076.w352593 m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.coe_castSucc] using w424931 (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := w424931 (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem w041505 (S : w911996 D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, w883580.w849085 n (A x)) {ϱ : ℝ≥0}
    (w041845 : ∀ x, ∀ μ ∈ v383305 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → w036615) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, w131897 → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, w131897 → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (w851296 W (G l)) (w851296 W (G' l)) ≤ η₁ l)
    {T : w131897 → Θ} {E : w131897 → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, w704569 T (G' l))
    (w800715 : ∀ l, w704569 (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, w369767 (v908891 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (w310462 : ∀ l, ∃ y₀ : W.M.F, (B l).w662836 y₀ ∧
      dist (w883580.Cone.v896483 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (w374189 : ∀ l, ∃ z₀ : W.M.F, (B l).w932892 W z₀ ∧
      dist (w883580.Cone.v896483 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (w444045 W B ϱ (w883580.Cone.v896483 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)))
      (w883580.Cone.v896483 S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  have w237077 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (v815277 W (B l) ϱ a) (v815277 W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold v815277
    have h1 := w933315 (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).v480196 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).v480196 W)
    have h2 := w933315 a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set Z : ℕ → W.M.F := fun k => w883580.Cone.v896483 S n A fun ω x =>
    if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x with w512847
  have key := w679076.w352593 (r + 1) (fun l => v815277 W (B l) ϱ) w237077 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l)
    (fun l => w919667.w313369 S hA w041845 B G hG G' η₁ η₂ h₁ hT w800715 hU u φ hφ w310462 w374189 l)
    (Z (r + 1))
  have w509380 : Z (r + 1) = w883580.Cone.v896483 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    simp only [w512847]
    congr 1
    funext ω x
    rw [if_pos x.1.isLt]
  have w019127 : Z 0 = w883580.Cone.v896483 S n A E := by
    simp only [w512847, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, w509380, w019127] at key
  exact key

end w920300.v493898
