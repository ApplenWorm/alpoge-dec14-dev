module

public import P.M18644
public import P.M18810
public import P.M05742
public import P.M03176
public import P.M30314
public import P.M74183
public import P.M47207
public import P.M14974

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w146217

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

omit [W.IsDense] in
theorem w161985 {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [w903466.v720974]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [w903466.v720974]

omit [Fact p.Prime] [W.IsDense] in
theorem w469244 {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (hf : w883580.w849085 n f) (t : ℝ≥0) :
    w883580.w849085 n (t • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hf
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [Fact p.Prime] [W.IsDense] in
theorem w193134 {n r : ℕ} {ω c : ℕ → ℝ → ℝ≥0} (hω : w883580.w849085 n ω) (hc : w883580.w849085 n c) :
    w192414 n (w820791 r ω c) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hω
  obtain ⟨hm', ⟨B', hB'⟩, w464507, hz'⟩ := hc
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m w272399 => ?_⟩
  · simp only [w820791, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hB' m μ)
  · simp only [w820791, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)) (w464507 m μ)
  · funext μ
    simp [w820791, hz m w272399, hz' m w272399]

open Classical in
theorem w276487 (S : w911996 D) (hW : w883580.w356041) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, w883580.w849085 n (b β)) (hc : ∀ β, w883580.w849085 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ v383305 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K w682902 : 𝔅 → w228079 r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (w138854 : ∀ β i j μ, w682902 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w687699 r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (w563615 : ν (OnePoint.some 1) = 1) (w678936 : ν (OnePoint.some 2) = 2)
    (w228033 : ν (OnePoint.some 3) = 3) (s : ℤ) :
    w225675 (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => w381257 Finset.univ fun β => w085783 S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, w225675 (w085783 S n ((3 * a) • w682902 β) (fun ω => Z ω β) s) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) := {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} with hN
  have hcan : ∀ v : OnePoint (ZMod p), ∃ k : v617641, k.v500975 p = v := by
    intro v
    cases v with
    | infty => exact ⟨none, rfl⟩
    | coe x => exact ⟨some (x.val : ℤ), by simp [v617641.v500975]⟩
  choose w742465 w122429 using hcan
  let ℓ : OnePoint (ZMod p) → v617641 := fun v => if v ∈ N then some (ν v) else w742465 v
  have hℓ : ∀ v, (ℓ v).v500975 p = v := by
    intro v
    by_cases w573381 : v ∈ N
    · simp only [ℓ, if_pos w573381]
      rw [hN] at w573381
      simp only [Finset.mem_insert, Finset.mem_singleton] at w573381
      rcases w573381 with rfl | rfl | rfl
      · simp [v617641.v500975, w563615]
      · simp [v617641.v500975, w678936]
      · simp [v617641.v500975, w228033]
    · simp only [ℓ, if_neg w573381]
      exact w122429 v
  have w108399 : ∀ β, w369767 (fun ω => Z ω β) := ((w834876 (E := fun β ω => Z ω β)).mp w512847).1
  have w589710 : ∀ β, a • K β = w820791 r (a • b β) (a • c β) := by
    intro β
    funext i j μ
    simp only [Pi.smul_apply, w820791, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hK]
    ring
  have w216465 : ∀ β, w192414 n (a • K β) := fun β => by
    rw [w589710 β]
    exact w193134 (w469244 (hb β) a) (w469244 (hc β) a)
  let w501155 : List 𝔅 → OnePoint (ZMod p) → W.M.F := fun l v =>
    (l.map fun β => w085783 S n (a • K β) (fun ω => Z ω β) (ν v)).foldr (· ⊞₂ ·) 0
  have hfix : ∀ (l : List 𝔅) {Y : Type} (Z' : w131897 → Y), (∀ β ∈ l, w704569 (fun ω => Z ω β) Z') →
      ∀ v, v050344 Z' (w501155 l v) := by
    intro l
    induction l with
    | nil => intro Y Z' _ v; exact w161985 Z'
    | cons β l ih =>
      intro Y Z' hf v
      show v050344 Z' (w085783 S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ w501155 l v)
      exact w849039.w005887 ((w119199 S (w216465 β) (w108399 β) (some (ν v))).mono (hf β (by simp)))
        (ih Z' (fun β' hβ' => hf β' (by simp [hβ'])) v)
  have key : ∀ l : List 𝔅, l.Nodup → w225675 (v812354 p N (w501155 l) (OnePoint.some (s : ZMod p))) ^ 2 ≤
      (l.map fun β => w225675 (w085783 S n ((3 * a) • w682902 β) (fun ω => Z ω β) s) ^ 2).sum := by
    intro l hl
    induction l with
    | nil =>
      show w225675 (v812354 p N (fun _ => (0 : W.M.F)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ 0
      rw [w714229.w971349]
      simp
    | cons β l ih =>
      rw [List.nodup_cons] at hl
      have w061750 : ∀ t : {x // x ∈ l}, t.1 ≠ β := fun t ht => hl.1 (ht ▸ t.2)
      have hind := w369767.w589678 (E := fun β ω => Z ω β) w512847 w061750
      have hy : ∀ v ∈ N, v050344 (fun ω (t : {x // x ∈ l}) => Z ω t.1) (w501155 l v) :=
        fun v _ => hfix l _ (fun β' hβ' ω ω' h => congrFun h ⟨β', hβ'⟩) v
      have w963259 : v812354 p N (w501155 (β :: l)) (OnePoint.some (s : ZMod p)) =
          v812354 p N (fun v => w497057 S n (w820791 r (a • b β) (a • c β)) (fun ω => Z ω β) (ℓ v) ⊞₂ w501155 l v)
            (OnePoint.some (s : ZMod p)) := by
        apply w714229.w996528
        intro v w573381
        simp only [ℓ, if_pos w573381]
        show w085783 S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ w501155 l v =
          w085783 S n (w820791 r (a • b β) (a • c β)) (fun ω => Z ω β) (ν v) ⊞₂ w501155 l v
        rw [w589710 β]
      have h3 := w397498 S hW hn (w108399 β) hind N (fun _ => a • b β) (fun _ => a • c β)
        (fun _ => w469244 (hb β) a) (fun _ => w469244 (hc β) a) ℓ hℓ hy
        (OnePoint.some (s : ZMod p))
      have h4 := w415807.w582695 S hp (w108399 β) ha (hb β) (hc β) (hb01 β) (hbs β) (w682902 β)
        (w138854 β) s
      rw [← hN] at h4
      rw [w963259]
      simp only [List.map_cons, List.sum_cons]
      linarith [ih hl.2]
  have w137697 := key Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList] at w137697
  exact w137697

end w920300.v493898.w146217
