module

public import P.M31701
public import P.M75602

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w633356
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem w086695 (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    v949032 T (w692556 S q c T) := by
  obtain ⟨u₀, w407711⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ w407711).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ w407711).symm
  have h' : v949032 T (w795022 q G) := h ▸ v949032.w216074 q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem w251915 (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : w857491 n (w692556 S q c T) z =
    w692556 S q (fun v a i => c v (a i)) (w857491 n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [w692556, w857491, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem w895166 (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : w857491 n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v w573381 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v w573381

variable (F : v412880 P)

theorem w994930 (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (w819932 F y).w167355 (w692556 S q c T) (fun v a => wt v a.1) ≤ (w819932 F y).w167355 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine w315049.w784391 _ ((w086695 hS hc q).v915263 h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : v949032 (v804236 (fun _ a => a) (w692556 S q c T) n τ)
      (w692556 S q (fun v a i => c v (a i)) (v036057 T wt n b)) := by
    refine w261423 (fun v a => w161023 a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (w509279 hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).v017624 fun a => wt v a.1
    rw [w033886, ite_eq_left hz, w251915]
    simp only [w692556, v036057, hz', implies_true, ite_true]
  have w469651 : v036057 T wt n b ≠ 0 := fun h1 => hres.v915263 hτ (by
    funext z
    simp only [h1, w692556, Pi.zero_apply, ite_self])
  have h1 := (w819932 F y).w918041 h0 wt w469651
  have h2 := (F.v163401 hres y).trans (F.w542858 (v036057 T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => w895166 hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : w287727 (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [w250731] at h1 ⊢
  linarith

end w357961.v174784.w633356
