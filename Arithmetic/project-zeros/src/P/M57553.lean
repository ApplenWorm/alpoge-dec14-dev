module

public import P.M31701
public import P.M75602

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w633356
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem w086695 (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    v949032 T (w692556 S q c T) := by
  obtain ⟨u₀, w407711⟩ := hS
  obtain ⟨A, hA⟩ := v949032.w216074 q (fun _ _ => (1 : ℚ)) fun m x =>
    if ∀ u ∈ S, c u (x u) = m then T x else 0
  refine ⟨A, fun x => Eq.trans ?_ (hA x)⟩
  dsimp only
  rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => by
    rw [ite_eq_right fun h => hm (h u₀ w407711).symm, mul_zero]) (by simp), one_mul]
  by_cases h0 : T x = 0
  · simp [h0]
  · exact (ite_eq_left fun u hu => hc x h0 u hu u₀ w407711).symm

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem w251915 (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : w857491 n (w692556 S q c T) z =
    w692556 S q (fun v a i => c v (a i)) (w857491 n T)
      fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [w857491, w692556, Fintype.prod_ite_zero, funext_iff]
  congr 1
  exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩

variable (F : v412880 P)

theorem w994930 (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (w819932 F y).w167355 (w692556 S q c T) (fun v a => wt v a.1) ≤ (w819932 F y).w167355 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  obtain ⟨u₀, w407711⟩ := hS
  have w713276 : w692556 S q c T ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine Function.ne_iff.2 ⟨fun v => (x v, c u₀ (x u₀)), ?_⟩
    simpa [w692556] using And.intro (fun u hu => hc x hx u hu u₀ w407711) hx
  refine w315049.w784391 _ w713276 _ fun n τ hP => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l.1 * τ v l
  let c' : ∀ v, (Fin n → X v) → Fin n → M := fun v a i => c v (a i)
  have key : ∀ z, (∀ v, w161023 (z v) (τ v)) → v804236 (fun _ a => a) (w692556 S q c T) n τ z =
      w692556 S q c' (v036057 T wt n b) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
    intro z hz
    have w469651 : v036057 T wt n b (fun v i => (z v i).1) = w857491 n T (fun v i => (z v i).1) :=
      ite_eq_left fun v => (hz v).v017624 fun l => wt v l.1
    rw [w033886, ite_eq_left hz, w251915]
    simp only [w692556, w469651, c']
  have hres : v949032 (v804236 (fun _ a => a) (w692556 S q c T) n τ) (w692556 S q c' (v036057 T wt n b)) :=
    w261423 (fun v a => w161023 a (τ v)) (fun v a => (fun i => (a i).1, fun i => (a i).2))
      key fun z h => (w509279 h).1
  have w847854 : v036057 T wt n b ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hP
    intro h
    rw [key z (w509279 hz).1] at hz
    simp [w692556, h] at hz
  have hc' : ∀ x, v036057 T wt n b x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c' u (x u) = c' v (x v) := by
    intro x hx u hu v w573381
    have : w857491 n T x ≠ 0 := fun h => hx (by simp [v036057, h])
    funext i
    exact hc _ (prod_ne_zero_iff.1 this i (mem_univ _)) u hu v w573381
  have h2 := F.w542858 (v036057 T wt n b) y S ⟨u₀, w407711⟩ c' hc' q
  change F.val (w156992 (w692556 S q c' (v036057 T wt n b)) y) ≤ _ at h2
  have h3 := w315049.w918041 (w819932 F y) h0 wt w847854
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  change F.val (w156992 _ y) + ∑ v, b v ≤ _
  change F.val (w156992 _ y) + ∑ v, b v ≤ _ at h3
  linarith [F.v163401 hres y]

end w357961.v174784.w633356
