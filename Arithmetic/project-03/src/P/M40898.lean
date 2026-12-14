module
public import P.M62118

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w595690 {𝒞 : Cone} {p : ℕ} (hp : 0 < p)
    {v : v973332 𝒞.depth} (w573381 : 𝒞.v668546 v.1.1 * p ^ v.1.2 = 0) :
    ∃ y, 𝒞.wt y = 0 ∧ v = v545052 𝒞 (.inr y) := by
  rcases w671845 v with ⟨l | y, rfl⟩ | ⟨m, rfl⟩
  · simp [v545052, Cone.v668546] at w573381
  · exact ⟨y, by simpa [v545052, Cone.v668546] using w573381, rfl⟩
  · simp [w476218, Cone.v668546, hp.ne'] at w573381

theorem w549507 : w435673 := by
  classical
  intro w126389 w067157 𝒞 c ⟨q, hq, hc⟩ p _ k D _ x g w P hx hP
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let w827376 : v973332 𝒞.depth → Polynomial ℤ :=
    fun v => Sum.elim (fun _ => 1) (fun y => (q y).map constantCoeff) v.1.1
  let s := (Finset.univ.filter (𝒞.wt · = 0)).image fun y => v545052 𝒞 (.inr y)
  have hs : ∀ v : v973332 𝒞.depth, 𝒞.v668546 v.1.1 * p ^ v.1.2 = 0 →
      v ∈ s ∧ (w827376 v).Monic ∧ v.1.2 = 0 := by
    intro v w573381
    obtain ⟨y, hy, rfl⟩ := w595690 hp w573381
    exact ⟨Finset.mem_image_of_mem _ (by simpa using hy), (hq y hy).1.map _, rfl⟩
  choose P' hhom w795580 w378092 w107972 using fun f =>
    w126389 _ k _ (fun v => v.1.2) w827376 s hs w (P f) (hP.homogeneous f)
  have hsum : ∑ v ∈ s, (w827376 v).natDegree ≤ c := by
    simp only [s]
    rw [Finset.sum_image fun _ _ _ _ h => Sum.inr_injective (w793371 𝒞 h)]
    exact (Finset.sum_le_sum fun y _ => Polynomial.natDegree_map_le).trans hc
  have w000881 : ∀ (S : Type) [CommRing S] [Algebra k S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S),
      (∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0) →
        ∀ f, ev k _ y (P' f) = ev k _ y (P f) := by
    intro S _ _ y hy f
    rw [ev]
    refine w107972 f S _ fun v w573381 => ?_
    obtain ⟨z, hz, rfl⟩ := w595690 hp w573381
    exact w067157 𝒞 z (q z) hz (hq z hz).2 S _ hy
  have w167635 : ∀ (S : Type) [CommRing S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.w884527 y →
      ∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0 :=
    fun _ _ _ hy G hG => w146660 (hy.1 G hG)
  refine ⟨P', ⟨hhom, fun f => (w378092 f).trans (hP.w991492 f), fun j => ?_, ?_, ?_⟩,
    fun f => (w795580 f).trans (Nat.add_le_add_left hsum w)⟩
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rwa [w000881 k (x j) (w167635 k _ (hx j))]⟩
  · intro S _ _ y hy f f'
    rw [w000881 S y (w167635 S y hy), w000881 S y (w167635 S y hy)]
    exact hP.cross S y hy f f'
  · intro S _ _ y hy f t ht
    rw [w000881 S _ (by simpa only [w859663 ht] using w167635 S y hy), w000881 S y (w167635 S y hy)]
    exact hP.scale S y hy f t ht

end w439130.w611278.w451509
