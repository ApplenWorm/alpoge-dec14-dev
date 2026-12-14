module

public import P.M17540

@[expose] public section

namespace w439130.V.w052580

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem w048498 {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : w187923 k K n m}
    (hω : w818004 k n m S ω) : w818004 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private theorem w197473 (Y : v827334 k K) (O : ValuationSubring K) :
    ∃ b, ∀ i, Y.x i / Y.x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  refine ⟨b, fun i => ?_⟩
  have hpos : 0 < O.valuation (Y.x b) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Y.x_ne b))
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb i (Finset.mem_univ i)

private theorem w736738 (Y : v827334 k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (b : Fin (Y.M + 1)) (hb : ∀ i, Y.x i / Y.x b ∈ O) :
    ∀ y ∈ Y.w667821 b, y ∈ O := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hb i
  | algebraMap a => exact hk a
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

private theorem w080110 (Y : v827334 k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) :
    ∃ b, ∃ q : PrimeSpectrum (Y.w667821 b), Y.w461946 b q ⊆ O := by
  obtain ⟨b, hb⟩ := w197473 Y O
  have hc := w736738 Y O hk b hb
  let φ : Y.w667821 b →+* O :=
    { toFun := fun s => ⟨s, hc s s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨b, ⟨(IsLocalRing.maximalIdeal O).comap φ, Ideal.IsPrime.comap φ⟩, ?_⟩
  rintro y ⟨s, hs, hsy⟩
  have hu : IsUnit (φ s) := by
    by_contra h
    exact hs (Ideal.mem_comap.2 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)))
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
  have w221939 : (s : K) * (w : K) = 1 := congrArg Subtype.val hw
  have hy : y = (s : K) * y * (w : K) := by
    rw [mul_comm (s : K) y, mul_assoc, w221939, mul_one]
  rw [hy]
  exact O.mul_mem _ _ (hc _ hsy) w.2

theorem w314141 : w089004 := by
  intro k K _ _ _ n Y ⟨w592256, m, ω, hind, hreg⟩
  refine ⟨w592256, m, ω, hind, fun i O hO => ?_⟩
  obtain ⟨b, q, hsub⟩ := w080110 Y O hO.1
  exact w048498 hsub (hreg i b q)

end w439130.V.w052580
