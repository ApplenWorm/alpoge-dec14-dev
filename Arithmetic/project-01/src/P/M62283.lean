import P.M96865
import P.M42386
import P.M44835

noncomputable section
namespace w439130.v262029.v819083.w891367
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w906888
open Fintype (card)

private theorem w449257 {κ : Type} (T : Finset κ) {N : ℕ} (hT : T.card ≤ N) :
    ∃ p : Fin N → Option κ, ∀ {M : Type} [AddCommMonoid M] (h : κ → M), ∑ j, (p j).elim 0 h = ∑ α ∈ T, h α := by
  classical
  obtain ⟨emb⟩ : Nonempty (T ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hT)
  let p : Fin N → Option κ := fun j => if h : ∃ a, emb a = j then some (Classical.choose h).1 else none
  have hp : ∀ a : T, p (emb a) = some a.1 := by
    intro a
    have h : ∃ a', emb a' = emb a := ⟨a, rfl⟩
    simp only [p, h, dite_true]
    rw [emb.injective (Classical.choose_spec h)]
  refine ⟨p, fun h => ?_⟩
  rw [← Finset.sum_coe_sort T]
  have h1 : ∑ a : T, h a.1 = ∑ j ∈ Finset.univ.map emb, (p j).elim 0 h := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => by rw [hp]; rfl
  rw [h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  have : ¬ ∃ a, emb a = j := fun ⟨a, ha⟩ => hj (Finset.mem_map.2 ⟨a, Finset.mem_univ _, ha⟩)
  simp only [p, this, dite_false]
  rfl

private theorem w254415 {F W ι : Type} [Field F] [Fintype ι] [FunLike W F ℝ]
    [MonoidWithZeroHomClass W F ℝ] [NonnegHomClass W F ℝ] (w : W) (m : ι → F) (i₀ : ι)
    (hle : ∀ i, w (m i) ≤ w (m i₀)) (α : ι →₀ ℕ) : w (∏ i, (m i / m i₀) ^ α i) ≤ 1 := by
  rw [map_prod]
  refine Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow, map_div₀]
  exact pow_le_one₀ (div_nonneg (apply_nonneg w _) (apply_nonneg w _))
    (div_le_one_of_le₀ (hle i) (apply_nonneg w _))

private theorem w791564 {E : Type} [CommRing E] {n : ℕ} (a : Fin n → E) (x d : E)
    (h : x ^ n + ∑ k : Fin n, a k * x ^ (k : ℕ) = 0) :
    (d * x) ^ n + ∑ k : Fin n, d ^ (n - k : ℕ) * a k * (d * x) ^ (k : ℕ) = 0 := by
  have key : ∀ k : Fin n, d ^ (n - k : ℕ) * a k * (d * x) ^ (k : ℕ) = d ^ n * (a k * x ^ (k : ℕ)) := by
    intro k
    have hd : d ^ n = d ^ (n - k : ℕ) * d ^ (k : ℕ) := by rw [← pow_add, Nat.sub_add_cancel k.2.le]
    rw [hd]
    ring
  rw [mul_pow, Finset.sum_congr rfl fun k _ => key k, ← Finset.mul_sum, ← mul_add, h, mul_zero]

private theorem w198675 {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (q : MvPolynomial ι E) (r : ι → F) :
    aeval (algebraMap F E ∘ r) q = ∑ α ∈ q.support, q.coeff α * algebraMap F E (∏ i, r i ^ α i) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [map_prod, map_pow]

private theorem w266836 {E : Type} [Field E] {B : ℝ} {d : E} (w084702 : IsIntegral ℤ d)
    (hd : ∀ τ : E →+* ℂ, ‖τ d‖ ≤ Real.exp B) {x : E}
    (hx : IsIntegral ℤ (d * x) ∧ ∀ τ : E →+* ℂ, ‖τ (d * x)‖ ≤ 2 * Real.exp B) (m : ℕ) :
    IsIntegral ℤ (d ^ (m + 1) * x) ∧ ∀ τ : E →+* ℂ, ‖τ (d ^ (m + 1) * x)‖ ≤ 2 * Real.exp ((m + 1 : ℕ) * B) := by
  have he : d ^ (m + 1) * x = d ^ m * (d * x) := by ring
  rw [he]
  refine ⟨(w084702.pow m).mul hx.1, fun τ => ?_⟩
  rw [map_mul, map_pow, norm_mul, norm_pow, Real.exp_nat_mul, pow_succ]
  calc ‖τ d‖ ^ m * ‖τ (d * x)‖ ≤ Real.exp B ^ m * (2 * Real.exp B) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hd τ) m) (hx.2 τ) (norm_nonneg _) (by positivity)
    _ = 2 * (Real.exp B ^ m * Real.exp B) := by ring

theorem w962234 : w204455 := by
  intro F γ σ E _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B y z q t₀ w741417 D hW hN hz hq hD hy t ϑ hreg b I u hI hu l
  set w864189 := algebraMap F E
  set m := 𝒮.v015178 c t ϑ with hm
  set d : E := w864189 (D : F)
  have w701335 : 𝒮.v703907 (algebraMap E E ∘ (w864189 ∘ c)) (w864189 ∘ t) (w864189 ϑ) :=
    w382503.w036655 𝒮 w864189 hreg
  have hIE : 𝒮.v015178 (algebraMap E E ∘ (w864189 ∘ c)) (w864189 ∘ t) (w864189 ϑ) I ≠ 0 := by
    change 𝒮.v015178 (w864189 ∘ c) (w864189 ∘ t) (w864189 ϑ) I ≠ 0
    rw [w382503.w245046]
    exact (map_ne_zero w864189).2 hI
  have heq := (hW.2.2.2 E (w864189 ∘ t) (w864189 ϑ) w701335 b).2 I u hIE hu l
  have w502249 : (fun I' => 𝒮.v015178 (algebraMap E E ∘ (w864189 ∘ c)) (w864189 ∘ t) (w864189 ϑ) I' /
      𝒮.v015178 (algebraMap E E ∘ (w864189 ∘ c)) (w864189 ∘ t) (w864189 ϑ) I) = w864189 ∘ fun I' => m I' / m I := by
    funext I'
    change 𝒮.v015178 (w864189 ∘ c) (w864189 ∘ t) (w864189 ϑ) I' / 𝒮.v015178 (w864189 ∘ c) (w864189 ∘ t) (w864189 ϑ) I = _
    simp only [w382503.w245046, Function.comp_apply, map_div₀, hm]
  set v := 𝒮.w481404 (w864189 ∘ c) (w864189 ∘ t) (w864189 ϑ) (Sum.elim (z b) u) l
  have heq' : v ^ n + ∑ k : Fin n, aeval (w864189 ∘ fun I' => m I' / m I) (q b I l k) * v ^ (k : ℕ) = 0 := by
    rw [← w502249]
    exact heq
  have hs := w791564 _ v d heq'
  have hcard : ∀ k, (q b I l k).support.card ≤ N := fun k => by
    refine (w297885.w797177 _ (hW.1 b I l k)).trans (le_trans ?_ hN)
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
    exact Nat.pow_le_pow_right n.succ_pos (Nat.le_succ _)
  choose p w488179 using fun k => w449257 (q b I l k).support (hcard k)
  have w084702 : IsIntegral ℤ d := (RingOfIntegers.isIntegral_coe D).algebraMap
  have w600512 : ∀ τ : E →+* ℂ, ‖τ d‖ ≤ Real.exp B := fun τ => hD (τ.comp w864189)
  refine ⟨fun k j => (p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α,
    fun k j => (p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i, fun k j => ?_, fun k j w hw => ?_,
    fun k j w hw => ?_, ?_⟩
  · show IsIntegral ℤ ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α) ∧
      ∀ τ : E →+* ℂ, ‖τ ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α)‖ ≤
        2 * Real.exp ((n - k : ℕ) * B)
    have w579418 : IsIntegral ℤ (0 : E) ∧ ∀ τ : E →+* ℂ, ‖τ 0‖ ≤ 2 * Real.exp ((n - k : ℕ) * B) :=
      ⟨isIntegral_zero, fun τ => by rw [map_zero, norm_zero]; positivity⟩
    rcases p k j with _ | α
    · exact w579418
    · rcases Set.mem_insert_iff.1 (hq b I l k α) with h0 | hmem
      · simpa only [Option.elim, h0, mul_zero] using w579418
      · obtain ⟨m', hm'⟩ : ∃ m', n - (k : ℕ) = m' + 1 := ⟨n - k - 1, by omega⟩
        simp only [Option.elim]
        rw [hm']
        exact w266836 w084702 w600512 (hy _ hmem) m'
  · show w ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) ≤ 1
    rcases p k j with _ | α
    · simp
    · exact w254415 w m I hw α
  · show w ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) ≤ 1
    rcases p k j with _ | α
    · simp
    · exact w254415 w m I hw α
  · refine Eq.trans ?_ hs
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have w220495 : ∀ j, ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α) *
        w864189 ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) =
        (p k j).elim 0 fun α => d ^ (n - k : ℕ) * ((q b I l k).coeff α * w864189 (∏ i, (m i / m I) ^ α i)) :=
      fun j => by rcases p k j with _ | α <;> simp [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => w220495 j, w488179, w198675, Finset.mul_sum]

end w439130.v262029.v819083.w891367
