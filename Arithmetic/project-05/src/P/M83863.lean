module
public import P.M48614
public import P.M36589

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V w439130.V.v801307
open w439130.V.v801307.w914032
open w080701 (w702044)

variable {p : ℕ} [Fact p.Prime]

open Classical in
private theorem w558377 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : v748001 γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ v810589 (σ ⊕ ν) φ) ℤ}
    {num : v834387 ζ φ → MvPolynomial (Option γ ⊕ v810589 (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : w807485 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (w702044 p)}
    {c : γ → WittVector p (w702044 p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {Q A : Fin m → w007973 (w702044 p) n σ} {R : Fin m → φ → w007973 (w702044 p) n ζ}
    {h : MvPolynomial σ (w702044 p)} (he : h.totalDegree ≤ e) (w640775 : w199037 p _ _ h = ∑ i, A i * Q i)
    (w819823 : ∀ i f, 𝒜.w042895 p n c f (Q i) (R i f)) (w275348 : w455595 p (w702044 p) n)
    {R' : Fin m → φ → w007973 (w702044 p) n (Option ζ)} {A' : Fin m → w007973 (w702044 p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (w702044 p) S] (x : w300491 p (Option ζ) S) (y : w300491 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (w702044 p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (w702044 p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (w702044 p) S] (x : w300491 p (Option σ) S) (y : w300491 p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (w702044 p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (w702044 p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S]
    (x : w300491 p (v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ) S)
    (h0 : (w092630 p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, w092630 p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      w092630 p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (w702044 p) _ x (w982053 p _ n (R' i) -
      w516845 p _ n (.inl (.inr (.inr 0))) * w990461 p _ n (R' i)) = 0) ∧
    ev (w702044 p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den) *
        w199037 p _ _ (rename (fun s => Sum.inl (v810589.v412643 s)) (v089293 e h)) -
      ∑ i, pull p _ n Sum.inl (w068763 p _ n c' cof (A' i)) * w982053 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w702044 p) S).injective p
  simp only [w830735] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (w702044 p) S) (c' g)
    with w234599
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (w702044 p) S) (c g) with hcc
  have hden : IsUnit (w021680 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨w047007, w141814⟩ := hN.exists_left_inv
  have w947729 : w047007 * x (.inl (.inl none)) = 1 := w141814
  set t : σ ⊕ ν → WittVector p S := fun l => w047007 * x (.inl (.inl (some l))) with w467053
  have w626819 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * w947729
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -w021680 cc t (𝒜.W.coeff 0) with w407176
  have hΘ : w930919 cc t Θ 𝒜.W = 0 := by
    rw [w930919, 𝒜.monic.eq_X_add_C hW]
    simp [w407176]
  obtain ⟨hunit, w759487, w317217⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ w626819 ht hΘ
  obtain ⟨-, -, hD, hB, w247376, -, -⟩ := hunit.1 hden
  obtain ⟨hz, w400209⟩ := (w317217 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz w400209 w759487 w247376
  obtain ⟨w367326, w219030⟩ := hD.exists_left_inv
  have hQ : ∀ i f, ev (w702044 p) _ (fun l => t (.inl l)) (Q i) =
      w243271 p n S (w367326 * w930919 cc t Θ (𝒜.β f)) *
        ev (w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
    w819823 i f S t Θ _ _ (v467074 hD) hΘ
      (fun j => w423036 w219030 _) (w423036 w219030 _)
  have w395399 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (v810589.v796865 f b)) * (w367326 * w930919 cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination w367326 * hz f b j - x (.inr (some (f, b, j))) * w219030
  have w666257 : ∀ i f b, ev (w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) =
      w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
        ev (w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(w275348 _ (w698729 b f)).2.2.1 S x]
    exact hR' i f S (x ∘ w618177 b f) _ (v467074 (w247376 f b)) (fun j => w395399 f b j)
  have hd : w243271 p n S w367326 * w243271 p n S (w021680 cc t 𝒜.D) = 1 := by
    rw [← map_mul, w219030, map_one]
  have w459039 : ∀ i f b, ev (w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) *
      w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
        w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
          w243271 p n S (w021680 cc t 𝒜.D) * ev (w702044 p) _ (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
    rw [w666257, hQ i f, map_mul]
    linear_combination -(w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
      w243271 p n S (w930919 cc t Θ (𝒜.β f)) *
      ev (w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (w702044 p) _ x (pull p _ n (w618177 b f) (R' i f))) *
        ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
      w243271 p n S (w604323 (n * k) (x ∘ Sum.inl) (w021680 cc t 𝒜.D)
          (fun f => w930919 cc t Θ (𝒜.β f)) j b) *
        ev (w702044 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
    simp only [w604323, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, w243271 p n S (w930919 cc t Θ (𝒜.β f'))) * w459039 i f b
  have w728137 : ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (w243271 p n S)).ne_zero
  have w152260 := congrArg (w243271 p n S) w400209
  have w303391 := congrArg (w243271 p n S) w759487
  simp only [map_mul, map_add, map_pow, map_prod] at w152260 w303391
  have w497699 : ∀ i (j : Fin 4) b, ev (w702044 p) _ x (w600798 p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) := fun i j b => by
    simp only [w600798, map_sum, map_mul, w117167 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, w982053, w990461, map_mul, map_add, map_mul, w497699, w497699,
      w117167 hn, w117167 hn, w117167 hn]
    refine (mul_left_inj' w728137).1 ?_
    rw [zero_mul]
    linear_combination w243271 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      w243271 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      w243271 p n S (x (.inl (.inr (.inr 0)))) * w243271 p n S (x (.inr none)) * hL i 2 true +
      ev (w702044 p) _ (fun l => t (.inl l)) (Q i) * w152260
  ·
    have w711256 : ev (w702044 p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den)) =
        w243271 p n S (w021680 cS (x ∘ Sum.inl) den) := by
      rw [w445050, map_pow, w083366 hn Sum.inl, w830735]
      rfl
    have w514821 := w666800 (K := w702044 p) hn (fun l => t (.inl l)) h
    have w274873 : ev (w702044 p) (fun _ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ => n) x
        (w199037 p _ _ (rename (fun s => Sum.inl (v810589.v412643 s)) (v089293 e h))) =
        w243271 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (w702044 p) _ (fun l => t (.inl l)) (A i) *
          ev (w702044 p) _ (fun l => t (.inl l)) (Q i) := by
      rw [w666800 hn, aeval_rename,
        w631035 he _ (fun l => w243271 p n S (t (.inl l))) (fun l => by
        change w243271 p n S (x (.inl (.inl (some (.inl l))))) =
          w243271 p n S (x (.inl (.inl none))) * w243271 p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← w514821, w640775, map_sum]
      simp only [map_mul]
      rfl
    have hAv : ∀ i, ev (w702044 p) _ x (pull p _ n Sum.inl (w068763 p _ n c' cof (A' i))) =
        w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) *
          (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (w702044 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(w275348 _ Sum.inl_injective).2.2.1, w068763, map_mul, map_pow,
        w083366 hn (fun a => a), (w275348 _ w397572).2.2.1,
        w830735,
        hA' i S ((x ∘ Sum.inl) ∘ v810589.v412643) (fun l => t (.inl l)) (v467074 hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, w711256, w274873, map_sum]
    simp only [map_mul, hAv, w982053, w117167 hn, w497699]
    refine (mul_left_inj' w728137).1 ?_
    rw [zero_mul]
    have hs : (∑ i, w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) *
          (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (w702044 p) _ (fun l => t (.inl l)) (A i)) * (w243271 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (w702044 p) _ x (pull p _ n (w618177 true f) (R' i f)))) *
          ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
        w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
          w243271 p n S (x (.inl (.inr (.inr 1)))) * w243271 p n S (w604323 (n * k) (x ∘ Sum.inl)
            (w021680 cc t 𝒜.D) (fun f => w930919 cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (w702044 p) _ (fun l => t (.inl l)) (A i) *
            ev (w702044 p) _ (fun l => t (.inl l)) (Q i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) *
        w243271 p n S (x (.inl (.inl none))) ^ (n * k) * ev (w702044 p) _ (fun l => t (.inl l)) (A i) *
        w243271 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (w702044 p) _ (fun l => t (.inl l)) (A i) *
      ev (w702044 p) _ (fun l => t (.inl l)) (Q i)) * w303391 - hs

private theorem w916976 {G G' : ℕ → ℕ} (hG : Lift G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have w759487 : id ≤ G := fun b => calc
    b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    _ ≤ (b + 2) ^ (b + 2) := (Nat.pow_le_pow_left (by omega) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G b := hG.1.2 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le w759487 98 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
theorem w931891 : w344063 := by
  intro w564485 G G' hG bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ w473490 _
    p _ c' c hc m Q A R h h0 he w640775 w180920 τ s s' hs hτ k'' hk''
  have w627057 := (bound (Option γ) (v810589 (σ ⊕ ν) φ) cof g w473490).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (w916976 hG (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, w275348, w798851⟩ := w564485 p (w702044 p) n
  choose R' hR' using fun i f => w798851 k (R i f) hn ((w180920 i).2 f).1
  choose A' hA' using fun i => w798851 k (A i) hn (w180920 i).1
  have key := w558377 hn hW hP hc he w640775 (fun i f => ((w180920 i).2 f).2) w275348
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have w595136 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have w046004 : ∀ i f b, pull p _ n (w618177 (ι := σ ⊕ ν) b f) (R' i f) ∈
      w271546 p (fun _ => n) (w702044 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (w275348 _ (w698729 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact w360855.w123060 (hR' i f).1)
  have w703883 : ∀ i j b, w600798 p (w702044 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      w271546 p (fun _ => n) (w702044 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => w294710 (w375483 hn _) (w046004 i f b)
  have w146279 : ∀ i f, pull p _ n (w618177 (ι := σ ⊕ ν) true f) (R' i f) ∈
      w271546 p (fun _ => n) (w702044 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (w275348 _ (w698729 true f)).1 τ _ _ (w744031 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => w982053 p _ n (R' i), fun i => w990461 p _ n (R' i),
    fun i => w068763 p _ n c' cof (A' i), v089293 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    w970078 he h0, v786488 he,
    w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine w282860 (w294710 (w190057 hn τ _) (Submodule.sum_mem _ fun f _ =>
      w294710 (w282860 (w190057 hn τ _) (hτ f).2.1) (w146279 i f))) (le_of_eq ?_)
    ring
  · exact w282860 (w294710 (w375483 hn _) (w703883 i 2 true)) (by linarith)
  · exact add_mem (w282860 (w703883 i 3 false) (by linarith))
      (w282860 (w294710 (w375483 hn _) (w703883 i 2 true)) (by linarith))
  · refine w282860 (w294710 (w905161 hn _)
      ((w275348 _ w397572).1 1 _ _ (by
        rw [Pi.one_comp]; exact w360855.w123060 (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast w627057 (WittVector p (w702044 p)) c'
    linarith
  · exact w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end w439130.V.w618655.v477383
