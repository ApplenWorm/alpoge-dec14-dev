import P.M04338
import P.M28046

section

noncomputable section
namespace w403962.w820376.w057328
open w357961 w357961.w560388.w846893 MvPolynomial w413887 w439130.V.w618655
open w080701 (w702044)

variable {p : ℕ} [Fact p.Prime]

private lemma w320287 {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    w487073.v801307.specialize c (X i ^ e * f) = Sum.elim
        (fun j => C (c j)) X i ^ e * w487073.v801307.specialize c f := by
  simp [w487073.v801307.specialize]

private lemma w052997 {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (w487073.v801307.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', w487073.v801307.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, w320287, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma w171144 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (w487073.v801307.specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, w487073.v801307.specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (w052997 c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma w921287 {a : ℕ} {G G' : ℕ → ℕ} (hG : v155653 a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have w350180 : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = w522146 a b := rfl
    _ ≤ G b := hG.1.2 b
  have w759487 : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := w350180 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := w350180 g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le w759487 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem w558377 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : w413887 γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕
        w487073.v801307.w033810 (σ ⊕ ν) φ) ℤ}
    {num : w487073.v801307.w658867 ζ φ → MvPolynomial (Option γ ⊕ w487073.v801307.w033810 (σ ⊕ ν)
        φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : w487073.v801307.w807485 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (w702044 p)}
    {c : γ → WittVector p (w702044 p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → v129527 (w702044 p) fun _ : σ => n} {R : Fin m → φ → v129527 (w702044 p) fun _ : ζ => n}
    {h : MvPolynomial σ (w702044 p)} (he : h.totalDegree ≤ e)
    (w107972 : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] (x : w300491 p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → w300491 p ζ S),
      let c' := fun g => WittVector.map (algebraMap (w702044 p) S) (c g)
      (w002467 c' x 𝒜.D).coeff 0 ≠ 0 → w678977 c' x Θ 𝒜.W = 0 →
      (∀ f i, w002467 c' x 𝒜.D * Z f i = w678977 c' x Θ (𝒜.z f i)) →
      (∀ f, w002467 c' x 𝒜.D * β f = w678977 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = w011551 (β f) (R i f) (Z f)) ∧
        ev (w702044 p) _ (fun l => x (.inl l)) (w199037 p (fun _ : σ => n) _ h) =
          ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) * q i)
    (w275348 : w759676.w465536 p (w702044 p) n)
    {R' : Fin m → φ → w759676.w330045 (w702044 p) n (Option ζ)} {A' : Fin m →
        w759676.w330045 (w702044 p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (w702044 p) S] (x : w300491 p (Option ζ) S) (y : w300491 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (w702044 p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (w702044 p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (w702044 p) S] (x : w300491 p (Option σ) S) (y : w300491 p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (w702044 p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (w702044 p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S]
    (x : w300491 p (w487073.v801307.w033810 (σ ⊕ ν) φ ⊕ w487073.v801307.w658867 ζ φ) S)
    (h0 : (w759676.w092630 p _ (x ∘ Sum.inl) (w487073.v801307.specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, w759676.w092630 p _ (x ∘ Sum.inl) (w487073.v801307.specialize c' den) * x (.inr
        l) =
      w759676.w092630 p _ (x ∘ Sum.inl) (w487073.v801307.specialize c' (num l))) :
    (∀ i, ev (w702044 p) _ x (w487073.v801307.w982053 p _ n (R' i) -
      w487073.v801307.w516845 p _ n (.inl (.inr (.inr 0))) * w487073.v801307.w990461 p _ n (R'
          i)) = 0) ∧
    ev (w702044 p) _ x (w759676.w128597 p _ n (β := w487073.v801307.w658867 ζ φ)
        (w487073.v801307.specialize c' den) *
        w199037 p _ _ (rename
                (fun s => Sum.inl (w487073.v801307.w033810.v412643 s))
                    (w487073.v801307.v089293 e h)) -
      ∑ i, w759676.v576004 p _ n Sum.inl (w487073.v801307.w068763 p _ n c' cof (A' i)) *
          w487073.v801307.w982053 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w702044 p) S).injective p
  simp only [w487073.v801307.w830735] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (w702044 p) S) (c' g)
    with w234599
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (w702044 p) S) (c g) with hcc
  have hden : IsUnit (w002467 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨w047007, w141814⟩ := hN.exists_left_inv
  have w947729 : w047007 * x (.inl (.inl none)) = 1 := w141814
  set t : σ ⊕ ν → WittVector p S := fun l => w047007 * x (.inl (.inl (some l))) with w467053
  have w626819 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * w947729
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -w002467 cc t (𝒜.W.coeff 0) with w407176
  have hΘ : w678977 cc t Θ 𝒜.W = 0 := by
    rw [w678977, 𝒜.monic.eq_X_add_C hW]
    simp [w407176]
  obtain ⟨hunit, w759487, w317217⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ w626819 ht hΘ
  obtain ⟨-, -, hD, hB, w247376, -, -⟩ := hunit.1 hden
  obtain ⟨hz, w400209⟩ := (w317217 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz w400209 w759487 w247376
  obtain ⟨w367326, w219030⟩ := hD.exists_left_inv
  obtain ⟨q, hq, w655135⟩ := w107972 S t Θ (fun f => w367326 * w678977 cc t Θ (𝒜.β f))
    (fun f j => w367326 * w678977 cc t Θ (𝒜.z f j))
        (w487073.v801307.v467074 hD) hΘ
    (fun f j => w487073.v801307.w423036 w219030 _)
        (fun f => w487073.v801307.w423036 w219030 _)
  have hQ : ∀ i f, q i = w487073.v801307.w243271 p n S (w367326 * w678977 cc t Θ (𝒜.β f)) *
      ev (w702044 p) _ (fun j => w367326 * w678977 cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, w011551, w487073.v801307.w519453]
  have w395399 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (w487073.v801307.w033810.v796865 f b)) * (w367326 * w678977 cc t Θ (𝒜.z f
          j)) := fun f b j => by
    linear_combination w367326 * hz f b j - x (.inr (some (f, b, j))) * w219030
  have w666257 : ∀ i f b, ev (w702044 p) _ x (w759676.v576004 p _ n (w487073.v801307.w618177 b f) (R' i
      f)) =
      w487073.v801307.w243271 p n S (x (.inl (w487073.v801307.w033810.v796865 f b))) ^ (n * k) *
        ev (w702044 p) _ (fun j => w367326 * w678977 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(w275348 _ (w487073.v801307.w698729 b f)).2.2.1 S x]
    exact hR' i f S (x ∘ w487073.v801307.w618177 b f) _ (w487073.v801307.v467074 (w247376 f
        b)) (fun j => w395399 f b j)
  have hd : w487073.v801307.w243271 p n S w367326 * w487073.v801307.w243271 p n S (w002467 cc t 𝒜.D)
      = 1 := by
    rw [← map_mul, w219030, map_one]
  have w459039 : ∀ i f b, ev (w702044 p) _ x (w759676.v576004 p _ n (w487073.v801307.w618177 b f) (R' i
      f)) *
      w487073.v801307.w243271 p n S (w678977 cc t Θ (𝒜.β f)) =
        w487073.v801307.w243271 p n S (x (.inl (w487073.v801307.w033810.v796865 f b))) ^ (n * k) *
          w487073.v801307.w243271 p n S (w002467 cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [w666257, hQ i f, map_mul]
    linear_combination -(w487073.v801307.w243271 p n S (x (.inl (w487073.v801307.w033810.v796865 f
        b))) ^ (n * k) *
      w487073.v801307.w243271 p n S (w678977 cc t Θ (𝒜.β f)) *
      ev (w702044 p) _ (fun j => w367326 * w678977 cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, w487073.v801307.w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (w702044 p) _ x (w759676.v576004 p _ n (w487073.v801307.w618177 b f) (R' i f))) *
        ∏ f, w487073.v801307.w243271 p n S (w678977 cc t Θ (𝒜.β f)) =
      w487073.v801307.w243271 p n S (w487073.v801307.w604323 (n * k) (x ∘ Sum.inl) (w002467
          cc t 𝒜.D)
          (fun f => w678977 cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [w487073.v801307.w604323, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (w487073.v801307.w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, w487073.v801307.w243271 p n S (w678977 cc t Θ (𝒜.β f')))
          * w459039 i f b
  have w728137 : ∏ f, w487073.v801307.w243271 p n S (w678977 cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (w487073.v801307.w243271 p n S)).ne_zero
  have w152260 := congrArg (w487073.v801307.w243271 p n S) w400209
  have w303391 := congrArg (w487073.v801307.w243271 p n S) w759487
  simp only [map_mul, map_add, map_pow, map_prod] at w152260 w303391
  have w497699 : ∀ i (j : Fin 4) b, ev (w702044 p) _ x (w487073.v801307.w600798 p _ n (ι := σ ⊕ ν) j b (R'
      i)) =
      ∑ f, w487073.v801307.w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (w702044 p) _ x (w759676.v576004 p _ n (w487073.v801307.w618177 b f) (R' i f)) :=
            fun i j b => by
    simp only [w487073.v801307.w600798, map_sum, map_mul, w487073.v801307.w117167 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, w487073.v801307.w982053, w487073.v801307.w990461, map_mul, map_add,
      map_mul, w497699, w497699,
      w487073.v801307.w117167 hn, w487073.v801307.w117167 hn, w487073.v801307.w117167 hn]
    refine (mul_left_inj' w728137).1 ?_
    rw [zero_mul]
    linear_combination w487073.v801307.w243271 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      w487073.v801307.w243271 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      w487073.v801307.w243271 p n S (x (.inl (.inr (.inr 0)))) * w487073.v801307.w243271 p n S (x (.inr
          none)) * hL i 2 true +
      q i * w152260
  ·
    have w711256 : ev (w702044 p) _ x (w759676.w128597 p _ n (β := w487073.v801307.w658867 ζ
        φ) (w487073.v801307.specialize c' den)) =
        w487073.v801307.w243271 p n S (w002467 cS (x ∘ Sum.inl) den) := by
      rw [w759676.w128597, map_pow, w487073.v801307.w083366 hn Sum.inl,
          w487073.v801307.w830735]
      rfl
    have w514821 := w487073.v801307.w666800 (K := w702044 p) hn (fun l => t (.inl l)) h
    have w274873 : ev (w702044 p)
        (fun _ : w487073.v801307.w033810 (σ ⊕ ν) φ ⊕ w487073.v801307.w658867 ζ φ => n) x
        (w199037 p _ _ (rename
            (fun s => Sum.inl (w487073.v801307.w033810.v412643 s))
                (w487073.v801307.v089293 e h))) =
        w487073.v801307.w243271 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (w702044 p) _
            (fun l => t (.inl l)) (A i) *
          q i := by
      rw [w487073.v801307.w666800 hn, aeval_rename,
        w487073.v801307.w631035 he _
            (fun l => w487073.v801307.w243271 p n S (t (.inl l))) (fun l => by
        change w487073.v801307.w243271 p n S (x (.inl (.inl (some (.inl l))))) =
          w487073.v801307.w243271 p n S (x (.inl (.inl none))) * w487073.v801307.w243271 p n S (t (.inl
              l))
        rw [ht', map_mul])]
      rw [← w514821, w655135]
      rfl
    have hAv : ∀ i, ev (w702044 p) _ x (w759676.v576004 p _ n Sum.inl (w487073.v801307.w068763
        p _ n c' cof (A' i))) =
        w487073.v801307.w243271 p n S (w002467 cS (x ∘ Sum.inl) cof) *
          (w487073.v801307.w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (w702044 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(w275348 _ Sum.inl_injective).2.2.1, w487073.v801307.w068763, map_mul, map_pow,
        w487073.v801307.w083366 hn
            (fun a => a), (w275348 _ w487073.v801307.w397572).2.2.1,
        w487073.v801307.w830735,
        hA' i S ((x ∘ Sum.inl) ∘ w487073.v801307.w033810.v412643)
            (fun l => t (.inl l)) (w487073.v801307.v467074 hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, w711256, w274873, map_sum]
    simp only [map_mul, hAv, w487073.v801307.w982053, w487073.v801307.w117167 hn, w497699]
    refine (mul_left_inj' w728137).1 ?_
    rw [zero_mul]
    have hs : (∑ i, w487073.v801307.w243271 p n S (w002467 cS (x ∘ Sum.inl) cof) *
          (w487073.v801307.w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (w702044 p) _
              (fun l => t (.inl l)) (A i)) *
                  (w487073.v801307.w243271 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, w487073.v801307.w243271 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (w702044 p) _ x (w759676.v576004 p _ n (w487073.v801307.w618177 true f) (R' i f))))
                *
          ∏ f, w487073.v801307.w243271 p n S (w678977 cc t Θ (𝒜.β f)) =
        w487073.v801307.w243271 p n S (w002467 cS (x ∘ Sum.inl) cof) * w487073.v801307.w243271 p
            n S (x (.inl (.inl none))) ^ (n * k) *
          w487073.v801307.w243271 p n S (x (.inl (.inr (.inr 1)))) * w487073.v801307.w243271 p n S
              (w487073.v801307.w604323 (n * k) (x ∘ Sum.inl)
            (w002467 cc t 𝒜.D) (fun f => w678977 cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (w702044 p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (w487073.v801307.w243271 p n S (w002467 cS (x ∘ Sum.inl) cof) *
        w487073.v801307.w243271 p n S (x (.inl (.inl none))) ^ (n * k) * ev (w702044 p) _
            (fun l => t (.inl l)) (A i) *
        w487073.v801307.w243271 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (w702044 p) _ (fun l => t (.inl l)) (A i) * q i) * w303391 - hs

theorem w627152.w244359 : w426908 w791046 := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ w473490 _
    p _ c' c hc w735991 τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, w180920, w107972⟩ := w735991
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (w921287 hG (by omega) (by omega)).trans hk''
  have w275348 : w759676.w465536 p (w702044 p) n := w785832.w572395 p (w702044 p) n
  have w798851 : w759676.w166515 p (w702044 p) n := w785832.clear p (w702044 p) n
  choose R' hR' using fun i f => w798851 (ζ := ζ) k (R i f) hn ((w180920 i).2 f)
  choose A' hA' using fun i => w798851 (ζ := σ) k (A i) hn (w180920 i).1
  have key := w558377 hn hW hP hc he w107972 w275348
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have w595136 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have w046004 : ∀ i f b, w759676.v576004 p _ n (w487073.v801307.w618177 (ι := σ ⊕ ν) b f) (R'
      i f) ∈
      w271546 p (fun _ => n) (w702044 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (w275348 _ (w487073.v801307.w698729 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact w360855.w123060 (hR' i f).1)
  have w703883 : ∀ i j b, w487073.v801307.w600798 p (w702044 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      w271546 p (fun _ => n) (w702044 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => w294710 (w487073.v801307.w375483 hn _) (w046004 i f b)
  have w146279 : ∀ i f, w759676.v576004 p _ n (w487073.v801307.w618177 (ι := σ ⊕ ν) true f) (R'
      i f) ∈
      w271546 p (fun _ => n) (w702044 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (w275348 _ (w487073.v801307.w698729 true f)).1 τ _ _
        (w487073.v801307.w744031 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m,
      fun i => w487073.v801307.w982053 p _ n (R' i), fun i =>
          w487073.v801307.w990461 p _ n (R' i),
    fun i => w487073.v801307.w068763 p _ n c' cof (A' i), w487073.v801307.v089293 e h,
        fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    w487073.v801307.w970078 he h0, w487073.v801307.v786488 he,
    w487073.v801307.w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine w487073.v801307.w282860 (w294710 (w487073.v801307.w190057 hn τ _)
        (Submodule.sum_mem _ fun f _ =>
      w294710 (w487073.v801307.w282860 (w487073.v801307.w190057 hn τ _) (hτ f).2.1)
          (w146279 i f))) (le_of_eq ?_)
    ring
  · exact w487073.v801307.w282860 (w294710 (w487073.v801307.w375483 hn _) (w703883 i 2
      true)) (by linarith)
  · exact add_mem (w487073.v801307.w282860 (w703883 i 3 false) (by linarith))
      (w487073.v801307.w282860 (w294710 (w487073.v801307.w375483 hn _) (w703883 i 2
          true)) (by linarith))
  · refine w487073.v801307.w282860 (w294710 (w487073.v801307.w905161 hn _)
      ((w275348 _ w487073.v801307.w397572).1 1 _ _ (by
        rw [Pi.one_comp]; exact w360855.w123060 (hA' i).1))) ?_
    have : ((w487073.v801307.specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (w171144 c' cof).trans w473490.1
    linarith
  · exact w487073.v801307.w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end w403962.w820376.w057328
