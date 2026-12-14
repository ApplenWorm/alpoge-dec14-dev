import P.M64382
import P.M50403
import P.M36589
import P.M26584
import P.M93010
import P.M66370
import P.M46901
import P.M70218
import P.M26415
import P.M77097

noncomputable section
namespace w439130.v810589.v534810
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 Height
open V V.v801307
open V.v801307.w914032 V.v801307.w817985
open V.w618655 V.w618655.v477383
open w357961.w080701 (w702044)
open w439130.v896959 (w168457 w627752)
open Fintype (card)


def w662513 {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ σ ν ζ φ : Type}
    (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (c : γ → WittVector p (w702044 p)) (A : Fin m → v129527 (w702044 p) fun _ : σ => n)
    (R : Fin m → φ → v129527 (w702044 p) fun _ : ζ => n) (h : MvPolynomial σ (w702044 p)) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] (x : w300491 p (σ ⊕ ν) S)
    (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → w300491 p ζ S),
    let c' := fun g => WittVector.map (algebraMap (w702044 p) S) (c g)
    (w021680 c' x 𝒜.D).coeff 0 ≠ 0 → w930919 c' x Θ 𝒜.W = 0 →
    (∀ f i, w021680 c' x 𝒜.D * Z f i = w930919 c' x Θ (𝒜.z f i)) →
    (∀ f, w021680 c' x 𝒜.D * β f = w930919 c' x Θ (𝒜.β f)) →
    ∃ q : Fin m → S, (∀ i f, q i = w011551 (β f) (R i f) (Z f)) ∧
      ev (w702044 p) _ (fun l => x (.inl l)) (w199037 p (fun _ : σ => n) _ h) =
        ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) * q i

section Input

open Classical in
theorem w814161 (w564485 : v483322) {γ σ ν ζ φ : Type}
    [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ v801307.v810589 (σ ⊕ ν) φ) ℤ)
    (num : v834387 ζ φ → MvPolynomial (Option γ ⊕ v801307.v810589 (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : w807485 𝒜 (n * k) e den cof num) (w445246 : ℕ)
    (w627057 : ∀ (R : Type) [CommRing R] (c : Option γ → R), (specialize c cof).totalDegree ≤ w445246) :
    ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (w702044 p))
      (c : γ → WittVector p (w702044 p)),
      (∀ g, c' (some g) = c' none * c g) → ∀ (m : ℕ) (A : Fin m → v129527 (w702044 p) fun _ : σ => n)
      (R : Fin m → φ → v129527 (w702044 p) fun _ : ζ => n) (h : MvPolynomial σ (w702044 p)), h ≠ 0 →
      h.totalDegree ≤ e →
      (∀ i, A i ∈ w271546 p _ _ 1 k ∧ ∀ f, R i f ∈ w271546 p _ _ 1 k) → w662513 𝒜 c A R h →
      ∀ (τ : v801307.v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (v801307.v810589.v796865 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ n * k + 2 + w445246, v861911 p _ n (specialize c' den) (fun l => specialize c' (num l))
        v801307.v810589.v412643 (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'' := by
  intro p _ c' c hc m A R h h0 he w180920 w107972 τ s s' hs hτ k'' hk''
  obtain ⟨-, -, -, w275348, w798851⟩ := w564485 p (w080701.w702044 p) n
  choose R' hR' using fun i f => w798851 k (R i f) hn ((w180920 i).2 f)
  choose A' hA' using fun i => w798851 k (A i) hn (w180920 i).1
  have hk : ((n * k + 2 + w445246 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have w595136 : (0 : ℝ) ≤ w445246 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have w046004 : ∀ i f b, pull p _ n (w618177 (ι := σ ⊕ ν) b f) (R' i f) ∈
      w271546 p (fun _ => n) (w080701.w702044 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (w275348 _ (w698729 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact w360855.w123060 (hR' i f).1)
  have w703883 : ∀ i j b, w600798 p (w080701.w702044 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      w271546 p (fun _ => n) (w080701.w702044 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => w294710 (w375483 hn _) (w046004 i f b)
  have w146279 : ∀ i f, pull p _ n (w618177 (ι := σ ⊕ ν) true f) (R' i f) ∈
      w271546 p (fun _ => n) (w080701.w702044 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (w275348 _ (w698729 true f)).1 τ _ _ (w744031 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S]
      (x : w300491 p (v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ) S),
      (w092630 p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, w092630 p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        w092630 p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (w080701.w702044 p) _ x (w982053 p _ n (R' i) -
        w516845 p _ n (.inl (.inr (.inr 0))) * w990461 p _ n (R' i)) = 0) ∧
      ev (w080701.w702044 p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den) *
          w199037 p _ _ (rename (fun s => Sum.inl (v810589.v412643 s)) (v089293 e h)) -
        ∑ i, pull p _ n Sum.inl (w068763 p _ n c' cof (A' i)) * w982053 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    simp only [w830735] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c' g) with w234599
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g) with hcc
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
    obtain ⟨q, hqv, w348626⟩ := w107972 S t Θ (fun f => w367326 * w930919 cc t Θ (𝒜.β f))
      (fun f j => w367326 * w930919 cc t Θ (𝒜.z f j)) (v467074 hD) hΘ
      (fun f j => w423036 w219030 _) (fun f => w423036 w219030 _)
    have hQ : ∀ i f, q i = w243271 p n S (w367326 * w930919 cc t Θ (𝒜.β f)) *
        ev (w080701.w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f => hqv i f
    have w395399 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (v810589.v796865 f b)) * (w367326 * w930919 cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination w367326 * hz f b j - x (.inr (some (f, b, j))) * w219030
    have w666257 : ∀ i f b, ev (w080701.w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) =
        w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
          ev (w080701.w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(w275348 _ (w698729 b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ w618177 b f) _ (v467074 (w247376 f b)) (fun j => w395399 f b j)
    have hd : w243271 p n S w367326 * w243271 p n S (w021680 cc t 𝒜.D) = 1 := by
      rw [← map_mul, w219030, map_one]
    have w459039 : ∀ i f b, ev (w080701.w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) *
        w243271 p n S (w930919 cc t Θ (𝒜.β f)) = w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
          w243271 p n S (w021680 cc t 𝒜.D) * q i := fun i f b => by
      rw [w666257, hQ i f, map_mul]
      linear_combination -(w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
        w243271 p n S (w930919 cc t Θ (𝒜.β f)) *
        ev (w080701.w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (w080701.w702044 p) _ x (pull p _ n (w618177 b f) (R' i f))) *
          ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
        w243271 p n S (w604323 (n * k) (x ∘ Sum.inl) (w021680 cc t 𝒜.D) (fun f => w930919 cc t Θ (𝒜.β f)) j b) *
          q i := fun i j b => by
      simp only [w604323, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, w243271 p n S (w930919 cc t Θ (𝒜.β f'))) * w459039 i f b
    have w728137 : ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (w243271 p n S)).ne_zero
    have w152260 := congrArg (w243271 p n S) w400209
    have w303391 := congrArg (w243271 p n S) w759487
    simp only [map_mul, map_add, map_pow, map_prod] at w152260 w303391
    have w497699 : ∀ i (j : Fin 4) b, ev (w080701.w702044 p) _ x (w600798 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (w080701.w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) := fun i j b => by
      simp only [w600798, map_sum, map_mul, w117167 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, w982053, w990461, map_mul, map_add, map_mul, w497699, w497699, w117167 hn,
        w117167 hn, w117167 hn]
      refine (mul_left_inj' w728137).1 ?_
      rw [zero_mul]
      linear_combination w243271 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        w243271 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        w243271 p n S (x (.inl (.inr (.inr 0)))) * w243271 p n S (x (.inr none)) * hL i 2 true +
        q i * w152260
    ·
      have w711256 : ev (w080701.w702044 p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den)) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) den) := by
        rw [w445050, map_pow, w083366 hn Sum.inl, w830735]
        rfl
      have w514821 := w666800 (K := w080701.w702044 p) hn (fun l => t (.inl l)) h
      have w274873 : ev (w080701.w702044 p) (fun _ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ => n) x
          (w199037 p _ _ (rename (fun s => Sum.inl (v810589.v412643 s)) (v089293 e h))) =
          w243271 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i) *
            q i := by
        rw [w666800 hn, aeval_rename, w631035 he _ (fun l => w243271 p n S (t (.inl l))) (fun l => by
          change w243271 p n S (x (.inl (.inl (some (.inl l))))) =
            w243271 p n S (x (.inl (.inl none))) * w243271 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← w514821, w348626]
        rfl
      have hAv : ∀ i, ev (w080701.w702044 p) _ x (pull p _ n Sum.inl (w068763 p _ n c' cof (A' i))) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(w275348 _ Sum.inl_injective).2.2.1, w068763, map_mul, map_pow,
          w083366 hn (fun a => a), (w275348 _ w397572).2.2.1, w830735,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ v810589.v412643) (fun l => t (.inl l)) (v467074 hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, w711256, w274873, map_sum]
      simp only [map_mul, hAv, w982053, w117167 hn, w497699]
      refine (mul_left_inj' w728137).1 ?_
      rw [zero_mul]
      have hs : (∑ i, w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i)) * (w243271 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (w080701.w702044 p) _ x (pull p _ n (w618177 true f) (R' i f)))) *
            ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            w243271 p n S (x (.inl (.inr (.inr 1)))) * w243271 p n S (w604323 (n * k) (x ∘ Sum.inl)
              (w021680 cc t 𝒜.D) (fun f => w930919 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i) * q i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i) * w243271 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i) *
        q i) * w303391 - hs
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
      ((w275348 _ w397572).1 1 _ _ (by rw [Pi.one_comp]; exact w360855.w123060 (hA' i).1))) ?_
    have := w627057 (WittVector p (w080701.w702044 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ w445246 := by exact_mod_cast this
    linarith
  · exact w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Input

section w075803
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem w299948 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w050707 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [w658758]
  | succ m ih =>
    rw [pow_succ]
    have := w748277 (x ^ m) x
    push_cast
    linarith

private theorem w718574 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w158926]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := w080101 (y a) (∑ i ∈ s, y i)
    linarith

private theorem w069471 (hQ : w332159 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : v992012 g P) (c : γ → F) (x : ι → F) :
    ht (w021680 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : v992012 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (w021680 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem w739521 (hQ : w332159 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : w596923 g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (w930919 c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold w930919
  rw [Polynomial.eval₂_eq_sum_range]
  refine (w718574 _ _).trans ?_
  have w370961 := w299948 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => w299948 _) (Finset.sum_nonneg fun l _ => w299948 _)
  have w463900 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (w021680 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := w748277 (w021680 c x (P.coeff i)) (ϑ ^ i)
        have h2 := w069471 hQ (hP.2 i) c x
        have h3 := w050707 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' w370961
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end w075803

def w891831 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem w148895 {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ} (hQ : w332159 G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : v992012 g D) (hP : w596923 g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (w513829 : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (w370961 : ht ϑ ≤ g * J) :
    ht (w930919 c x ϑ P / w021680 c x D) ≤ w891831 G g * J := by
  have w632629 : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' w632629
  have w268958 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have w736210 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have w091380 := mul_le_mul_of_nonneg_left hA w736210
  have hD' := w069471 hQ hD c x
  have hR := w739521 hQ hP c x ϑ
  have w463900 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w119624 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left w370961 hg0
  have w660186 : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' : ht (w930919 c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left w660186 (by positivity))
  calc ht (w930919 c x ϑ P / w021680 c x D) ≤ ht (w930919 c x ϑ P) + ht (w021680 c x D) :=
        w879351 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans w091380)
    _ = w891831 G g * J := by unfold w891831; push_cast; ring

end w439130.v810589.v534810
