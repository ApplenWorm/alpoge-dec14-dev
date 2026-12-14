import P.M30886
import P.M36589
import P.M76262

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V w439130.w966260.v542217
open w439130.V.v801307 (specialize w807485 v810589 v834387)
open w439130.V.w618655 (v992012)
open w357961.w080701 (w702044)
open Fintype (card)
open w439130.w906888
open w439130.V.v801307.w914032 (w516845 w117167 w190057 w375483 w282860
  w744031)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def w621889 (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S := w.coeff 0 ^ p ^ (n - 1)

private def w299497 (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem w059744 (j : μ) (f : φ) (b : Bool) :
    Function.Injective (w299497 (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [w299497]

private def w486073 (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → w007973 (w702044 p) n (Option ζ)) :
    w007973 (w702044 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ) :=
  ∑ f, w516845 p (w702044 p) n (.inl (.inr (j, .inl (f, c)))) * pull p (w702044 p) n (w299497 j f b) (R' f)

theorem w961095 (w773021 : v621234.w309416) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → w007973 (w702044 p) n ζ) (hR : ∀ f, R f ∈ w271546 p _ _ 1 k) (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : w007973 (w702044 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ),
      P ∈ w271546 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ w271546 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ w271546 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] [CharP S p] (x : w300491 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (w702044 p) _ x P = w621889 p n (x (.inl (.inr (j, .inr 1)))) * ∑ f, w621889 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            w621889 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (w702044 p) _ (Z f) (R f) ∧
        ev (w702044 p) _ x Q = ∑ f, w621889 p n (x (.inl (.inr (j, .inl (f, 3))))) *
            w621889 p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (w702044 p) _ (Z f) (R f) +
          w621889 p n (x (.inr (j, none))) * ∑ f, w621889 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            w621889 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (w702044 p) _ (Z f) (R f) := by
  have hpf : w455595 p (w702044 p) n := w439130.w966260.w279396.w572395 p (w702044 p) n
  choose R' hR' using fun f => w773021 p (w702044 p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have w633733 : ∀ f b, pull p (w702044 p) n (w299497 (ι := ι) j f b) (R' f) ∈ w271546 p _ _ 1 ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (w059744 j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact w360855.w123060 (hR' f).1)
  have w703883 : ∀ c b, w486073 (ι := ι) p n j c b R' ∈ w271546 p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) := fun c b =>
    Submodule.sum_mem _ fun f _ => w294710 (w375483 hn _) (w633733 f b)
  have w146279 : ∀ f, pull p (w702044 p) n (w299497 (ι := ι) j f true) (R' f) ∈
      w271546 p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (w059744 j f true)).1 τ _ _ (w744031 (fun o => by
      cases o with
      | none => simpa [w299497] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have w107972 : ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] [CharP S p]
      (x : w300491 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (w702044 p) _ x (pull p (w702044 p) n (w299497 j f b) (R' f)) =
        w621889 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (w702044 p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (w059744 j f b)).2.2.1 S x]
    have he : x ∘ w299497 j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [w299497]
      | some i => simp only [Function.comp_apply, w299497, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have w497699 : ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] [CharP S p]
      (x : w300491 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (w702044 p) _ x (w486073 p n j c b R') = ∑ f, w621889 p n (x (.inl (.inr (j, .inl (f, c))))) *
        w621889 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (w702044 p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [w486073, map_sum, map_mul, w117167 hn, w107972 S x Z hx, mul_assoc]
    rfl
  refine ⟨w516845 p (w702044 p) n (.inl (.inr (j, .inr 1))) * w486073 p n j 2 true R',
    w486073 p n j 3 false R' + w516845 p (w702044 p) n (.inr (j, none)) * w486073 p n j 2 true R', ?_, ?_, ?_, ?_⟩
  · refine w282860 (w294710 (w190057 hn τ _) (Submodule.sum_mem _ fun f _ =>
      w294710 (w282860 (w190057 hn τ _) (hτ.2 f).2.1) (w146279 f))) (le_of_eq ?_)
    ring
  · exact w282860 (w294710 (w375483 hn _) (w703883 2 true)) (by push_cast; linarith)
  · exact add_mem (w282860 (w703883 3 false) (by push_cast; linarith))
      (w282860 (w294710 (w375483 hn _) (w703883 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := w497699 S x Z hx 2 true
    have h0 := w497699 S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, w117167 hn, h1]
      rfl
    · rw [map_add, map_mul, w117167 hn, h1, h0]
      rfl

end w439130.w078010
