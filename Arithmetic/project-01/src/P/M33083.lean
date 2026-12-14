import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w282877
open Module
variable (K : Type) {A ι κ : Type} [Field K] [CommRing A] [Algebra K A] [Fintype ι] [Fintype κ]

def w720778 (X : ι → A) (d : ℕ) : Submodule K A := .span K {f | ∃ α : ι → ℕ, (∀ i, α i ≤ d) ∧ f = ∏ i, X i ^ α i}
variable {K}

lemma w661513 {X : ι → A} {d d' : ℕ} {f g : A} (hf : f ∈ w720778 K X d) (hg : g ∈ w720778 K X d') : f * g ∈ w720778 K X (d + d') := by
  have h := Submodule.mul_mem_mul hf hg
  rw [w720778, w720778, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨α, a, rfl⟩, _, ⟨β, b, rfl⟩, rfl⟩
  refine ⟨α + β, fun i => Nat.add_le_add (a i) (b i), ?_⟩
  show (∏ i, X i ^ α i) * ∏ i, X i ^ β i = _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm

lemma w951677 (X : ι → A) (i : ι) : X i ∈ w720778 K X 1 := by
  classical
  refine Submodule.subset_span ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show (if j = i then 1 else 0) ≤ 1
    split_ifs <;> simp
  · simp

lemma w701013 {X : ι → A} {d : ℕ} (e : ℕ) (f : Fin e → A) (h : ∀ s, f s ∈ w720778 K X d) : ∏ s, f s ∈ w720778 K X (d * e) := by
  induction e with
  | zero => exact Submodule.subset_span ⟨0, fun _ => le_rfl, by simp⟩
  | succ e ih =>
    rw [Fin.prod_univ_castSucc, Nat.mul_succ]
    exact w661513 (ih _ fun s => h _) (h _)

theorem box (X : ι → A) (Y : κ → A) (d d' : ℕ) : ∃ U : Submodule K A, FiniteDimensional K U ∧
    finrank K U ≤ (d + 1) ^ Fintype.card ι * (d' + 1) ^ Fintype.card κ ∧ ∀ f ∈ w720778 K X d, ∀ g ∈ w720778 K Y d', f * g ∈ U := by
  classical
  refine ⟨.span K (Set.range fun p : (ι → Fin (d + 1)) × (κ → Fin (d' + 1)) => (∏ i, X i ^ (p.1 i : ℕ)) * ∏ j, Y j ^ (p.2 j : ℕ)),
    FiniteDimensional.span_of_finite K (Set.finite_range _), (finrank_range_le_card _).trans (le_of_eq ?_), fun f hf g hg => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · have h := Submodule.mul_mem_mul hf hg
    rw [w720778, w720778, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨α, a, rfl⟩, _, ⟨β, b, rfl⟩, rfl⟩
    exact ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, fun j => ⟨β j, Nat.lt_succ_of_le (b j)⟩), rfl⟩

lemma val {e e' : ℕ} (p : (Fin e → ι) × (Fin e' → κ) → K) (u v : K) (r : ι → K) (r' : κ → K) :
    ∑ w, p w * ((∏ s, u * r (w.1 s)) * ∏ s, v * r' (w.2 s)) =
      u ^ e * v ^ e' * ∑ w, p w * ((∏ s, r (w.1 s)) * ∏ s, r' (w.2 s)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  ring

lemma w098123 {T : Type} (x : T → ι → K) (c : (Fin 2 → ι) × (Fin 2 → ι) → K) (z : (Fin 2 → ι) → K) :
    (fun a => ∑ w, c w * ((∏ s, x a (w.1 s)) * z w.2)) ∈ w720778 K (fun i a => x a i) 2 := by
  have e : (fun a => ∑ w, c w * ((∏ s, x a (w.1 s)) * z w.2)) =
      ∑ w : (Fin 2 → ι) × (Fin 2 → ι), (c w * z w.2) • ∏ s, (fun i a => x a i) (w.1 s) := funext fun a => by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (w701013 (d := 1) 2 _ fun s => w951677 _ _)

lemma v489398 {T : Type} {e e' : ℕ} (U : Submodule K (T → K)) (p : (Fin e → ι) × (Fin e' → κ) → K) (F : ι → T → K) (G : κ → T → K)
    (h : ∀ w : (Fin e → ι) × (Fin e' → κ), (∏ s, F (w.1 s)) * ∏ s, G (w.2 s) ∈ U) :
    (fun a => ∑ w, p w * ((∏ s, F (w.1 s) a) * ∏ s, G (w.2 s) a)) ∈ U := by
  have e : (fun a => ∑ w, p w * ((∏ s, F (w.1 s) a) * ∏ s, G (w.2 s) a)) =
      ∑ w : (Fin e → ι) × (Fin e' → κ), p w • ((∏ s, F (w.1 s)) * ∏ s, G (w.2 s)) := funext fun a => by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Pi.smul_apply, Pi.mul_apply, Finset.prod_apply, Finset.prod_apply, smul_eq_mul]
  rw [e]
  exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (h w)

end w249175.P.w282877
