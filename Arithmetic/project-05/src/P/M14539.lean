module
public import P.M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689
open w357961.w560388.w846893 MvPolynomial w439130.w966260.Core w439130.w966260.v542217

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {ι : Type}

theorem w291888 {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p (fun _ : ι => n) K 1 γ ≤ w271546 p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w062064 (γ γ' : ℝ) :
    w271546 p (fun _ : ι => n) K 1 γ * w271546 p (fun _ : ι => n) K 1 γ' ≤ w271546 p (fun _ : ι => n) K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ hx _ hy => w294710 hx hy

theorem w693845 {κ : Type} {t t' : ℝ} (h : t ≤ t') (k : ℕ) (r : w300491 p κ (w007973 K n ι)) :
    w717044 p K n t' k r ≤ w717044 p K n t k r :=
  Submodule.map_mono (inf_le_inf_right _ fun _ hQ => w910113.2 fun a ha => h.trans (w910113.1 hQ a ha))

theorem w332148 {S : Type} [CommRing S] (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, WittVector.one_coeff_zero]
  | succ e ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem w333615 {σ τ S : Type} [CommRing S] [Algebra K S] (f : σ → τ) (x : τ → WittVector p S)
    (P : MvPolynomial σ (WittVector p K)) : w092630 p K x (rename f P) = w092630 p K (x ∘ f) P := by
  simp only [w092630, coe_eval₂Hom, eval₂_rename]

theorem w923289 {σ S : Type} [CommRing S] [Algebra K S] (x : σ → WittVector p S) (l : σ) :
    w092630 p K x (X l) = x l := by
  simp only [w092630, coe_eval₂Hom, eval₂_X]
end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β : Type}

def w252928 (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (l : β) :
    MvPolynomial (α ⊕ β) (WittVector p K) :=
  rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l)

theorem w569372 (n : ℕ) (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) :
    rel p K n den num = fun l => w092630 p K (w317477 p _ K) (w252928 den num l) := by
  funext l
  simp only [w252928, map_sub, map_mul, w333615, w923289]
  rfl

theorem w930810 {c : ℕ} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) :
    (w252928 den num l).totalDegree ≤ c + 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans hden) 1
  · exact (totalDegree_rename_le _ _).trans ((hnum l).trans (Nat.le_succ c))
end

theorem v193183 : w439130.w966260.w249689.v176865 := by
  intro hT p _ K _ _ n α β _ _ den num c e θ b A C Y I hn hden hnum hC hH hI
  classical
  obtain ⟨-, w414016, w482950, -, -⟩ := hT p K n
  set M := Submodule.span K {x | ∃ I', v957260 p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔
    w783971 p K n b (rel p K n den num)
  have w532567 : w717044 p K n 1 b (rel p K n den num) = w783971 p K n b (rel p K n den num) := rfl
  have key : ∀ J : v174850 fun _ : α ⊕ β => n, v957260 p 1 J ≤ θ →
      D p K J (w445050 p K n den ^ e * A) ∈ M * w271546 p _ K 1 ((c + 2) * b : ℕ) := by
    intro J w513829
    have h1 : D p K J (w445050 p K n den ^ e * A - C * Y) ∈ M * w271546 p _ K 1 ((c + 2) * b : ℕ) := by
      rw [w569372] at hH
      have := w414016 (w252928 den num) (c + 1) b ((θ + 1 : ℕ) : ℝ) (b : ℝ) J _
        (w930810 hden hnum) hH
      rw [← w569372] at this
      refine mul_le_mul' ?_ (w291888 ?_) this
      · refine (w693845 ?_ b _).trans (w532567.le.trans le_sup_right)
        push_cast
        linarith
      · push_cast
        linarith
    have h2 : D p K J (C * Y) ∈ M * w271546 p _ K 1 ((c + 2) * b : ℕ) := by
      rw [w079083]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have w795580 := w763942 (p := p) (1 : α ⊕ β → ℝ) q.1 q.2
      rw [hq] at w795580
      have h0 := w073840 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.1
      have w918091 := w073840 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.2
      rw [mul_comm (D p K q.1 C)]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span
        (show D p K q.2 Y ∈ {x | ∃ I', v957260 p 1 I' ≤ θ ∧ x = D p K I' Y} from ⟨q.2, ?_, rfl⟩)))
        (w291888 ?_ (w780248 q.1 hC))
      · linarith
      · have : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
        push_cast
        nlinarith
    have := add_mem h1 h2
    rwa [map_sub, sub_add_cancel] at this
  have w944467 : (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ c * e :=
    (totalDegree_rename_le _ _).trans ((totalDegree_pow _ _).trans (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hden))
  have w954622 : (w092630 p K (w317477 p (fun _ : α ⊕ β => n) K)
      (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K))).coeff 0 ^ p ^ (n - 1) =
      w445050 p K n (β := β) den ^ e := by
    rw [w333615, map_pow, w332148, w445050, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rfl
  have hB := (w482950 (rename Sum.inl (den ^ e)) (c * e) (θ + 1) A I hn w944467 (by push_cast; linarith)).1
  rw [w954622, ← pow_mul] at hB
  have w477261 : Submodule.span K {x | ∃ I', v957260 p 1 I' ≤ v957260 p 1 I ∧ x = D p K I' (w445050 p K n den ^ e * A)} ≤
      M * w271546 p _ K 1 ((c + 2) * b : ℕ) :=
    Submodule.span_le.2 fun _ ⟨I', hI', hx⟩ => hx ▸ key I' (hI'.trans hI)
  refine ((mul_le_mul' w477261 le_rfl).trans ?_) hB
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((w062064 _ _).trans (w291888 (le_of_eq ?_)))
  push_cast
  ring

end w439130.w966260.w249689
