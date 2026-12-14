module
public import P.M59692
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section
namespace w387988.w430892.w316152
open MvPolynomial

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : w725540 law V)

def w140899 (A : Set V) (o : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) κ) :=
  ⨅ p : {p : V × (Fin (r + 1) → κ) // p.1 ∈ A ∧ c.Has p.1 p.2 ∧ p.2 o = 1}, RingHom.ker (eval p.1.2)

def w426445 (A : Set V) (o : Fin (r + 1)) {m : ℕ} (i : Fin m → Fin (r + 1)) : Prop :=
  ∀ Q : MvPolynomial (Fin m) κ, (∀ v ∈ A, ∀ x, c.Has v x → x o = 1 → eval (x ∘ i) Q = 0) → Q = 0

def dim (A : Set V) : ℕ :=
  open Classical in Nat.findGreatest (fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), w426445 c A o i) (r + 1)

variable {c}

theorem w154251 {A : Set V} {o : Fin (r + 1)} {Q : MvPolynomial (Fin (r + 1)) κ} :
    Q ∈ w140899 c A o ↔ ∀ v ∈ A, ∀ x, c.Has v x → x o = 1 → eval x Q = 0 := by
  simp only [w140899, Submodule.mem_iInf, RingHom.mem_ker, Subtype.forall, Prod.forall]
  exact ⟨fun h v w573381 x hx ho => h v x ⟨w573381, hx, ho⟩, fun h v x ⟨w573381, hx, ho⟩ => h v w573381 x hx ho⟩

theorem w037398 {A : Set V} (hA : A.Nonempty) :
    ∃ (o : Fin (r + 1)) (i : Fin (dim c A) → Fin (r + 1)), w426445 c A o i := by
  classical
  obtain ⟨v, w573381⟩ := hA
  obtain ⟨x, hx⟩ := c.w345183 v
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push_neg at h
    exact c.ne_zero hx (funext h)
  have hy : c.Has v ((x o)⁻¹ • x) := (c.w539326 hx).2 ⟨_, inv_ne_zero ho, rfl⟩
  have hyo : ((x o)⁻¹ • x) o = 1 := by simp [ho]
  have h0 : ∃ (o : Fin (r + 1)) (i : Fin 0 → Fin (r + 1)), w426445 c A o i := by
    refine ⟨o, Fin.elim0, fun Q hQ => ?_⟩
    have h := hQ v w573381 _ hy hyo
    rw [eq_C_of_isEmpty Q] at h ⊢
    simpa using h
  exact Nat.findGreatest_spec (P := fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), w426445 c A o i)
    (Nat.zero_le _) h0

theorem w033429 {A : Set V} {m : ℕ} (hm : dim c A < m) (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)) :
    ¬ w426445 c A o i := by
  classical
  intro hind
  by_cases w670618 : m ≤ r + 1
  · exact Nat.findGreatest_is_greatest
      (P := fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), w426445 c A o i) hm w670618 ⟨o, i, hind⟩
  · obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simpa using not_le.1 w670618)
    have h := hind (X a - X b) fun v _ x _ _ => by simp [heq]
    exact hab (X_injective (sub_eq_zero.1 h))

namespace v208295

lemma w902909 {N m : ℕ} (P : Ideal (MvPolynomial (Fin N) κ)) (j : Fin m → Fin N)
    (Q : MvPolynomial (Fin m) κ) :
    aeval ((fun k => Ideal.Quotient.mk P (X k)) ∘ j) Q = Ideal.Quotient.mk P (rename j Q) := by
  rw [← aeval_rename]
  show _ = Ideal.Quotient.mkₐ κ P (rename j Q)
  conv_rhs => rw [aeval_unique (Ideal.Quotient.mkₐ κ P)]
  rfl

lemma w823447 {N : ℕ} (P : Ideal (MvPolynomial (Fin N) κ)) :
    Algebra.adjoin κ (Set.range fun k => Ideal.Quotient.mk P (X k)) = ⊤ := by
  have : (Set.range fun k => Ideal.Quotient.mk P (X k)) = Ideal.Quotient.mkₐ κ P '' Set.range X := by
    rw [← Set.range_comp]; rfl
  rw [this, ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective κ P

lemma w541597 {B : Type} [CommRing B] [IsDomain B] [Algebra κ B] {N : ℕ} (g : Fin N → B)
    (hg : Algebra.adjoin κ (Set.range g) = ⊤) {m : ℕ} (hm : (m : Cardinal) ≤ Algebra.trdeg κ B) :
    ∃ j : Fin m → Fin N, AlgebraicIndependent κ (g ∘ j) := by
  have : FaithfulSMul κ B := (faithfulSMul_iff_algebraMap_injective κ B).2 (algebraMap κ B).injective
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range g)) B := ⟨fun b => by
    have hb : b ∈ Algebra.adjoin κ (Set.range g) := by rw [hg]; exact Algebra.mem_top
    exact isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range g)) (⟨b, hb⟩ : Algebra.adjoin κ (Set.range g))⟩
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := κ) (Set.range g)
  rw [← ht.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hm
  obtain ⟨e⟩ := hm
  choose f hf using fun b : t => w082701 b.2
  refine ⟨f ∘ e, ?_⟩
  have : g ∘ f ∘ e = ((↑) : t → B) ∘ e := funext fun a => hf (e a)
  rw [this]
  exact ht.1.comp e e.injective

lemma w582335 {N d : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) κ)} [P₀.IsPrime] [P.IsPrime]
    (hle : P₀ ≤ P) (hP : (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin N) κ ⧸ P))
    (hP₀ : Algebra.trdeg κ (MvPolynomial (Fin N) κ ⧸ P₀) ≤ d) : P₀ = P := by
  obtain ⟨j, hj⟩ := w541597 _ (w823447 P) hP
  obtain ⟨φ, w906119⟩ : ∃ φ : (MvPolynomial (Fin N) κ ⧸ P₀) →ₐ[κ] (MvPolynomial (Fin N) κ ⧸ P),
      ∀ p, φ (Ideal.Quotient.mk P₀ p) = Ideal.Quotient.mk P p :=
    ⟨Ideal.Quotient.factorₐ κ hle, fun _ => rfl⟩
  have hφ : ∀ Q : MvPolynomial (Fin d) κ, φ (aeval ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j) Q) =
      aeval ((fun k => Ideal.Quotient.mk P (X k)) ∘ j) Q := by
    intro Q
    rw [w902909, w902909, w906119]
  have w095346 : AlgebraicIndependent κ ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j) := by
    intro Q₁ Q₂ h
    apply hj
    rw [← hφ, ← hφ, h]
  by_contra w713276
  obtain ⟨f, hfP, w812197⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle w713276)
  have hb₀ : Ideal.Quotient.mk P₀ f ≠ 0 := fun h => w812197 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have w441061 : Ideal.Quotient.mk P₀ f ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, w906119, Ideal.Quotient.eq_zero_iff_mem]
    exact hfP
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j)))
      (Ideal.Quotient.mk P₀ f) := by
    by_contra ht
    have h := ((w095346.option_iff_transcendental _).2 ht).cardinalMk_le_trdeg.trans hP₀
    rw [Cardinal.mk_option, Cardinal.mk_fin] at h
    exact absurd (by exact_mod_cast h : d + 1 ≤ d) (Nat.not_succ_le_self d)
  obtain ⟨s, hs, hs₀⟩ := (Submodule.ne_bot_iff _).1 (Ideal.under_ne_bot_of_algebraic_mem hb₀ w441061 halg)
  have hs' : φ (s : MvPolynomial (Fin N) κ ⧸ P₀) = 0 := RingHom.mem_ker.1 (Ideal.mem_comap.1 hs)
  have hsr : (s : MvPolynomial (Fin N) κ ⧸ P₀) ∈ (aeval (R := κ) ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.2
  obtain ⟨G, hG⟩ := (AlgHom.mem_range _).1 hsr
  have hG₀ : G = 0 := hj (by rw [map_zero, ← hφ, hG]; exact hs')
  exact hs₀ (Subtype.ext (by simp [← hG, hG₀]))

end v208295

open v208295 in
theorem w461064 {A : Set V} {o : Fin (r + 1)} (P : Ideal (MvPolynomial (Fin (r + 1)) κ)) [P.IsPrime]
    (hP : w140899 c A o ≤ P) : Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) ≤ dim c A := by
  by_contra h
  push_neg at h
  have h₁ : ((dim c A + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) := by
    rw [Nat.cast_succ]
    exact (Cardinal.add_one_le_succ _).trans (Order.succ_le_of_lt h)
  obtain ⟨j, hj⟩ := w541597 _ (w823447 P) h₁
  refine w033429 (c := c) (A := A) (lt_add_one (dim c A)) o j fun Q hQ => hj ?_
  rw [map_zero, w902909, Ideal.Quotient.eq_zero_iff_mem]
  exact hP (w154251.2 fun v w573381 x hx ho => by rw [eval_rename]; exact hQ v w573381 x hx ho)

variable (c) in
theorem w312793 (A : Set V) (o : Fin (r + 1)) :
    {P : Ideal (MvPolynomial (Fin (r + 1)) κ) | P.IsPrime ∧ w140899 c A o ≤ P ∧
      (dim c A : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P)}.Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (w140899 c A o)).subset ?_
  rintro P ⟨hP, hle, hdim⟩
  obtain ⟨P₀, hP₀, w335599⟩ := Ideal.exists_minimalPrimes_le hle
  have : P₀.IsPrime := hP₀.1.1
  rwa [← v208295.w582335 w335599 hdim (w461064 P₀ hP₀.1.2)]

end w387988.w430892.w316152
