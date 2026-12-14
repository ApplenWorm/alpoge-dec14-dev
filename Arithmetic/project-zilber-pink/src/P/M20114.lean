import P.M81612
import P.M64376
import P.M25418
import P.M81562

set_option autoImplicit false
noncomputable section
namespace w399838.Q.H
open MvPolynomial w399838.K w399838.w558391 w399838.B.w529675 Set Pointwise
variable {B : Type} {r N : ℕ} (X : Set B) (φ : B → Fin r → ℂ)
def w381933 (𝒢 : Set (MvPolynomial (Fin r) ℂ)) : Set B := {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0}
def w915899 (W : Set B) : Set (Fin r → ℂ) := {x | ∃ y ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • φ y}
abbrev w493594 (W : Set B) := vanishingIdeal ℂ (w915899 φ W)
variable {X φ} {W Z : Set B} {𝒢 𝒢' : Set (MvPolynomial (Fin r) ℂ)} {P f g : MvPolynomial (Fin r) ℂ} {x x' : Fin r → ℂ}
  {p : Ideal (MvPolynomial (Fin r) ℂ)}
theorem w029988 : P ∈ w493594 φ W ↔ ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0 :=
  ⟨fun h y u s s0 => h _ ⟨y, u, s, s0, rfl⟩, fun h _ ⟨y, u, s, s0, e⟩ => (congrArg (eval · P) e).trans (h y u s s0)⟩
theorem w488557 (h : W ⊆ Z) : w493594 φ Z ≤ w493594 φ W := fun _ a => w029988.2 fun y u => w029988.1 a y (h u)
theorem w092273 (h : 𝒢 ⊆ 𝒢') : w381933 X φ 𝒢' ⊆ w381933 X φ 𝒢 := fun _ a => ⟨a.1, fun P b => a.2 P (h b)⟩
theorem w145587 (x : W ⊆ X) (h : p ≤ w493594 φ W) : W ⊆ w381933 X φ p := fun y u => ⟨x u, fun _ a => w029988.1 (h a) y u⟩
theorem w300765 (h : w493594 φ (w381933 X φ 𝒢) ≤ p) : w381933 X φ p ⊆ w381933 X φ 𝒢 := w092273 fun P a => h (w029988.2 fun _ u => u.2 P a)
theorem w838221 (h : p = Ideal.span 𝒢) : w381933 X φ 𝒢 ⊆ w381933 X φ p := w145587 (sep_subset _ _) (h.le.trans (Ideal.span_le.2 fun P a =>
  w029988.2 fun _ u => u.2 P a))
theorem v780494 (n : W.Nonempty) (x : W ⊆ X) (h : ∀ f g, W ⊆ w381933 X φ {f} ∪ w381933 X φ {g} → W ⊆ w381933 X φ {f} ∨ W ⊆ w381933 X φ {g}) : (w493594 φ W).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun a => n.elim fun y u => by simpa using w029988.1 a y u 1 one_ne_zero, fun {f g} a =>
    (h f g fun y u => ?_).imp (fun l => w029988.2 fun y u => (l u).2 f rfl) fun l => w029988.2 fun y u => (l u).2 g rfl⟩
  have k : ∀ (P : MvPolynomial (Fin r) ℂ) s, (aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) P).eval s = eval (s • φ y) P := fun P s => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => rw [map_add, Polynomial.eval_add, a, b, map_add]
    | mul_X p i a => rw [map_mul, Polynomial.eval_mul, a, map_mul, aeval_X, eval_X, Polynomial.eval_C_mul, Polynomial.eval_X, mul_comm _ s]; rfl
  have z : ∀ f, aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) f = 0 → y ∈ w381933 X φ {f} := fun f e =>
    ⟨x u, fun P a s _ => by rw [← k, a, e, Polynomial.eval_zero]⟩
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (Polynomial.funext fun s => (k _ s).trans
    ((w199300 (w029988.1 a y u) s).trans Polynomial.eval_zero.symm)))).imp (z f) (z g)
theorem w999366 (l : 1 ≤ N) (e : Eqv w864701 N () x () x') (h : v071449 N P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : Fin r → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (Fin r × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (w807417 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => w060607.w031921 l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem w811608 (l : 1 ≤ N) (d : w671894 N (· ∈ w915899 φ X)) (h : ∀ P ∈ 𝒢, v071449 N P) : w671894 N (· ∈ w915899 φ (w381933 X φ 𝒢)) := by
  rintro _ _ _ x' e ⟨y, u, s, s0, rfl⟩
  obtain ⟨y', u', s', s1, rfl⟩ := d _ _ _ _ e ⟨y, u.1, s, s0, rfl⟩
  refine ⟨y', ⟨u', fun P a t t0 => ?_⟩, s', s1, rfl⟩
  have := (v532100 P (s' • φ y')).2 (fun n k => (w999366 l e ⟨(homogeneousComponent_isHomogeneous n P).totalDegree_le.trans (k.trans (h P a).1),
    fun m => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [(h P a).2 m, w060607.w031921 l]⟩).1 ((v532100 P (s • φ y)).1 (fun t t0 => by
        rw [smul_smul]; exact u.2 P a _ (mul_ne_zero t0 s0)) n k)) _ (div_ne_zero t0 s1)
  rwa [smul_smul, div_mul_cancel₀ _ s1] at this
theorem w405148 (σ : Type) [Fintype σ] : v811181 ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem w083519 (b : w524132 N) (c : r ≤ N) (d : w671894 N (· ∈ w915899 φ W)) (h : p ∈ insert (w493594 φ W) (w493594 φ W).minimalPrimes) :
    p = Ideal.span {f ∈ p | v071449 (A 11 N) f} := by
  have : w219439 (w975141 b) (v811181 ℂ (Fin r → ℂ)) 0 := ⟨((w405148 _).trans (Fintype.card_fin r)).trans_le c⟩
  have := ((v783589.w001567 Unit (Fin r) (A 2 N) (fun a => a.2 ∈ w915899 φ W) () (w693945.w641148 b) (o097893 (w975141 b) _ 2) ((Fintype.card_fin r).le.trans (w693945.v381367 c))
    (w673381.up (j := 2) ((w673381.v376620 (s := w975141 b) d).comp (Unit × (Fin r → ℂ)) Prod.snd _)).h).2 p h).2 (·.elim)
  rwa [w693945.w400815] at this
variable {C : Set B → Prop} (cl : ∀ 𝒢, C (w381933 X φ 𝒢)) (w684624 : ∀ V, C V → ∃ 𝒢, V = w381933 X φ 𝒢)
include cl w684624
theorem w403806 (x : Z ⊆ X) (m : p ∈ (w493594 φ Z).minimalPrimes) (n : (w381933 X φ p).Nonempty) : w508236 C (w381933 X φ p) := by
  classical
  refine ⟨cl _, n, fun U V a b l => by_contra fun k => ?_⟩
  obtain ⟨𝒜, rfl⟩ := w684624 U a
  obtain ⟨ℬ, rfl⟩ := w684624 V b
  obtain ⟨f, f1, f2⟩ := not_subset.1 fun h => k (.inl (w092273 h))
  obtain ⟨g, g1, g2⟩ := not_subset.1 fun h => k (.inr (w092273 h))
  obtain ⟨T, t⟩ : ∃ T : Finset (Ideal _), ∀ q, q ∈ T ↔ q ≠ p ∧ q ∈ (w493594 φ Z).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing _ (w493594 φ Z)).toFinset.erase p, fun q => by rw [Finset.mem_erase, Finite.mem_toFinset]⟩
  have : Ideal.span {f * g} ⊓ T.inf id ≤ p := le_trans (fun u h => w029988.2 fun y o => by
    have o' := singleton_subset_iff.2 o
    have := v780494 (φ := φ) (singleton_nonempty y) (o'.trans x) fun _ _ => by simp only [singleton_subset_iff]; exact id
    obtain ⟨q, w087246, w105579⟩ := Ideal.exists_minimalPrimes_le (w488557 (φ := φ) o')
    rcases eq_or_ne q p with rfl | e
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h.1
      intro s s0
      rw [map_mul, map_mul]
      exact mul_eq_zero_of_right _ (mul_eq_zero.2 ((l (w145587 (o'.trans x) w105579 rfl)).imp (·.2 f f1 s s0) (·.2 g g1 s s0)))
    · exact w029988.1 (w105579 (Finset.inf_le (f := id) ((t q).2 ⟨e, w087246⟩) h.2)) y rfl) m.1.2
  rcases m.1.1.inf_le.1 this with h | h
  · exact (m.1.1.mem_or_mem ((Ideal.span_singleton_le_iff_mem _).1 h)).elim f2 g2
  · obtain ⟨q, w087246, w105579⟩ := m.1.1.inf_le'.1 h
    exact ((t q).1 w087246).1 (w105579.antisymm (m.2 ((t q).1 w087246).2.1 w105579))
theorem w938321 {G : Type} [Group G] [MulAction G B] {Λ : Subgroup G} {T j C' S S' K K'} (q : w297251 Λ T j C C' S S' K K') (b : w524132 N) (c : r ≤ N)
    (d : w671894 N (· ∈ w915899 φ X)) (h : ∀ P ∈ 𝒢, v071449 N P) (i : w557745 Λ (w381933 X φ 𝒢) ⊆ w381933 X φ 𝒢) (w : Maximal (fun Y => w508236 C' Y ∧ Y ⊆ w381933 X φ 𝒢) W) :
    w671894 (A 11 N) (· ∈ w915899 φ W) := by
  obtain ⟨Y, a, rfl⟩ := q.v387518 w.1.1
  rintro _ _ _ x' e ⟨_, ⟨γ, g, y, u, rfl⟩, s, s0, rfl⟩
  have o := q.w088739 g a
  have l : γ • Y ⊆ w381933 X φ 𝒢 := w919389.trans ((w207126 g).le.trans w.1.2)
  have := v780494 (φ := φ) o.2.1 (l.trans (sep_subset _ _)) fun _ _ => o.2.2 _ _ (cl _) (cl _)
  obtain ⟨p, m, k⟩ := Ideal.exists_minimalPrimes_le (w488557 (φ := φ) l)
  have t := w145587 (l.trans (sep_subset _ _)) k
  obtain ⟨y', u', z⟩ := w811608 (𝒢 := {f ∈ p | v071449 (A 11 N) f}) (w693945.w220534 b (by decide)) (w399838.F.w474077 d (w693945.v381367 le_rfl)) (fun _ => And.right) _ _ _ _ e
    ⟨_, w092273 (fun _ => And.left) (t (smul_mem_smul_set u)), s, s0, rfl⟩
  exact ⟨y', w.2 ⟨q.sbo (w403806 cl w684624 (sep_subset _ _) m (o.2.1.mono t)), (w689640 (w300765 m.1.2)).trans i⟩ ((w207126 g).ge.trans (w689640 t))
    (w919389 (w838221 (w083519 b c (w811608 (le_trans (by decide) b) d h) (.inr m)) u')), z⟩

end w399838.Q.H
